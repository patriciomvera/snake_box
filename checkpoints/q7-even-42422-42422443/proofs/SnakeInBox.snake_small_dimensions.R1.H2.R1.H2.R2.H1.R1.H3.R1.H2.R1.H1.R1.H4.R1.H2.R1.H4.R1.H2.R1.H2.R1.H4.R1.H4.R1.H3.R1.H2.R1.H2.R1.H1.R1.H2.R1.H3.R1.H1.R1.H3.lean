import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s17564 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113261912113206) (lf 90119) (lf 90119)) (node (lf 532543) (lf 93462246801420) (lf 532543) (lf 532543)) (lf 16040943823) (lf 3342691)) (node (node (lf 48932092846101) (lf 105014769303564) (lf 48932092846101) (lf 48932092846101)) (node (lf 100949364644900102929465358) (lf 97860293378068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872528070710259515448) (lf 8855220860888101011472)) (node (node (lf 352291) (lf 134155384815672) (lf 352291) (lf 352291)) (node (lf 134155184283858) (lf 1098976173398310960) (lf 134155184283858) (lf 134155184283858)) (lf 2105595) (lf 1116992771199516696)) (node (node (lf 64325524299797) (lf 93461709930504) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 972891874627551288) (lf 778319) (lf 778319)) (lf 3309867) (lf 954865381221548076))) (node (node (node (lf 1206988890464952330) (lf 9298113881832055013440) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 140750441922748) (lf 972875381952888844) (lf 140750441922748) (lf 140750441922748)) (lf 17248952557) (lf 3424633)) (node (node (lf 18143888187405) (lf 6375735316) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465169) (lf 936852081955274772) (lf 5436465169) (lf 5436465169)) (lf 16980599019) (lf 8855301925681393827856)) (node (node (lf 59926672416811) (lf 1004417079401119814) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798001593970114710) (lf 108856349327408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034801) (lf 16912449560)) (node (node (lf 66524279136281) (lf 846774590507466760) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 8117540273311982485564) (lf 1892455) (lf 1892455)) (lf 3522871) (lf 1117024657037197356))) (node (node (node (lf 44533509398541) (lf 131955623329876) (lf 44533509398541) (lf 44533509398541)) (node (lf 5436399685) (lf 129749620391948) (lf 5436399685) (lf 5436399685)) (lf 9224480056519836713138) (lf 702640708586242064)) (node (node (lf 221207) (lf 6375899174) (lf 221207) (lf 221207)) (node (lf 133605361377491) (lf 1098993765584617492) (lf 133605361377491) (lf 133605361377491)) (lf 139105067245805) (lf 864776894657298456)) (node (node (lf 130854635823246) (lf 972892974609006674) (lf 130854635823246) (lf 130854635823246)) (node (lf 51133398278219) (lf 1098993765584617520) (lf 51133398278219) (lf 51133398278219)) (lf 3244301) (lf 7822284264148849655836)) (node (node (lf 9224227824150620029082) (lf 909830483788398600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742763) (lf 9003002018643323879512) (lf 7315742763) (lf 7315742763)) (lf 3227973) (lf 113261375242286))) (node (node (node (lf 46731190542357) (lf 12818186248) (lf 46731190542357) (lf 46731190542357)) (node (lf 99740291233317385788735498) (lf 93461709930516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 138555110105300) (lf 85771570872336)) (node (node (lf 1564823) (lf 115461539381296) (lf 1564823) (lf 1564823)) (node (lf 51133264076869) (lf 93463052222506) (lf 51133264076869) (lf 51133264076869)) (lf 9445872513900345131228) (lf 837765192095219736)) (node (node (lf 92487031301390908245950482) (lf 129749619933192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567320846287716436) (lf 1098981670956531768) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3473689) (lf 11677319212)) (node (node (lf 68723839311917) (lf 972891874627551240) (lf 68723839311917) (lf 68723839311917)) (lf 13429788193594314407980) (lf 3277139) (lf 12885426228)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (node (lf 1581247) (lf 936842186350477324) (lf 1581247) (lf 1581247)) (lf 16040714415) (lf 3309933)) (node (node (lf 84628054252200188107210772) (lf 105015977410572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 131405666967751) (lf 4563861524) (lf 131405666967751) (lf 131405666967751)) (lf 13872528070710125068344) (lf 864770297587728400)) (node (node (lf 10847144912192639614982) (lf 936852082962071612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103366625961301253300994070) (lf 111055640920112) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2105535) (lf 12885426200)) (node (node (lf 31339772796967) (lf 972870983906312200) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 1062968266563715128) (lf 876645) (lf 876645)) (lf 3408175) (lf 1080969471201902636))) (node (node (node (lf 5301739535) (lf 136352327729216) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 108856349229068) (lf 581699) (lf 581699)) (lf 1990771) (lf 3539321)) (node (node (lf 51131384569869) (lf 6375899156) (lf 51131384569869) (lf 51131384569869)) (node (lf 14027448465) (lf 115454224400404) (lf 14027448465) (lf 14027448465)) (lf 16846315707) (lf 8855391997673941401616)) (node (node (lf 33538393350157) (lf 936859779543466058) (lf 33538393350157) (lf 33538393350157)) (node (lf 8120901719) (lf 120952453627952) (lf 8120901719) (lf 8120901719)) (lf 17249050865) (lf 837755296490553372)) (node (node (lf 66524816023577) (lf 1098976173398310920) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892551) (lf 972891874627551300) (lf 1892551) (lf 1892551)) (lf 3440955) (lf 11677368366))) (node (node (node (lf 82209907429036952849072140) (lf 131955757547606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 5436399625) (lf 1062958370958917644) (lf 5436399625) (lf 5436399625)) (lf 66528305913909) (lf 819734300642705424)) (node (node (lf 778263) (lf 122606955462698) (lf 778263) (lf 778263)) (node (lf 133055538430163) (lf 1098999263142838292) (lf 133055538430163) (lf 133055538430163)) (lf 139105067180221) (lf 1134992876326060056)) (node (node (lf 35737416622097) (lf 1062968266563772504) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003542139091) (lf 1098999263142838320) (lf 138003542139091) (lf 138003542139091)) (lf 3408145) (lf 113260167282716)) (node (node (lf 35738222026805) (lf 990895278289027080) (lf 35738222026805) (lf 35738222026805)) (lf 15906726091) (lf 3162439) (lf 119858445107246))) (node (node (node (lf 10182981046451145187346) (lf 103358321360904) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129207314800843) (lf 1098971775351734292) (lf 129207314800843) (lf 129207314800843)) (lf 16712130803) (lf 819734300642869264)) (node (node (lf 8191210140627507527822) (lf 122607492333618) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933972254741) (lf 846770192997908522) (lf 48933972254741) (lf 48933972254741)) (lf 9335178535360133824700) (lf 1116988373152940056)) (node (node (lf 133053390700723) (lf 4563566600) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733455517) (lf 115454224400440) (lf 121510733455517) (lf 121510733455517)) (lf 3391773) (lf 102258474123308)) (node (node (lf 68723570810909) (lf 1062968266563715080) (lf 68723570810909) (lf 68723570810909)) (lf 16175177963) (lf 3211609) (lf 14227767348)))) (node (node (node (node (lf 1006739467) (lf 116560715481146) (lf 1006739467) (lf 1006739467)) (node (lf 1581121) (lf 3758489612) (lf 1581121) (lf 1581121)) (lf 13577380161132323242064) (lf 3457393)) (node (node (lf 6107144219) (lf 114355585286156) (lf 6107144219) (lf 6107144219)) (node (lf 131405532684431) (lf 115454224302100) (lf 131405532684431) (lf 131405532684431)) (lf 17249018101) (lf 7084369458605781860368)) (node (node (lf 90068884532266470469812234) (lf 114355585286212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804250415315) (lf 120952453529648) (lf 135804250415315) (lf 135804250415315)) (lf 2023647) (lf 981901273039798296)) (node (node (lf 135252682399922) (lf 103358119936008) (lf 135252682399922) (lf 135252682399922)) (node (lf 106994141370981130044981282) (lf 936852081955340348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419) (lf 1080980466318344236))) (node (node (node (lf 11745239183) (lf 117661569302606) (lf 11745239183) (lf 11745239183)) (node (lf 1630279) (lf 103358656905228) (lf 1630279) (lf 1630279)) (lf 16846332147) (lf 3416479)) (node (node (lf 120957017759898) (lf 118753631862804) (lf 120957017759898) (lf 120957017759898)) (node (lf 102158438020456222141603906) (lf 134148203773972) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2072701) (lf 131951059927056)) (node (node (lf 90673421238059478307651596) (lf 1062960569982378058) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973385241) (lf 972886377069330480) (lf 5973385241) (lf 5973385241)) (lf 17248952513) (lf 8855220867485170778140)) (node (node (lf 94905178124558541550665754) (lf 111055640920072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1974503) (lf 990910671452045380) (lf 1974503) (lf 1974503)) (lf 3375425) (lf 100067235512366))) (node (node (node (lf 114359947894926) (lf 136354072559706) (lf 114359947894926) (lf 114359947894926)) (node (lf 5973254153) (lf 1098992666072973324) (lf 5973254153) (lf 5973254153)) (lf 139104933028083) (lf 1080943082922508304)) (node (node (lf 1319055) (lf 936842187357421610) (lf 1319055) (lf 1319055)) (node (lf 48933972369477) (lf 4563861542) (lf 48933972369477) (lf 48933972369477)) (lf 141304224719037) (lf 105557411594264)) (node (node (lf 62126769446957) (lf 1342275592) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029675162) (lf 9002857882564526833714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522833) (lf 117658213859356)) (node (node (lf 68723570860085) (lf 114354578554888) (lf 68723570860085) (lf 68723570860085)) (lf 16846250187) (lf 3244363) (lf 9150666020136072118318))) (node (node (node (lf 1237015) (lf 114355585286152) (lf 1237015) (lf 1237015)) (node (lf 15906611403) (lf 4563795988) (lf 15906611403) (lf 15906611403)) (lf 16577880279) (lf 9664036880)) (node (node (lf 4362346525) (lf 12818350136) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045589) (lf 8707709972986590625834) (lf 64327672045589) (lf 64327672045589)) (lf 1056863) (lf 105557411659800)) (node (node (lf 31339638579221) (lf 120952453234696) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353237) (lf 134148203774008) (lf 16980353237) (lf 16980353237)) (lf 3359007) (lf 131948911951916)) (node (node (lf 139100906021021) (lf 103358119706636) (lf 139100906021021) (lf 139100906021021)) (lf 1957999) (lf 3539291) (lf 16107044916)))) (node (node (node (node (lf 5033517067) (lf 113262583201856) (lf 5033517067) (lf 5033517067)) (node (lf 96718788228421268288241696) (lf 118753161773068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13577380161132323012656) (lf 3277173)) (node (node (lf 14698373275) (lf 129749620613132) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125265038) (lf 134148203675668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153058410315284696) (lf 102264245534736)) (node (node (lf 15704899755) (lf 129755190755396) (lf 15704899755) (lf 15704899755)) (node (lf 9076798002144061571270) (lf 972880879511109680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445859000902036996286) (lf 14362001432)) (node (node (lf 31339772813337) (lf 118753161773064) (lf 31339772813337) (lf 31339772813337)) (node (lf 16242262246) (lf 7969885255928744820796) (lf 16242262246) (lf 16242262246)) (lf 3424565) (lf 14630469676))) (node (node (node (lf 26939175854093) (lf 138552290541646) (lf 26939175854093) (lf 26939175854093)) (node (lf 126458200178887) (lf 1062952873400696844) (lf 126458200178887) (lf 126458200178887)) (lf 16577880243) (lf 3383707)) (node (node (lf 120958896832669) (lf 12818186278) (lf 120958896832669) (lf 120958896832669)) (node (lf 102158438020456222074355730) (lf 1098987168514752532) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727329366077) (lf 9298239956233342550032)) (node (node (lf 131403384971407) (lf 1004421478118785104) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354006221012) (lf 972891874627551280) (lf 136354006221012) (lf 136354006221012)) (lf 3227913) (lf 100066027552796)) (node (node (lf 103916399583387) (lf 129749620293640) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925227) (lf 7969930297422576746566) (lf 1925227) (lf 1925227)) (lf 3506497) (lf 8855274920576303972398))) (node (node (node (lf 3422724115) (lf 12818571332) (lf 3422724115) (lf 3422724115)) (node (lf 12175328519692063694914) (lf 1062968266563715084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1135043461982863572) (lf 702640710196887568)) (node (node (lf 1269903) (lf 105015977410608) (lf 1269903) (lf 1269903)) (node (lf 51132995624981) (lf 846770192460939306) (lf 51132995624981) (lf 51132995624981)) (lf 139104664527069) (lf 131948911886360)) (node (node (lf 11216124826914795126800) (lf 103358119641096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 68725718605909) (lf 103358656905272) (lf 68725718605909) (lf 68725718605909)) (lf 3326229) (lf 95661001654316)) (node (node (lf 35738221977645) (lf 134148203773960) (lf 35738221977645) (lf 35738221977645)) (lf 1941613) (lf 3440975) (lf 1080963973643681844))) (node (node (node (lf 14429905047) (lf 129749620613128) (lf 14429905047) (lf 14429905047)) (node (lf 15839396042) (lf 118753161773076) (lf 15839396042) (lf 15839396042)) (lf 16577650871) (lf 6715398548333900709904)) (node (node (lf 10805813393) (lf 114355585286200) (lf 10805813393) (lf 10805813393)) (node (lf 134705007206611) (lf 936846584397054000) (lf 134705007206611) (lf 134705007206611)) (lf 974959) (lf 138546787024920)) (node (node (lf 64324987412501) (lf 103358119854088) (lf 64324987412501) (lf 64324987412501)) (node (lf 1135028616763703452) (lf 1062958370958917688) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162407) (lf 954863182198259756)) (node (node (lf 1135012671898730652) (lf 115454224007180) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16175194347) (lf 3277149) (lf 7822284278442500816950))))) (node (node (node (node (node (lf 155655) (lf 116560447045686) (lf 155655) (lf 155655)) (node (lf 516155) (lf 846770192460890124) (lf 516155) (lf 516155)) (lf 16040943791) (lf 3178861)) (node (node (lf 48932092846089) (lf 93464864047116) (lf 48932092846089) (lf 48932092846089)) (node (lf 100949364644900102929432590) (lf 846774590507466772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 113643749955258445950812216) (lf 9150368766067990708240)) (node (node (lf 417827) (lf 105015977476156) (lf 417827) (lf 417827)) (node (lf 134155184308437) (lf 103358120001584) (lf 134155184308437) (lf 134155184308437)) (lf 2105591) (lf 12482723864)) (node (node (lf 11363464596172608782356) (lf 93462246801416) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1827035) (lf 1098992666072973368) (lf 1827035) (lf 1827035)) (lf 3375405) (lf 12482723884))) (node (node (node (lf 1206988891270258698) (lf 117660629778496) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1153027620231151776) (lf 1098976173398310924) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16175177937) (lf 3449251)) (node (node (lf 33537050976269) (lf 6375800852) (lf 33537050976269) (lf 33537050976269)) (node (lf 62127843434513) (lf 972880879511109652) (lf 62127843434513) (lf 62127843434513)) (lf 16980599003) (lf 9150449830861283524624)) (node (node (lf 33538124898317) (lf 990900776048754758) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777753) (lf 114354578554928) (lf 1777753) (lf 1777753)) (lf 8658034753) (lf 1117024657037197336)) (node (node (lf 35737953542169) (lf 97861098684424) (lf 35737953542169) (lf 35737953542169)) (node (lf 6912794663) (lf 936857579513495620) (lf 6912794663) (lf 6912794663)) (lf 3178809) (lf 819750793317351470))) (node (node (node (lf 26940249612297) (lf 136353669906516) (lf 26940249612297) (lf 26940249612297)) (node (lf 5973270597) (lf 134148203773964) (lf 5973270597) (lf 5973270597)) (lf 2007157) (lf 79167790186512)) (node (node (lf 221199) (lf 134153237332006) (lf 221199) (lf 221199)) (node (lf 1089990970954121427) (lf 990910671452045332) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139105067245789) (lf 10469212184)) (node (node (lf 35737416622125) (lf 990907373118521426) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961242) (lf 990910671452045360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293453) (lf 105563585773596)) (node (node (lf 9224227824150619963546) (lf 936852081955274760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181262891) (lf 3260741) (lf 116559910174766))) (node (node (node (lf 46732801155093) (lf 4228317192) (lf 46732801155093) (lf 46732801155093)) (node (lf 14698537163) (lf 93462246801428) (lf 14698537163) (lf 14698537163)) (lf 8121147479) (lf 8855139796094808195088)) (node (node (lf 1826967) (lf 129755190755376) (lf 1826967) (lf 1826967)) (node (lf 64327672078421) (lf 972870983906426922) (lf 64327672078421) (lf 64327672078421)) (lf 9445872513900345131196) (lf 864786790262095896)) (node (node (lf 92487031319405306755432466) (lf 3221389320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567303803656110108) (lf 108856349327416) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3490073) (lf 1080959575597105196)) (node (node (lf 68723839311901) (lf 972892974139195400) (lf 68723839311901) (lf 68723839311901)) (lf 13429788191944845590572) (lf 3359063) (lf 1080969471201902644)))) (node (node (node (node (lf 4765048839) (lf 9150666024534118629430) (lf 4765048839) (lf 4765048839)) (node (lf 1564859) (lf 972870983906312204) (lf 1564859) (lf 1564859)) (lf 8855513644349823500462) (lf 3342701)) (node (node (lf 84628054252200188107210760) (lf 12818350092) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912858267791) (lf 108856349229076) (lf 114912858267791) (lf 114912858267791)) (lf 16712130805) (lf 954842291477315600)) (node (node (lf 1400875) (lf 990895278490615868) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 114354578456624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056439) (lf 1080969471201902616)) (node (node (lf 93696104730989123407855638) (lf 1062942977795899400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 1098999263142838328) (lf 876647) (lf 876647)) (lf 3178801) (lf 1116998268757737516))) (node (node (node (lf 5301723147) (lf 138551351017536) (lf 5301723147) (lf 5301723147)) (node (lf 614467) (lf 114354578456588) (lf 614467) (lf 614467)) (lf 7852679251) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 111057050353684) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16174948497) (lf 118753161936916) (lf 16174948497) (lf 16174948497)) (lf 16846250203) (lf 9298113855443775946768)) (node (node (lf 59927477755949) (lf 945866978798223434) (lf 59927477755949) (lf 59927477755949)) (node (lf 5973401625) (lf 129749620391984) (lf 5973401625) (lf 5973401625)) (lf 17249050817) (lf 954848888547016732)) (node (node (lf 11511308765289750364184) (lf 103358120001544) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16040911047) (lf 972892974139195460) (lf 16040911047) (lf 16040911047)) (lf 3473723) (lf 1080959575597154350))) (node (node (node (lf 82209907429036952849072136) (lf 136353804124246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 5973270537) (lf 945870276460675084) (lf 5973270537) (lf 5973270537)) (lf 68727329169461) (lf 864770297587499024)) (node (node (lf 86441664369572614215221262) (lf 860290894329774122) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133055538446547) (lf 4563796006) (lf 133055538446547) (lf 133055538446547)) (lf 139105067049149) (lf 95660598984728)) (node (node (lf 62126769446959) (lf 1062970465587028060) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003407855819) (lf 1099008059235991600) (lf 138003407855819) (lf 138003407855819)) (lf 3440913) (lf 116558702215196)) (node (node (lf 35738222026797) (lf 1062952873400696840) (lf 35738222026797) (lf 35738222026797)) (lf 15906726059) (lf 3260743) (lf 131953073193006))) (node (node (node (lf 10182981059645284720658) (lf 6375899144) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 128657491869899) (lf 97859890708500) (lf 128657491869899) (lf 128657491869899)) (lf 16712130791) (lf 837748699420786704)) (node (node (lf 1318945) (lf 936846585403932722) (lf 1318945) (lf 1318945)) (node (lf 64327403610133) (lf 7305757423382114566186) (lf 64327403610133) (lf 64327403610133)) (lf 9445872510601273245884) (lf 1135002771930857496)) (node (node (lf 16241836211) (lf 108856348934152) (lf 16241836211) (lf 16241836211)) (node (lf 16980353243) (lf 118753161936952) (lf 16980353243) (lf 16980353243)) (lf 3440925) (lf 105557411659820)) (node (node (lf 68723570745373) (lf 1099008059235991560) (lf 68723570745373) (lf 68723570745373)) (lf 16980484331) (lf 3277145) (lf 1080980466318344244)))) (node (node (node (node (lf 1812045835) (lf 117660227125306) (lf 1812045835) (lf 1812045835)) (node (lf 35738222010417) (lf 103358119936012) (lf 35738222010417) (lf 35738222010417)) (lf 13577380161132323242032) (lf 3482023)) (node (node (lf 6107389979) (lf 115455096930316) (lf 6107389979) (lf 6107389979)) (node (lf 8781650092566125297862) (lf 118753161838612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303956283609) (lf 100065222246416)) (node (node (lf 129205167055019) (lf 115455096930372) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415303) (lf 129749620293680) (lf 135804250415303) (lf 135804250415303)) (lf 2023615) (lf 14227767320)) (node (node (lf 1107989974220161174) (lf 4563795976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 972880879511175228) (lf 1925351) (lf 1925351)) (lf 3326259) (lf 1117009263874179116))) (node (node (node (lf 13892722831) (lf 119860592590926) (lf 13892722831) (lf 13892722831)) (node (lf 5839118407) (lf 891816085010481164) (lf 5839118407) (lf 5839118407)) (lf 16443662547) (lf 3473789)) (node (node (lf 990895282853224602) (lf 120952655151124) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 102157552558725185994768402) (lf 972886377069330452) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727732084845) (lf 136349106503696)) (node (node (lf 1433647) (lf 1098989367538212938) (lf 1433647) (lf 1433647)) (node (lf 8120901657) (lf 1062958370958917680) (lf 8120901657) (lf 8120901657)) (lf 3162371) (lf 864776894657495068)) (node (node (lf 94905178124558541550600218) (lf 114354578456584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2040039) (lf 1062968266563715140) (lf 2040039) (lf 2040039)) (lf 3408193) (lf 8855256906177794457646))) (node (node (node (lf 13959831694) (lf 138553095848026) (lf 13959831694) (lf 13959831694)) (node (lf 5973352457) (lf 972892974139195404) (lf 5973352457) (lf 5973352457)) (lf 136905641320661) (lf 1116971880478343184)) (node (node (lf 1564833) (lf 105015306240048) (lf 1564833) (lf 1564833)) (node (lf 64327403610195) (lf 118753161838630) (lf 64327403610195) (lf 64327403610195)) (lf 141304224653533) (lf 113254932512792)) (node (node (lf 62125695672337) (lf 93461307031560) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029609626) (lf 1098976173398458418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773) (lf 119857237147676)) (node (node (lf 33539064438813) (lf 115454224400392) (lf 33539064438813) (lf 33539064438813)) (lf 16846250155) (lf 3260747) (lf 9298239972726016966702))) (node (node (node (lf 3691192343) (lf 122609505796104) (lf 3691192343) (lf 3691192343)) (node (lf 15906611409) (lf 108856349163540) (lf 15906611409) (lf 15906611409)) (lf 16577880247) (lf 1080943082922672144)) (node (node (lf 2214797329) (lf 14965833784) (lf 2214797329) (lf 2214797329)) (node (lf 64327135043605) (lf 97860293378096) (lf 64327135043605) (lf 64327135043605)) (lf 1056831) (lf 426008)) (node (node (lf 64325255864371) (lf 129749619998728) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832803997) (lf 936857579513495608) (lf 14832803997) (lf 14832803997)) (lf 3440927) (lf 138546787024940)) (node (node (lf 139101174472861) (lf 4563566604) (lf 139101174472861) (lf 139101174472861)) (lf 7584211023) (lf 3178845) (lf 16643981364)))) (node (node (node (node (lf 24740957921293) (lf 116561118134336) (lf 24740957921293) (lf 24740957921293)) (node (lf 96718788228421268288176160) (lf 120952453464076) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 13577380161132188794928) (lf 3309941)) (node (node (lf 1286173) (lf 134148203995148) (lf 1286173) (lf 1286173)) (node (lf 8781650092016033906830) (lf 103358656905236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615675) (lf 8855274904083629555728)) (node (node (lf 15704998059) (lf 129749620613188) (lf 15704998059) (lf 15704998059)) (node (lf 8191327264458147414166) (lf 990895278289027120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067577) (lf 14630469656)) (node (node (lf 66524279136309) (lf 129749620228104) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852630117) (lf 8707755018878469062716) (lf 7852630117) (lf 7852630117)) (lf 3359031) (lf 16107044908))) (node (node (node (lf 26939175854089) (lf 8043744303011894837332) (lf 26939175854089) (lf 26939175854089)) (node (lf 14362984647) (lf 114354578554892) (lf 14362984647) (lf 14362984647)) (lf 16846315731) (lf 3408255)) (node (node (lf 270363) (lf 105015306240038) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 990906273405468692) (lf 120410953392339) (lf 120410953392339)) (lf 68726792364093) (lf 85764859985944)) (node (node (lf 104465350082702) (lf 990906273606893648) (lf 104465350082702) (lf 104465350082702)) (node (lf 14564376788) (lf 1098992666072973360) (lf 14564376788) (lf 14564376788)) (lf 3326217) (lf 7084387479601361141788)) (node (node (lf 138001394393259) (lf 134148203675656) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449976939) (lf 8117540278809540624454) (lf 7449976939) (lf 7449976939)) (lf 3522881) (lf 105564793733166))) (node (node (node (lf 5570207763) (lf 120959097626716) (lf 5570207763) (lf 5570207763)) (node (lf 12175256455500754599946) (lf 3758407700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 138555110105330) (lf 6862891436130552741904)) (node (node (lf 1564827) (lf 12818350128) (lf 1564827) (lf 1564827)) (node (lf 64327135158341) (lf 93463052156970) (lf 64327135158341) (lf 64327135158341)) (lf 139104664527037) (lf 136347495268376)) (node (node (lf 1466419) (lf 114354578096136) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 891816085010481208) (lf 51133398294557) (lf 51133398294557)) (lf 3375385) (lf 819750793317302316)) (node (node (lf 35738221977629) (lf 936857579513495560) (lf 35738221977629) (lf 35738221977629)) (lf 68727060930605) (lf 3490127) (lf 1116992771199516724))) (node (node (node (lf 31338296188949) (lf 134148203995144) (lf 31338296188949) (lf 31338296188949)) (node (lf 15839494346) (lf 120952453464084) (lf 15839494346) (lf 15839494346)) (lf 2039929) (lf 6862972500923845558288)) (node (node (lf 12953329821) (lf 118760074313784) (lf 12953329821) (lf 12953329821)) (node (lf 134705007239381) (lf 945853783786012720) (lf 134705007239381) (lf 134705007239381)) (lf 974943) (lf 864791188308672536)) (node (node (lf 33538930286613) (lf 4563714056) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826911) (lf 1098987168514752568) (lf 1826911) (lf 1826911)) (lf 3227943) (lf 12214255660)) (node (node (lf 1135012671898730652) (lf 118753161543692) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16175194343) (lf 3318163) (lf 105565330604086))))) (node (node (node (node (node (lf 155659) (lf 117659958689846) (lf 155659) (lf 155659)) (node (lf 516151) (lf 93463052107788) (lf 516151) (lf 516151)) (lf 16040911055) (lf 3244397)) (node (node (lf 84626873552489231146975240) (lf 12818186252) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 114912858300615) (lf 1098976173398310932) (lf 114912858300615) (lf 114912858300615)) (lf 13872496543863466033208) (lf 9297942718657935556624)) (node (node (lf 56628540137479) (lf 103360468910140) (lf 56628540137479) (lf 56628540137479)) (node (lf 1761367) (lf 4563861552) (lf 1761367) (lf 1761367)) (lf 2105583) (lf 1080966172666970136)) (node (node (lf 11363716799950966136882) (lf 846770192460890120) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827031) (lf 1098993765584617528) (lf 1827031) (lf 1827031)) (lf 3457325) (lf 954868679756480556))) (node (node (node (lf 1206988891270283277) (lf 119859653066816) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 140750441922720) (lf 103358120001548) (lf 140750441922720) (lf 140750441922720)) (lf 17248952529) (lf 3473785)) (node (node (lf 51129237020685) (lf 14965735444) (lf 51129237020685) (lf 51129237020685)) (node (lf 7583965201) (lf 1098981670956531732) (lf 7583965201) (lf 7583965201)) (lf 16980598971) (lf 113259361976336)) (node (node (lf 59927477723179) (lf 1062958370959122502) (lf 59927477723179) (lf 59927477723179)) (node (lf 5973401685) (lf 115454224400432) (lf 5973401685) (lf 5973401685)) (lf 8657969217) (lf 1135039055815114776)) (node (node (lf 66524816023605) (lf 972875381952888840) (lf 66524816023605) (lf 66524816023605)) (node (lf 1958119) (lf 972886377069330500) (lf 1958119) (lf 1958119)) (lf 3359035) (lf 864786790262145070))) (node (node (node (lf 44533509398537) (lf 138552693194836) (lf 44533509398537) (lf 44533509398537)) (node (lf 4765294601) (lf 936857579513495564) (lf 4765294601) (lf 4765294601)) (lf 68727597867093) (lf 783705503086870544)) (node (node (lf 778267) (lf 105014769352746) (lf 778267) (lf 778267)) (node (lf 119861130461395) (lf 1062968266563715092) (lf 119861130461395) (lf 119861130461395)) (lf 139105067245757) (lf 1080949679992307736)) (node (node (lf 26941189365777) (lf 1062964968028889170) (lf 26941189365777) (lf 26941189365777)) (node (lf 104576584825608357357895706) (lf 1062968266563715120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221) (lf 9150449837458353291292)) (node (node (lf 9224227823600260169882) (lf 945859281344233480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040960235) (lf 3293509) (lf 9150539919346505515054))) (node (node (node (lf 46732801187861) (lf 12818251784) (lf 46732801187861) (lf 46732801187861)) (node (lf 15772278987) (lf 846770192460890132) (lf 15772278987) (lf 15772278987)) (lf 8121147447) (lf 783705503087034384)) (node (node (lf 1564815) (lf 134153237332016) (lf 1564815) (lf 1564815)) (node (lf 51133264076821) (lf 990885382684344362) (lf 51133264076821) (lf 51133264076821)) (lf 9445872513900345000124) (lf 11677319192)) (node (node (lf 133603213631667) (lf 3758260232) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853205) (lf 111055641018424) (lf 14832853205) (lf 14832853205)) (lf 3522841) (lf 1116988373152940076)) (node (node (lf 33538661785629) (lf 1098993765584617480) (lf 33538661785629) (lf 33538661785629)) (lf 13429788193594314358828) (lf 3424599) (lf 1116998268757737524)))) (node (node (node (node (lf 1677860873) (lf 105565599039546) (lf 1677860873) (lf 1677860873)) (node (lf 1564855) (lf 1062942977795899404) (lf 1564855) (lf 1564855)) (lf 1974385) (lf 3285391)) (node (node (lf 84628054252200188107194376) (lf 6375899148) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 131405532717255) (lf 111055640920084) (lf 131405532717255) (lf 131405532717255)) (lf 136905775554777) (lf 9664102416)) (node (node (lf 32438747504683) (lf 108858027065412) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215052822) (lf 115454224302128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056431) (lf 1116998268757737496)) (node (node (lf 93696104730989123407757334) (lf 97859890708488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 1099008059235991608) (lf 942183) (lf 942183)) (lf 3211569) (lf 13825065004))) (node (node (node (lf 5301723143) (lf 9150666030031676768320) (lf 5301723143) (lf 5301723143)) (node (lf 680003) (lf 118753161838604) (lf 680003) (lf 680003)) (lf 7852679219) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 114355585286164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131955422773392) (lf 120952453627924) (lf 131955422773392) (lf 131955422773392)) (lf 16846250171) (lf 117657408552976)) (node (node (lf 59926672416781) (lf 972888576562495562) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526426882073) (lf 134148203774000) (lf 66526426882073) (lf 66526426882073)) (lf 17249018097) (lf 10469343260)) (node (node (lf 1531963) (lf 4563861512) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 990907372917112900) (lf 16577781959) (lf 16577781959)) (lf 3506491) (lf 1135002771930906670))) (node (node (node (lf 82209907429036952849055752) (lf 138552827412566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 5973352517) (lf 990906273405468684) (lf 5973352517) (lf 5973352517)) (lf 112434528969722038816768052) (lf 954842291477086224)) (node (node (lf 1319067) (lf 105014769516586) (lf 1319067) (lf 1319067)) (node (lf 1744981) (lf 114354578391078) (lf 1744981) (lf 1744981)) (lf 141304224719085) (lf 3490021400)) (node (node (lf 62125695688721) (lf 1098999263142862940) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 846774590507515954) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297) (lf 8855392004271011168284)) (node (node (lf 35738222026781) (lf 1098981670956531720) (lf 35738222026781) (lf 35738222026781)) (lf 16040943819) (lf 3424585) (lf 136351119769646))) (node (node (node (lf 10182981059645553156114) (lf 108858027065352) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 14832771275) (lf 3758489620) (lf 14832771275) (lf 14832771275)) (lf 16712130775) (lf 864770297587662864)) (node (node (lf 2214830105) (lf 972875382422962226) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045637) (lf 7674692304856976687146) (lf 64327672045637) (lf 64327672045637)) (lf 1056887) (lf 100059182432280)) (node (node (lf 16241868979) (lf 115454224007176) (lf 16241868979) (lf 16241868979)) (node (lf 14832853149) (lf 120952453627960) (lf 14832853149) (lf 14832853149)) (lf 3490077) (lf 116553870114860)) (node (node (lf 106115557187741) (lf 3221389324) (lf 106115557187741) (lf 106115557187741)) (lf 16980517101) (lf 3359067) (lf 14362001460)))) (node (node (node (node (lf 2885787659) (lf 119859250413626) (lf 2885787659) (lf 2885787659)) (node (lf 96716463925156082222497824) (lf 4563795980) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 13577312605488510795824) (lf 3506545)) (node (node (lf 12550643867) (lf 118753631862796) (lf 12550643867) (lf 12550643867)) (node (lf 8191291231262545068174) (lf 120952453529620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114393) (lf 8855256889685120040976)) (node (node (lf 12483674283) (lf 118753631862852) (lf 12483674283) (lf 12483674283)) (node (lf 119311441649815) (lf 134148203675696) (lf 119311441649815) (lf 119311441649815)) (lf 1958111) (lf 1117009263874179096)) (node (node (lf 135252682399894) (lf 108856349163528) (lf 135252682399894) (lf 135252682399894)) (node (lf 1990887) (lf 1062952873400762428) (lf 1990887) (lf 1990887)) (lf 3375413) (lf 1135023662652096556))) (node (node (node (lf 13892968591) (lf 131955220676686) (lf 13892968591) (lf 13892968591)) (node (lf 98531217821735768159698950) (lf 936852081955274764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16443662515) (lf 3539325)) (node (node (lf 990895282853224602) (lf 129749620613140) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 102158438002440724053245970) (lf 990900775847247892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 70926889558125) (lf 138548129792016)) (node (node (lf 26941189349415) (lf 945870277333106768) (lf 26941189349415) (lf 26941189349415)) (node (lf 12691900403601495457816) (lf 1098987168514752560) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3187075) (lf 10469408796)) (node (node (lf 103916399648939) (lf 118753161838600) (lf 103916399648939) (lf 103916399648939)) (node (lf 2040049) (lf 1098997064119550020) (lf 2040049) (lf 2040049)) (lf 3440961) (lf 9150404811357684154414))) (node (node (node (lf 114359947894926) (lf 136355548954736) (lf 114359947894926) (lf 114359947894926)) (node (lf 12101460473105837752328) (lf 1098993765584617484) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 139104664576213) (lf 1134986279256260624)) (node (node (lf 1826977) (lf 12818251824) (lf 1826977) (lf 1826977)) (node (lf 48933972369429) (lf 801734195516145706) (lf 48933972369429) (lf 48933972369429)) (lf 141304224653501) (lf 116553870049304)) (node (node (lf 62126769446929) (lf 3221323784) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956382669815962) (lf 9002920932959310135346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077) (lf 131951865233436)) (node (node (lf 68723570860077) (lf 118753161936904) (lf 68723570860077) (lf 68723570860077)) (lf 15772246187) (lf 3342667) (lf 864791188308672564))) (node (node (node (lf 5838675991) (lf 118753631862792) (lf 5838675991) (lf 5838675991)) (node (lf 129757137731786) (lf 114354578391060) (lf 129757137731786) (lf 129757137731786)) (lf 16577781975) (lf 1116971880478507024)) (node (node (lf 4362346521) (lf 122608834625592) (lf 4362346521) (lf 4362346521)) (node (lf 121510599237843) (lf 97861098684464) (lf 121510599237843) (lf 121510599237843)) (lf 1007735) (lf 131948911951896)) (node (node (lf 33538661834773) (lf 134148203380744) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103053717661) (lf 972886377069330488) (lf 139103053717661) (lf 139103053717661)) (lf 3490079) (lf 864791188308672556)) (node (node (lf 105565801365660) (lf 108856348934156) (lf 105565801365660) (lf 105565801365660)) (lf 7584210991) (lf 3195229) (lf 16912449588)))) (node (node (node (node (lf 9887652997286160605194) (lf 8855392024062220468288) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 96718788228421268019740704) (lf 129749620228108) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175194349) (lf 3252619)) (node (node (lf 15944730714125) (lf 12818104340) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712209) (lf 891816085010481172) (lf 1712209) (lf 1712209)) (lf 8255135803) (lf 7822284257551779889168)) (node (node (lf 33538393350187) (lf 134148203995204) (lf 33538393350187) (lf 33538393350187)) (node (lf 9076798002144061571222) (lf 1062952873400696880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067569) (lf 16107044888)) (node (node (lf 35737953558553) (lf 134148203610120) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693637) (lf 8117504244514963456060) (lf 7315693637) (lf 7315693637)) (lf 3408183) (lf 16643981356))) (node (node (node (lf 26939175837705) (lf 117661971955796) (lf 26939175837705) (lf 26939175837705)) (node (lf 15436726471) (lf 115454224400396) (lf 15436726471) (lf 15436726471)) (lf 16846315699) (lf 360483)) (node (node (lf 270351) (lf 12818251814) (lf 270351) (lf 270351)) (node (lf 133605092925651) (lf 972892974139195412) (lf 133605092925651) (lf 133605092925651)) (lf 114852675792889672658419772) (lf 85765396856856)) (node (node (lf 130854635823274) (lf 1062963868517261392) (lf 130854635823274) (lf 130854635823274)) (node (lf 16644776150) (lf 972892974139195440) (lf 16644776150) (lf 16644776150)) (lf 3178765) (lf 102265050841116)) (node (node (lf 7010609527555859234970) (lf 103358656905224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255283307) (lf 8707836089169320017990) (lf 8255283307) (lf 8255283307)) (lf 3547567) (lf 8855301942174068244526))) (node (node (node (lf 5570453523) (lf 6375440392) (lf 5570453523) (lf 5570453523)) (node (lf 12175328513094792527882) (lf 103358119854100) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 136355885498580) (lf 7084252365015470014480)) (node (node (lf 1826971) (lf 6375899184) (lf 1826971) (lf 1826971)) (node (lf 46734814781461) (lf 1062942977795948586) (lf 46734814781461) (lf 46734814781461)) (lf 139104664395965) (lf 95661001654296)) (node (node (lf 32439284441139) (lf 118753161478152) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605853) (lf 972880879511109688) (lf 68725718605853) (lf 68725718605853)) (lf 3408153) (lf 837765192095219756)) (node (node (lf 68723839311925) (lf 972886377069330440) (lf 68723839311925) (lf 68723839311925)) (lf 13429788193594314408036) (lf 3162451) (lf 12482723892))) (node (node (node (lf 31337759285257) (lf 6375505932) (lf 31337759285257) (lf 31337759285257)) (node (lf 15839494352) (lf 129749620228116) (lf 15839494352) (lf 15839494352)) (lf 66528305946681) (lf 7084333429808762830864)) (node (node (lf 12953329809) (lf 122610042732600) (lf 12953329809) (lf 12953329809)) (node (lf 120960776315090) (lf 972875381952888880) (lf 120960776315090) (lf 120960776315090)) (lf 909407) (lf 12214255640)) (node (node (lf 64325524332597) (lf 118753161691144) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 972888576092618808) (lf 778331) (lf 778331)) (lf 3162411) (lf 1080963973643681836)) (node (node (lf 138551150198940) (lf 134148203380748) (lf 138551150198940) (lf 138551150198940)) (lf 16175194319) (lf 3514795) (lf 8855301946572114755638))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 516143) (lf 891806189405683724) (lf 516143) (lf 516143)) (lf 16040911023) (lf 3260781)) (node (node (lf 84628054144109948558278664) (lf 14965735436) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 131405666967755) (lf 103358120001556) (lf 131405666967755) (lf 131405666967755)) (lf 13872528070710259286072) (lf 819734300642934800)) (node (node (lf 10847144907794593103878) (lf 909830485197799484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 65426781003799) (lf 108856349229104) (lf 65426781003799) (lf 65426781003799)) (lf 2105567) (lf 954868679756480536)) (node (node (lf 11363716799950966136852) (lf 93463052107784) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1827023) (lf 990910671452045368) (lf 1827023) (lf 1827023)) (lf 3359023) (lf 12885426220))) (node (node (node (lf 3154255887) (lf 131954281152576) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 4563861516) (lf 565315) (lf 565315)) (lf 1153054011731837136) (lf 3506553)) (node (node (lf 51131384569877) (lf 103360468844564) (lf 51131384569877) (lf 51131384569877)) (node (lf 16174948559) (lf 108856349327380) (lf 16174948559) (lf 16174948559)) (lf 16846315739) (lf 116557896908816)) (node (node (lf 59926403964941) (lf 1098987168514957382) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106603545) (lf 118753161936944) (lf 48934106603545) (lf 48934106603545)) (lf 17249050873) (lf 85765396987932)) (node (node (lf 66524279119897) (lf 1062947375842476040) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023655) (lf 1062958370958917700) (lf 2023655) (lf 2023655)) (lf 3391803) (lf 954858784151732270))) (node (node (node (lf 82209907429028706310520840) (lf 119861129461846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 5973352519) (lf 972886377069330444) (lf 5973352519) (lf 5973352519)) (lf 68727597867061) (lf 79168327057424)) (node (node (lf 188431) (lf 93464864096298) (lf 188431) (lf 188431)) (node (lf 133055269994707) (lf 1098997064119549972) (lf 133055269994707) (lf 133055269994707)) (lf 139105067180253) (lf 1116978477548142616)) (node (node (lf 62125695688749) (lf 990910671653404760) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733439179) (lf 1098997064119550000) (lf 121510733439179) (lf 121510733439179)) (lf 3375377) (lf 9298023790048298139676)) (node (node (lf 1548349) (lf 972880879511109640) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 3342661) (lf 117659421818926))) (node (node (node (lf 10182836931263069331474) (lf 14965735432) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15772377291) (lf 972870983906312212) (lf 15772377291) (lf 15772377291)) (lf 7986667575) (lf 79168327221264)) (node (node (lf 1826959) (lf 134148203995184) (lf 1826959) (lf 1826959)) (node (lf 64327403610181) (lf 1098971775351849002) (lf 64327403610181) (lf 64327403610181)) (lf 9445872513899808129212) (lf 1080959575597105176)) (node (node (lf 12483739827) (lf 103358119706632) (lf 12483739827) (lf 12483739827)) (node (lf 139103053766869) (lf 114354578554936) (lf 139103053766869) (lf 139103053766869)) (lf 3375389) (lf 100059182432300)) (node (node (lf 68723570810925) (lf 990910671452045320) (lf 68723570810925) (lf 68723570810925)) (lf 139104396091627) (lf 3539287) (lf 13825065012)))) (node (node (node (node (lf 1188963496839159814) (lf 9298023806540972556346) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1564847) (lf 97859890708492) (lf 1564847) (lf 1564847)) (lf 62129722499121) (lf 3375473)) (node (node (lf 3959660571) (lf 111057050353676) (lf 3959660571) (lf 3959660571)) (node (lf 113813078204559) (lf 114354578456596) (lf 113813078204559) (lf 113813078204559)) (lf 16712130777) (lf 1080943082922737680)) (node (node (lf 90068884478223274941366282) (lf 111057050353732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748167) (lf 118753161838640) (lf 119311441748167) (lf 119311441748167)) (lf 2023663) (lf 13825064984)) (node (node (lf 104465887019158) (lf 3758489608) (lf 104465887019158) (lf 104465887019158)) (node (lf 942187) (lf 891816085010546748) (lf 942187) (lf 942187)) (lf 3244337) (lf 14227767340))) (node (node (node (lf 5301985295) (lf 116562057658446) (lf 5301985295) (lf 5301985295)) (node (lf 1459221260487139394) (lf 129749620293644) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16577896691) (lf 3375485)) (node (node (lf 85837127663781805736280076) (lf 115455096930324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033618231379) (lf 129749620391956) (lf 50033618231379) (lf 50033618231379)) (lf 16846119099) (lf 119856431841296)) (node (node (lf 59927477723149) (lf 990902975072010314) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120901717) (lf 936857579513495600) (lf 8120901717) (lf 8120901717)) (lf 17249018049) (lf 95667980976156)) (node (node (lf 33539064487979) (lf 108856349229064) (lf 33539064487979) (lf 33539064487979)) (node (lf 16712081639) (lf 1098993765584617540) (lf 16712081639) (lf 16712081639)) (lf 3350935) (lf 7084369475098456277038))) (node (node (node (lf 10738606222) (lf 131956025983066) (lf 10738606222) (lf 10738606222)) (node (lf 5436383241) (lf 1062963868517138444) (lf 5436383241) (lf 5436383241)) (lf 112434676543674628493180980) (lf 9663873040)) (node (node (lf 1319063) (lf 93464864260138) (lf 1319063) (lf 1319063)) (node (lf 51133264076883) (lf 1098976173398310950) (lf 51133264076883) (lf 51133264076883)) (lf 141304224719069) (lf 100059182366744)) (node (node (lf 35737416605713) (lf 1099008059235991647) (lf 35737416605713) (lf 35737416605713)) (node (lf 8191345281055680184474) (lf 1098976173398360114) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490065) (lf 9298113862040845713436)) (node (node (lf 33539064504349) (lf 108856349327368) (lf 33539064504349) (lf 33539064504349)) (lf 16040943787) (lf 3162443) (lf 138550143057966))) (node (node (node (lf 10182981059645553180693) (lf 111057050353672) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 15906513099) (lf 103358119936020) (lf 15906513099) (lf 15906513099)) (lf 16712130743) (lf 954842291477250064)) (node (node (lf 2214830097) (lf 122608163455032) (lf 2214830097) (lf 2214830097)) (node (lf 51132995510293) (lf 7969840210036866383914) (lf 51132995510293) (lf 51132995510293)) (lf 1056879) (lf 102258474123288)) (node (node (lf 133053390700723) (lf 118753161543688) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103053766813) (lf 129749620391992) (lf 139103053766813) (lf 139103053766813)) (lf 3522845) (lf 426028)) (node (node (lf 139101174472891) (lf 3758260236) (lf 139101174472891) (lf 139101174472891)) (lf 138554573168874) (lf 3391835) (lf 14630469684)))) (node (node (node (node (lf 5033271307) (lf 131953878499386) (lf 5033271307) (lf 5033271307)) (node (lf 96718788228421268288241712) (lf 108856349163532) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 111225898279995991998988336) (lf 3539313)) (node (node (lf 14698127515) (lf 120952655151116) (lf 14698127515) (lf 14698127515)) (node (lf 8781650092566125297806) (lf 129749620293652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17249018073) (lf 9150404794865009737744)) (node (node (lf 128655344124075) (lf 120952655151172) (lf 128655344124075) (lf 128655344124075)) (node (lf 135804116164807) (lf 936852081955274800) (lf 135804116164807) (lf 135804116164807)) (lf 1958079) (lf 1135023662652096536)) (node (node (lf 35737953558581) (lf 114354578391048) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 7674737350748855124028) (lf 1990891) (lf 1990891)) (lf 3391797) (lf 14362001452))) (node (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (node (lf 127008023109831) (lf 972880879511109644) (lf 127008023109831) (lf 127008023109831)) (lf 16577880275) (lf 3359103)) (node (node (lf 120958896808090) (lf 134153237331988) (lf 120958896808090) (lf 120958896808090)) (node (lf 102158438020455122562727954) (lf 1062958370958917652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329366109) (lf 9150666003643397701648)) (node (node (lf 91277957943850287122169870) (lf 972891875097378896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762043093) (lf 945870276460675120) (lf 136903762043093) (lf 136903762043093)) (lf 3285391) (lf 1080949679992504348)) (node (node (lf 138001394393267) (lf 120952453529608) (lf 138001394393267) (lf 138001394393267)) (node (lf 16644964582) (lf 1098999263142838340) (lf 16644964582) (lf 16644964582)) (lf 3473729) (lf 102266258800686))) (node (node (node (lf 13959954577) (lf 138554572243056) (lf 13959954577) (lf 13959954577)) (node (lf 1663051) (lf 990910671452045324) (lf 1663051) (lf 1663051)) (lf 139104933028053) (lf 6420169578360718196752)) (node (node (lf 1269911) (lf 14965735472) (lf 1269911) (lf 1269911)) (node (lf 64327672045651) (lf 93462246850602) (lf 64327672045651) (lf 64327672045651)) (lf 141304224522429) (lf 360472)) (node (node (lf 11215908654132681342992) (lf 3758194696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1810525) (lf 9002983983354093436978) (lf 1810525) (lf 1810525)) (lf 3293461) (lf 138548935098396)) (node (node (lf 68723570860061) (lf 129749620391944) (lf 68723570860061) (lf 68723570860061)) (lf 9224444023324234301610) (lf 3359055) (lf 12214255668))) (node (node (node (lf 5838921751) (lf 120952655151112) (lf 5838921751) (lf 5838921751)) (node (lf 14765654218) (lf 115454224236564) (lf 14765654218) (lf 14765654218)) (lf 16577781943) (lf 783705503489703952)) (node (node (lf 4362346513) (lf 114362027737144) (lf 4362346513) (lf 4362346513)) (node (lf 134704738771155) (lf 891810587452260400) (lf 134704738771155) (lf 134704738771155)) (lf 1007711) (lf 136347495333912)) (node (node (lf 64325524299827) (lf 3758407688) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980353181) (lf 990900775847247928) (lf 16980353181) (lf 16980353181)) (lf 3522847) (lf 927841584031383596)) (node (node (lf 138551351550138) (lf 114354578161676) (lf 138551351550138) (lf 138551351550138)) (lf 7449731119) (lf 3244381) (lf 102266795671606)))) (node (node (node (node (lf 1206980094371930122) (lf 9150539929242110165056) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 106115624304800) (lf 134148203610124) (lf 106115624304800) (lf 106115624304800)) (lf 16175194321) (lf 3375481)) (node (node (lf 33537051025421) (lf 12818186260) (lf 33537051025421) (lf 33537051025421)) (node (lf 7583965263) (lf 909830483788398612) (lf 7583965263) (lf 7583965263)) (lf 16980599027) (lf 105562780467216)) (node (node (lf 26941055131661) (lf 936857580520210502) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 1098981670956531760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658067521) (lf 16643981336)) (node (node (lf 66524816023607) (lf 97860293378056) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 8707800054874742849596) (lf 7852564549) (lf 7852564549)) (lf 3424567) (lf 16912449580))) (node (node (node (lf 44531361882121) (lf 119860995244116) (lf 44531361882121) (lf 44531361882121)) (node (lf 15436792007) (lf 118753161936908) (lf 15436792007) (lf 15436792007)) (lf 16309182643) (lf 548908)) (node (node (lf 778273) (lf 14965735462) (lf 778273) (lf 778273)) (node (lf 133605361361107) (lf 990907372917112852) (lf 133605361361107) (lf 133605361361107)) (lf 114852675792889672658288700) (lf 819740897712504856)) (node (node (lf 1071961176664260750) (lf 1098992666073096272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644776148) (lf 1062964968028782640) (lf 16644776148) (lf 16644776148)) (lf 3195149) (lf 9297996768450533867548)) (node (node (lf 9224227824150620029098) (lf 891816085010481160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742795) (lf 9002984000946279481426) (lf 7315742795) (lf 7315742795)) (lf 3178821) (lf 9150449847353957941294))) (node (node (node (lf 29139004497941) (lf 12818104328) (lf 29139004497941) (lf 29139004497941)) (node (lf 12175328519691862294538) (lf 134148203528212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 138554908754132) (lf 7822122127965194256400)) (node (node (lf 1237135) (lf 122609505796144) (lf 1237135) (lf 1237135)) (node (lf 64327135158293) (lf 9002812842170206535722) (lf 64327135158293) (lf 64327135158293)) (lf 139104127525053) (lf 819750793317302296)) (node (node (lf 30240126951443) (lf 120952453169160) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725718556701) (lf 1062952873400696888) (lf 68725718556701) (lf 68725718556701)) (lf 3424537) (lf 864786790262095916)) (node (node (lf 35738221912093) (lf 1062958370958917640) (lf 35738221912093) (lf 35738221912093)) (lf 13429734148749317144620) (lf 3227987) (lf 954868679756480564))) (node (node (node (lf 48929945329673) (lf 12818104332) (lf 48929945329673) (lf 48929945329673)) (node (lf 1695823) (lf 134148203610132) (lf 1695823) (lf 1695823)) (lf 13872528070710259515480) (lf 95667175669776)) (node (node (lf 319523) (lf 120952655151160) (lf 319523) (lf 319523)) (node (lf 134154915848402) (lf 1062947375842476080) (lf 134154915848402) (lf 134154915848402)) (lf 115457138689183988937637950) (lf 1080963973643681816)) (node (node (lf 64325255864341) (lf 129749620146184) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 945870276460675128) (lf 778327) (lf 778327)) (lf 3195179) (lf 1116992771199516716)) (node (node (lf 138551351550108) (lf 93461709930508) (lf 138551351550108) (lf 138551351550108)) (lf 16175194287) (lf 3162467) (lf 9150449851752004452406))))))
set_option maxRecDepth 524288 in
private def p17564 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12231acc0f0c2e105a2b7c56f0c6930f6049849d036515762ae80869877025c1a9405181b201425d7c26306a5184624d861107ea043430785870b4a2ebc09b4c2b84c602642578352883701840564415883613bc20a4c0f81e23036292821a9807153c2dc4bfd806204fa5f8c3ed17ad2f4e30084188c2f16ec30b455d8ad215725e7c5630b712ebe06181b286870abc1a149ff87fe04fa31dc409027d18e629b85c28c6f03ec11245518aa2185a318c2db14e118b64aa899b024e2602315c3ff0279188e21f816c8c3b083c615461985a62eba309c12913fd184628e8c0e8c1b06845e745fd87362fc22fdc4a117f908061008c0c8bb7089c60e4591878616422dec37d18050ad60698bd2843b080410e4137840e04da087c101021d09861158260831b08140c6410981fe0422083c0ff020d0976115825c82c7040c0b142198402086210bc201042d08561008214845f089c1174235845a0ad2114c22904690ac611682b0857308b415c42b3845a0aca1a2c37d06890a061c082808ae716f42b945bb8b7a16ea2d0c5bd0b4115962de85648aa316f42a840cb8bfa032a2b6c5fd0ad916be2fe85da8a9f17f42a745638bfa158a2a2c5af0a8914ee2d7853a8b2716bc2c945438bf6150a300c6130c21161630985848b33188c2cc45e58c4617922e6c6230b9917be31885ee8b4f18c42d345978c62165a2bbc6390aed14ce31c85328bdb18e42f645e38c72178a2ebc6390bad169631c85a48b3718e42cd45ff8c1a18622fcc60d0bf117ae30685ea8bef18742fb45d18c3a17422c7c61d0b1d150630e85408bd318b42f4458d8c5a16321c8c62b0721001e31580068bbb18ac2ee44ff8c7613fa2bbc63709fd0e462ff83908aeb18041c840cb8aea032a2b9c577019515c62b980ca8a6715c406540078a66001a61cc26b050a09f20d8c203036106ce10181b286870df41a1430b86fe0c2a184c37f06110c361bf830c85070e04141425b8456096a12fc22b04bd09661158258856f08b415b4abf85d22afa61bc20b186d2f361c18bcc985f082c6174be5844e2f92600c20318012f461078bd0827b083c09e429b870e0a6a1a6c38306990a561c3829485270e1c1494299870e0a620c8c20d032106561068194838b082c0e241bf841606fa0dec20b03790c861c28320863f0e1418f431d870a0c720c7c20d031d064e10681928e03082c3804319870a0c6218dc385063508861048220843f082410f435587060d521a8c38306a10d3e1c1834e86a70e0c1a941f381f607ca5f1c38517c52fa61068be88abf188c2af4bab872a116a2cfc6230b3d186e2e2861a963703ec11145578aae186a55ec3e70731286e53d8b1b0146286a169cabd05a60bac1738aa8957b2af416f82db15552af655e82f3175515be2de856e986f12940df49c987f60fe41cc46218c4618824afc9c912be029c054895092bf25c4051895e9393259c4ac80a513912ebe5588bb505aa2eba61ac5030a161382619c43f058d2d065968a7f05ba2d02618c3d50731070610581c082c3040c0b04c2f894a07025fec52917f930b61d4823c943b03e40f883771439070e10581c29473082c25281c2943b025405a4a0d87aa046a0a0c20f0281280e10480fb043d049609289ff1406048451c49ff97860474506412593fe284c0928a1c95e304a45784c2b827a30a620384030731044608080150221309e363865300361b6a612cc25010601fc4f74c25945a01f44fd4c2384d60a1c13e4c218afa14f260fcc1f131e00fc5084c1f808201144ab47e594da263c03f8b0e8fb7260c531807f15c51bde37d86f70fca1f540d487da8fcb06740d087e48def1bec37b86ed033e1bc260ec39d045d17162fd85c48aaf17ec2ab4c1b844e02945f28bf71833171c2acc5af0ab1305e03280ac982b14ac2734c1387ea081c0a68027026d07ce0f98c118a56088a607c3f507b6105a606c51f043117861cd85e08aa7015c2a94c0b980e149c28c45918032043a02bc62b0b21014e02b80d100a530260198050831708140c545878c72161a2b4c6310ad12f165e285d6980f128424f8398980b0f34205422584120892601c0910689300624e809303612ffe10584ad17fb0fe428c4bfb887e05aa5fcc03101fa013a05cc42f073211ac22e40b7816e033405c4bf782f20bcc02c806c97eb0efc5be4bf38a5213825f8c4b707c52fbe1c886030c5617fa5f6c3bf07bd2fae2e086058c3a18125f4c47900f2064a2e7c5cf0c5616fa5f3c9b5007a2c3a5f2c39f05e608ba5f1c47900f20c722aac60d0aa92f862e7862b0a792f7e24584910a312f760458bdb890e2f662b185fd0c4d2f5e1538bd587fa109a5e9c0d1019e0504287819497a30ffc0a04bcf840a01cc232818d090e166c31c861e979b128c1a84bcb876e0f9624784970a310f861f2838907c12f261df83e2978f0e6420584310a3104fe107813e89d70e1c204829a89d313a428084ea852f0e1c14b4bc58c72183a2e4c62b0b9d14d629a85c88afb18ac2be45e189720f8a29bc5370bc11ffe1f185cf0c56180a386c51d083104ee107813a8af318ac2bc454d8c261532111c20904451c060f680fb0445086e100821a8df71c0438681a703361bea386c7010ffe06643864701834a065c0d1870095e304b408f8af0957f0b441708abe978704bc095812513fd) (ReplayFast.packedGroup 6 0x19263e98d390c8e066c3244d398342069c34347d38d2e1fcc0cc86528caf195c322805f0ced1a0634087f30fb2068437a46818d02069c0cd86fe8d03202c0cc87228cfb1a040a88153028e19f235cc7d3028a1ae25edc46517b630f22bac2190aea121a69bc651028a1b9a3d5c68f028a1eaa18ac315047d34d641381430f951ef63f181430f551a8635881450f951a063de86a102861a02699c6b1029e209a0c3c0630892061a196c32d0f2d06e60dc811a9a630dcc181430d84660c32697c6d102aa190a696c1ef02d934ae33381550ed534a606f804e9a4f03f41124d25937200f45174d2382aa19d2690c37109c1347e68f814d029619b268fc75f02aa199268ec0630e55346e23284869a3300c409d4d178ce61d8e0a487629a2b033406c804e9a27283413c4163885a01640b14d11851233f2687c0f9009d343602c8160973f28d40968b9e88c70cb423144ef828613ba607c0f7181d308e1e68c22987b03cc61e461183aa184267fc3a519fd2f261ce8bc8811b05540464c5381ee314a685c1271a1533ce2988224991b11e46464c9b855233ca623c1d719352ebe1b58bae8b230db4623410182021642685c0150782043a684cc450229321e23c8c869a0f0e941d38518831711940c54ba5812e0d424eec9dd049e09245d249dd93ba09044ea4d0581ae033c0584d039a060a8415288349a071a9414f86b09a030f341354cff878a0e6267ec3ab047933ee07a8088991b323403c82f7063d212e2fb85de8e0f0dfc42546f199f61bc43ef805f0e0d1bc603280610de133ee360873300c61d0267cc401073133de286829687e70f6c28e8416854700a415183f3050533d6282850d09c133ce07c8c0899e30aac2134cef82a205543384161885a0582676c433059533ae22b81fe99d305ac0e24ce783462f3e0448bcf0431319e1178c67004533961e5811a99c731cc0434ce1870a0cf266fc3cb07dd333e0938ca918ce176a64bc5cf0bb50d060938340983b333c2e3406987aa09aa016c05b045a0b740348c1c805700ac0168006983306d40fa45578aae113a034cc1900d12f4e5e9821c9803127464b8c00842f149410b4bd397a616da66ec135020d12be25780990385331e1df8553873a331a035c059085a05e4035855302c50146066805099b7002c0834cd989460d3266bc0170041335604b835499a70cfc236833a84bb005c1df825c82230f04093811099a312942714ccf8ab201aa3ffc4791919163e00b83bf0ffe09722bdc10702b2163c2bd4ccd8a460864665c57509053326219849508b902be07880ae8b270f041f145758b7618a22aac1630b2615d2036c06d0aaa170c1174cc5872e11621c6c38d02c11826662860907c5331e1178beb07bd33162e28be49957082c1068caa8bfb002403e800e86830f042fe425f802e0f0c1a0825e8f7b05140a787bc998716042a18ca8998305340aa86e2997f083410786cb197b06743ad4cbb892a0eda65cc2fb067d118e03a8463196f2f640444cb589b21162226c5ff089932ce1cb845a996300540104caf8c92067c32548c3802e008a45ec30f067522ee219845882df082c106843f02dd22e641681a10ff92276105820f189d21fe03585570899217e44e885f117622f242fc87f1172230c01e885e995b1f8c0a487aa918722f444e80e501a6217c027807d0c8d22ee105820d02e205fc46188bb195710d40b44ca789be329a654c0150045329e05881f4994b0c3c651c3a9047d07e6258809b03f115de216844c8403077410042038406126c2bb4c59887a3162140c3f5054a053420c402f805e0a0205ac0f90169328604c84af06a1327e293845709313276601821c9937023c24d81b0993303f464a4c978b4e13fa64ac52f0449324e17b832086bb0d741ad88448653324c38f83290e31324e1958333109532463ce83330dad323e05380a913f5323603c832088c7118c2414c8181ea077428f81a3043131862988bd6987b003463045b386e602c22c1c077190115c60868c3c8acf06cc10d85a70b65152e1e5811889df04340e581310b0616142c385b7026e13bc10d408d81ee304c29285870b620872042c09106b6305a01dc0ef00be00342a5808c8073023c10180ef007602ac01c803d0ae2157c042403b8ad6159c2af853300760212084c009021132162048c84991700340454c8987a6046a63bcc77015930060ae8c00990f01e418f4b33933609145994c85806a050263ac10d182631d40d94c83821a304a640c467031531fe1318c7e9897312c2ec4c7f8a02141463ec35318f7036414b4c79844a140c2828c6c98ef15b42d64c758b4e1622639c55f0ae131c60a687648adf15bc25f4c6f81b20d4a635c13d0276143c6354c6d828231ae06f81948c7700d431d4c698042319e2a285c698b7082c62d4c658abe16d410e4baf89462eba631c39708b902be10d80af0ada16e2628c08f03ae3142630c0730115317e07e8c108a97152c025460b8a8a182a62ec4710a310a061fb828098b712a40e08c598872146262bc5050281315625681c298a7009c0a4804898a3126c0d94c4f8796045a626c52917e1312e2f2830c989300340254c47812e2eba621c01b188518d62928634988b04ec0a084030235152e2af854a9887054c013810d0092304c2c38546988300bc1414c3f895e0d52607c21b1806)) (q (ReplayFast.packedGroup 6 0x69c0f3844700f21a4c23282050e021a640ae8203030b16540c242058d1a111c0d3851b0cc203b410240798a0a01e46a04223861a0c242828d270d41060e1b28ca080f314142878165044a033c0c9403980f207cc186830900561f2c39787a907f20ff40d381e500be1f041c080390f6201cc111867f18be07bc3a6818b03061672111c1f30e5e1ea402f850d0a0a1aec3db81ef0446033408c81c280730c2418687cb07fa01e43d4802b07f60fe4282850f0072349c33f40398f820e040f9872f00be07940d382250442033c0f781930f6e01dc01c80750c7a1f1a0c3c1a10f4501e62828d27061a0c2403c81a703421414110822501f6033c01587ab0f46143c0c98bcf03f901e618683090a1a14141f8836900f211143e583fd0f9e1cbc3e087b11392146c3808b1b070211940c387b70f52071c60087c8888b01e407687cf0f621ea428d8447040b1194039805f0666120a03cc50500f2111431b85050a1e27241128221019e08140fe407981da1f2c1fc83fd07f61f3c3d4851b088e017c23180790f8d0da6184850506d2089407d872e888b18dc398436986121f0c030830908c22a6422284490f590cb61e78116861b0c240158d3d0a0a349c625430987fe160a155c0311a1d060e2cb818285072bc4092418786d20c32015c02b076a061a10cc2a101e6003410c40798a1e2fa403c8cfd00ee0c8212ac1990ee908661198075066231042ec855f0b9a1794043825505ba0c220c3c5630f35057e3ad81490cd102161ca8397081500ae36b879d156600ac2b181870f361e1c04282ab0e5902164e481a90a461dbc5d280f503b608642dc856d05061e3c0af8085018201d43cc8c170f2e0b041ab8d1517990aae155837707da09f20c3cab30ac61e6c3c385230f3e1dbc0c3877b08ca324436a41878f3e1e1c3b78c810b6a18846ad89c90352061c1968484830f1e7c3c3876f190216d42cc81dd0352061c3c74bcf82ca27225d2c4550fd7143428287ea865b0c8c5f1832c95671414693802a8fd70fb4690463f8556014a015c02b0c7e1faa36ac1a91902111c665463f8c7e1e7235dc1cf007118fe31f86710dae1dbc282822501f61cb411081c7019e158c3cd83fd0f1a0e044e480f30a1e069c02f86bb0ef601cc23280390f0607bc3cf8d5b0a36118c241879706460af235dc5630f360ff43c6838113920fec1fc850f032601dc0b28783007201d431e8796857b0af418e463f8a0a18dc3ce82830dae1e3c39680610ede069c19f8a928c7b08f43ff4627857e098c1a6460d878a0fba2b1c02b0ac635222f3c373016d158e2b185a18a0a349a2c5cc4703ae023c63b4583874a0eda2b2c40519f1158e625802b80560ffc3cd446795562acc122896e861b0afc5d2428385061b6c198879285070ccc19786d482bf03d42c5402b8806101c204850f00561e1c1cc8cef05061b5c186832b06621e5c0af878e861b0a0c292840708060e642b1879700ea03d4204878d0c1a1dec0ce8467061a179c2d085bb0aca160c10c863d19f5158e29284070812143c6a2815f0ef601cc0ce878f01ea00c4687872d00c202242af85b50432076c3b7428399221b5c3ce840708060e642878283035203d4292877b00e61aec313861f0c52158c2cd85bb19f6062c10c863d82ea1dba306c031056a013a0afc33702bd162e02f81db179d0a0e018804f019e3114102c1650325057e15e80eb847a0c6203bc43f073100ae201840708120fc42878c790dae1e343bd839907020a7c10280730056326464a867101d6033c07d800d005208f4396815f0f2e0cac03b415f86420c7c15e82c106461e3c3cc80610122338a015c6d70ef601cc14f863d0c7e08440998c910f3a3584290860d1a36189c30f85630b5e166c61e818b02ae162c2bc876f19b6057c015828298f30ad463c46bb833e346a276c43f05fd122668e86cd0daa019435d4485891213b42424be3857a2f8a3b2c67502921d923f5c7eb0ce132de65b8d6490170dac1a947c585920c623d3c35501ae0c8203bc0771015111622287c508961fca222c447088a1e9a405c23308ce202a6b2c69f1ac7050c33f4c3b8c8a050c325436f86de30ea65bc1450f751fae3c381490ec1120e65b84828e9b1ec40ae87b68e6f1fac3a687368fd7017c03087ea8e9b018c3a64d1d9ac634743934d6380be01843b64d618f3a06843bd4c01840a3002350c6a10f35357e0a381530ced357633181450e61356e3b784470f3d35660a381530d05355e0a381530cf1312e6258153029a1d82625c67f028e19c2185c30b0e15202e62582828617053c32842af855e0c2a3b1c1a9033a202a163c2c7069919f603980888c1b0ccc30646738cfa347c33987630f11355636886cb02961b626a9cd53028e05443714d538e16050c3734d51853e20626a7c29f0f1935360d1819d0ecd352e19f82bb067935263c38d4782961d82114c3a304512f6604c82c88117022c5ec8482871700541c5810e9a8b01e40ca4d43848a2922306c5210c193506110822501f607f266dc3a319b534fe5b389b3048a2dca5dec3330c190cb6196879c93bf2e9c4f489df0486275a5d3cbbd174e092c5d94bbd848a09445de4d019a0209ea340c64902a61a0269acd351a7b05440a387ba9a770cfc19e82f5064134e60a881530d391f4e0a881530d451f463e881450d6d) (ReplayFast.packedGroup 6 0x338e4278583076e0a941d486af00660a6247fc37d11fe20941da837d109e0a9464c86ae91ff21b4665833706fa20fc38d8ce311fe068c3f74ce3988e336e17682f11151332e1be837f108d21b61be837f10da211c657c38106fe098c418486d90da32bc1be888d053a237402080530d5d21b66578c4706fa21b4665883f05e60b6c4574ccb995e0df41278323066e1c6c4288bdd198b069c3f74bdd89f602fc06484f117b921b61878241049e21b2660c3fd0b0532be623838106d6098c1b2882f195b20e422587e6993b341c1cc4c8b874e11c41cc43c3814a174c130c5f906c500661c0837d00320f0c1304c8986fe204c3cb81d51099096e1c0837d04b532061be8c8085630df41bf842b0561212e1be837f08560b5c644884b056132261be84b705ae0d8263bc37d06fe0b6c2158c770bb5320625b836098ef18e41584c6587020df41df825884b7005c12d4c47923a093c43d4c41814a0d8a159c37d06fe016c1594c3d84b617242f94c3b8a56088260bc4510ac93036106846f0a312f6e1998bda88d3053c2344c0588ea0c7a600c1bb19112eee62c8168932b090c4ca4437887610dc28c48fd88e2146421d832091f710c421785188c4f129c313446981ee078410d40e991fa23ec074421d88d611a41cc40c7843a031c2da855f17752fde07b819d18ca30f2025c0f700952f8e06f8298979f335c5f0825c809732740254bc382aa1d8a5ddc0f319152ee629384e089f313e420c4ba987c2182c0124ba788da0c7a2abc39f17ee10b42ab4b49968e2d241708b2c875b0eb428c4b7b9a0e0eda347c68f16f51b8e1228b2c8cef1b8c33b4ba5828210242b1472981ee1ca25c2c30319da0bf25b0c52108312d3664e80488ee334ac3b84b1d876e0e5422e4aed998a0fba515c395076d20763e7879187520eda354c6a9103a05540a787908d531aa434e46b78d6e053c3d046a98d520544337481d8f0a34e440e49e78f161f4c41645b1963a28ac4f34589872a08f22b3caed16522d241798a7a8177126c05d43af87260fba0a1c3af180d02ee0a181cb021a14941fa80bb026e02f40618566817716242c385a70b6206cc05d8c0c96830ec46034b3999e603445e84b33874a32ea598c0a5015229ba308c1470c2115d60798574857b11c415e45e58a421792597c3f718810dbe251836e8aab11e46a2410382061552592c3ab07312c764f382e705d229fa560c61905a60ba41688ac0963708bc578c361147b17dc2e049e185be28f2318c9e10c622d02576caed14fe0bb45384aed85e20bbc5964add890a065256cc031009d105e20b8762956725541288a148f5b07343d64a9184e61392394cc0d082f185c20b41af835e1ca253bca8915320b6c54849e593ca0bcc16e8b8493cb2dc416f8b6892db27944b4896d05b625d24f2ca7705e60b744f24a7793b20b7c4e94a2b968e0bcc53c49e7965a2c9c1758a7093c32d0416f82f316492776215844e8f9f1f3c59189dd13251f3e3e789dd048226523e7c7cf132d2776124824f164126ce5988b27048a266245cc8b904a609344c948b9932e09445914855967226641278b2690870a3460247fd887e0b223d6c7ad0e851f3e1228b2e8f9b2c145838245131d1f265998b2a8f832b640938b1c8af7048c5e18adc87f715ec1fd47ad901a074c3c347a78a1e0eac0758562865f3544413432d865a1c4c197871e8ec7149410e44178a4a105a318c63114ed1d36404819d0e391cf65748985049e2bb20e6c1cd0e7a072c39644138a4a104a398c07f150d1c0629284130dcf185c60641cd83be07343c1457b81ea03c436141b1874615ea0c5c245147d03060c580c103611a8e1998c3c8cf328ac01e89b288370d7c20d4149829219e232ec029004e1f022bac0f501da19720a4c57502aa0522347c9bb048a2dc2329c68f0ca61a8c0d3864a8ca7068c0d286528d1f1fcc34481a90c8d15d634787fc845311940cf85748017002c11446798d2219e434a46978d2e32bc0d481a10d211a5e3518653033a1a5a347c14d0f5d05260a487b28cf3052c33c46778d1e19da371ccad02aa05343d2468f8d1e052c34446bb883a160a359c6b31982192c0a586448d671c2c32881490dcd0bfe1b282cb05fd0cb6199832c8d43188c17e4693844a033c0ca46838866116a31ec50d0a1e1e9a2bdc00b0af518de01982948bcb148c41345758a4615d22ecc6ff033e1c2a2e6c763117116865d889e7048a2eea2cecba713d116664ee89e1175209145dc43f987f21d0a2cbc35b1049165664383288ac70eac11c4485819e34a2231c175169d11165b08a8702f22d321fdc70901da1d0a1b4c43506d10fe63aa814b0e5d0c2621a845a80f30f3c08c403980f200ac01c83090dca051c38e430d8d86081603286f2807301e4015820502860c344138079061a00e442a436980ee0bfa196c3311085088e1b2834c840b0c3418487cb00f318fc1028079005605143274205861201e43724203987605140a786e280f30c2401580790406053c65b420380560c2403c8d6483cf079c341814f0f7d079e0a281430d4501e618480390f9a00e401581450d6500e62828d2700f200ac01c814506121a340f9802b028a19840d3805f03ce07bc1968699021a298a0f3c505044101e611180390b4200ac0a283fd0d4a0e044e486b50a3600ac28283f10d1a))) (q (q (ReplayFast.packedGroup 6 0xd54147831d052e0ff4599423782b613ec1be837b09e220fc22984a70905022e0ad80e10866022c148805d09f60df41bd84f1053a098c41f82fb09060a3418d40e185220a7407082370aca098c3f54237853a0a44070837b0aca0b0442d8449073209a414b80e5063e1462070c08b052201740ad837d06f60a7441f82f905f60c6c11b856507320384285851308da2dec1f48bd481c30c7406f80e1052e0f4428c408b82b60a44045823708c20df416384f106f613ec02e883f051a088c241c45508a623ec47f87ef10a6214438d820906461b54412408b86fa0174163883f0522056c22184fb017e0324278829d191a201c241845308661fbc428831b0e36066c19183490115120e14882c706fa017441f846102b60a742b2829901be09941cc847519263012230c29102b60a74230836710ea0a4a230c2c706fa017441f815b088613ec05f80c909e2118422987ef10a21c6c19981a70906022c02f800d0ea6326c35744618aca0b1c1be8291046e0a7414b80330d5e0a94427839907d22f5a163c29102b60a74131858b10b210cc11b8637089231f2148c29100ba0dfc41e837d108e0a74230862704c6159463d82c688c30df41bf884704c60df41bf8847053a0ea442c42c788920e64134835285230dfc02e883d06fa0d94423405d852211ec166815b08c20df41bf805d108e056c14e836b06fa0dfc42384a3059a098c16384330b150a4602e837f0e320174383837f02b61fb40318591052221322c8c4b106fe01740ad8707100a1d441be8847059a117c2188590900b0dfc3f6837f00c2110c27b80c5017e13c4148884d03d215ba148c37f06fa211c1bd84a3182e3034402819911450176166805d01be0394019829111da056c1be837b0d5e2144152884f07fa23ec24a846d05920c72476c29100ba0b34072837b02b60df401986af054a213c1fe88fb08f62fc422c4349849e0924486431f8a160c5c14742918522017406c8baf01ca0dec0ad88fb059a1164148829d04c60174072837b02b6037c2368519092a0c741a482768523017406f815b0a1e0a4418f84950a1e017406f82910642352c18f474d8e9a209a436c1a1011515be1af856f083518de2008b248853101411b8298857312540ad405d80ba056c24a82cd067d01760ad837d06fe0a7431b886d0aca10a421a843306360a3438d8331125a2504476805d0572177c2e8825b112921b60ad837b053a0a5c14c88ff046e088a31bc29d10da18da47fc8fb086610bc070831c90db056c14e886d10eb10cc2b2486d8a1e0c6c18e828d06a90b061ca823710b503ae160847101d5216e2b28293053209a406f8c050731056e0ad86b58d6a245412788748d6b094c126886a86ab035c06f8cf706a918de1318296851f0364147835486370c6c18c80df0a1e0a62253c37d0702330441942d783422f6a111c2650731056e1c0837d06fe0a7416b815b108e20cc111830f052618dc1fe86af054a213a111c223188e129c48982f3115d129e16d88fe86cf0a4c14a850f01be0c820adc36705ae0dfc0ad84a70d6a21b442d884c90db0d9c16b829d10da0dac42c486d894e088c16688bc8d6b0dfc14e8297052603641878baf1099129e0ad836705ae0a7425387eb05ae14341aa829d06ce056c2c58c09054a0dac43686b498130b5c1b383fd02b60a742c5836b10ad23fe16f88a8894f0a742c5837f06d621320adc223188e0dfc22587ed05ae0a741b387eb04460d9c623829d05ae23fc1ab8c090132129c189850d19aa056c1aa82a510da30fa0adc3fd0a1a02fc40b87550aca056c38e4c3f8a1a02fc33086990aca193c0adc44100c2056a604c29d188e0b5c111836708962f7418782c10aca0a4a5eec37f0fd923fe225837f0b16216418787ec90b30a4c14a850d18dd162e1a6834f0a1a31ea1b3c381188e088c1b38cac8133026461f436785ae0dac251834d06a6036c1bf838110620b0418884a306f6352c24b84e119fe1462111c2d707020dfc42c88ff044620c4417883905760d9c66c422386fe162c47f885905ae2f7419b822297bb0a7442287eb09461594160836b0699088e14e82d711fe1fac47f8d4b067e0b5c286822291ff0b5c191838106fa0dec1bf829d108e20cc41f83370e3621445ee82970a0a143428b83fd16f52166623837d10b223fc41f833719da21425eec37d070220cc06880330d5e0a94006884f17ba06a4679882491ff2164623838111fe20bc19b8c4d106d23fe14e82d710b21fac16b88590a1a23fc15d822291ff0ff4286829d05ae21644208565054a0b04353835510db0334604485b8582159242cc37f0b1720f41bf829d05ae0e04418858b19460a4a2c5c37f070220c41be88470a1a159415f822282b7056c2c547eb85260a5c187823701b218f62248354894f18f41494449894e12ac1cc42d787020dfc47f82631062112447f826304ce21b4623838106f620dc19b8497105e0b5c42d87eb12860b6c48b42d7870223fc1318449106e0cdc417849704ce311c1bd82ed05ae216448987eb86960b0464e444991fe099c1c08263191611ec4368c4706f6338c41c87eb105e11243f347eb89460aec5e680d701b60c841d483b70fd614a428c4ce384c60e04626c4470fcd23fe1c0837d106623fc623829d19c60df44288c4d10a633b622387ee989b0df41c08c4d1065) (ReplayFast.packedGroup 6 0x154683451180aa3162283c05518b5113602a8c0a84d301545ef40e980aa2ffa073c0551795038e02a8bc681bb015428c40d5843a126202ac05510ce23cc134824511e9015628380d5044a145407380dd076a050402a40dd81c614440ca86f680ab015453b867711bd015622680551202037447781811149037622680e911d2145407380dd036a050408a40dd889a2324226888710ce145407380d5117e050446b804f026a047c01e866480ab113406e80e701c6035402a40e98df605e422680e701c6035406e890100ab0154074844d10ce09a412588f48df72294226c51101c6065428a80e70a0e0354027822502821bec1da867311bd0e1e21a816a870b2f942df805700b210b4686839f17ca279c2e181a10899015624a8ce101c6035402a8507044a14440ca83b507090156134838714ee0ab4681893900aa092c4904a7781ce0354027438581ce038c1c280d501ba0ca437b80e891bf0e1c15688de943706643fd48738796136c1f7455782f2155a02ac0e701aa0e1c02a8d0310e5237e68188de93cf30745f249e58fd2017c3a549db83461b5a4e8c1a30e41266620c812d082125061f48398927f0fac10e493d841214c421b40bd82fe01f405e423580b60b7411a493b88da126249bcac3157e2ab249ac36d012e2462494c01b029e303a48fc3d50231246607c80b087070e0c1b58bdf186a1462238c4dd08662f6461743198632321c238816a82b3047c0ac8d0a8bf70e642fd83b6875b0eac1d647d19ab21f42488c40f198d24265ef83d302b5241625b83e082070164216810290b30fd442c40eb872a03aa405c4a3101504161cf810491f303dc5e148ad80ba22b2475c05d122121c602e887091a3017449d489180ba23aa3dac05d11f11d9602e88d08df30174448461980ba24f230bc05d125116ae02e89348b0b017449f451f80ba247a24ec05d126d0da61ca8368883703b420d43dd873a0f72234c05d1211104e0688224846f147c23442178826185c10b418f8322063c28182368263024c24e81b3026216142d545998dea0f6c37c448d891a124c28c42d385a618643b287b484a716644828253049a090c4ed490584a6273c12389d084a7092c12982511745240e1ad835f10a50a3e1478a1a91ff28d45ce80a5154123c607880ef0d3d23b603e80811331236e2928bd2919b05344c748a785360ab2451c50d09c9222e237819490ff142c27248758a420b5a351c073034231cc351437586ea0c02436c52b1a4d216e6968c1085ab0b545d642cf859e2aa242cc52502961062426c46f093102be0a7801b015d211e2378190900b0e7c1cd8bb28fd714bc11047d38a16140424c47b5958e0b745df47838036114a3b2c3231581035e07d8c948167035c06780b289d700d42754185873e061215bc639056d0d2e1b88300859314641a582c88ebb134c26385188eb30ccc37942c9886e0b223a8c78301821dea383c3c5078e146236ac43308bd1ade39b86c500ca1bd235ac34706f11ace1e283cb17f918de1b58bcc8c5311441cc462783321ed2310c9e70d6e1f4c69146138a5633422ddcab105c62ab22dac119022a0f4c0e0459b98d2176a0a4c1490d6516461b883028b1705045e8860c8aff0104658457b95a604d457142ff85fe0c0a296c0310281145e0e381250c2615ea284c3470ff90446661811089f312b40e2449b85f2126a0acc57f0b1a0562253c2850479126e21983470591121e601804687230e5c22f4161826a342a082c2ed045d001e02b80ff085a01641c88007020a0582241c38518b9120619482bd0659060e15d8182817b10ac02d887e809b17343914047808e02f402644618a4216d42db86210c0213e42434453828a009c024442987da2f521bdc53104410d9e2528c1483a314c469340c183a203021aac0ef18850d264f28a76863f1ff43ff431b87660e62163c393076d0b062378192857300f4010419f8146008a0afc2b91232236c0af812d1115057e46d88f1033e0ae428b850902be0b1c67882c0858f236c4788cbf033d0b0646d88f1033e08340a582918efa067436c415f841e082468f815f076a345a0cfc20b041e08243af81150521057e106820f0eca067c0af42b991b6082c1078209057222744668291023a1d7c3ae81c90eb10ae648182938416034c06d8209194e07da148c85f026a2332147cb3113da029c509414983320522134c385070e03820c2c2db045e186c4ee415d80b60b7c21582b68183066c0ae849b088e06142cd85a5018108de067822482b7114c1cc40e1875208e202ec0e100ba30b2070c6b5064601741c0837f1062056c22184fb017e0324278870f057220dc19f8c8d069221b4400408b9216241417788a680bb0a7402e80e10116056c63f84cf06ca117a100c755054a1982070c37d01c20804662871a844703f410f420181c208dc02e837d017e0804111884e840314a429888530402209211bc15b088613ec2788480840318a42dd82010fdd088e1be837f108e038423d829d081a0a94357803308520eda070c05d1996022c282837d053a2144296884f054a1abc019842904460a5a045c6b501160df402e815b09f613c42498a2b0926214419185290a62214c412871b0daa1fba045c15b086601742828501053a098c149828f052d01760ad829d00ba0a440708431086610bc0458367046e)) (q (ReplayFast.packedGroup 6 0x54438e418b92ba062c523404f876e0ebc26a84c910cd0136026804f00f2014c15484d70062343c2968d190a1e14142868c2903ea06d4145849908820cec15f82f51a01135e31f8d34809b00e4027863f090a0cf419487bd11f614b402644ad8a5a101e28785050931013e256863f01f2013c0188c9b185a15542038724895b01e431f87b30f56034c25681f50a1a125419b846d0aaa135c68c8c29036a110418787250c7e1d340a886f10f7204b45578ab7048a25ca3dcc95113e609144fa44d789ae101c41647b38f56014c24282a9185a2e9a3d5c63f00720edc2aa852d0752013439244ad891e0ecc22683e503f612a625484ad06351cc61d48c0481d3082c06e80e912791bfe28586fe8e4b2504096872396de26e41228b788c732a3c5bf8b8316ce2f9431c8234880f354c39884068e0b1c1c1f746df83361b7a0ddc3d303751bfe1eb84768343080c0d081e68d3732cc1f7467b87d611da0ddc1bb022d039665b814f1ac5034e06980e5009d054e4a981c4828f051c34d81450f71051e0a981470cf51ae60d3882c8d2b355c34a46858d72054c0a386848c8b34dc0a981470c891bd66af87aa8caf195c3d58d3700be357234ac695028a1eca32bc153028e195a375c71d00be1d52370c6e1028e1c9439187050dea030437f46e18dba1ba436f86eb01821b8239bc93900fa04b44f447318e9a06640d1873089af354c37881510e6d132e26584d68f7b28b40968b88880f1ef40a8840692e30f9c29484c912c311dc06e45958646165218ccbfb0631256e3f08a1b0e11254e1e3893d89520e6223ac48308ea0e62090cae702422e32410c82112e602044f44939984a2544040895c8d6f0d1c03441398de2054435b813892130b741798a54920327cc4fe82db13f1135e26b80dc91fb0dc413d4889910204b44844881984a255a416c9ef025a2a5a35ac6b504f11f6e3ed82ef05e22dc23edcb6d05e62e2a3d7c2ed15291e9666f81ef19c91d3e32f86890fb601fc08f89568e7b0bcc1788bb08d53299c08f89fa8d170ba417582e5176d1a26571811f1459197e4f7811f14c519661d6823c8c8f04e440d4621956a2ab4122897088ef11dc239839887a30f4406e428b88a207fa124cd3302a20922141cce5027909260a9869e82730544420412b8e6e1adc38941298992135406e411d8cbe04744df824113790476124824f171d01e609c811d05061a2408c839307a601e44ad8901048a1ebc5148c2d047e0a2c2aa8621019a345410f874e80f304e408e8283022a082c08c83d3072601e40958129148225841278251048a293c52c8a4901ce08fc212864186260372203c1470f49047609c854b023a222449e88fd048a094439e8939080e19022c5cc3b0c8e088208ec1390a960474094888112a62814127824504a228245038a0b080f108c1d48d11076e039c1e38658827304e4203895b1202321461682451451101e2038c85185a248409c8a2f144a28c40a08403105a1a2a283c2a7047904e60958129027229044b08c85185a350a09cc139080f18ac5e883cb19ca03642834139990a30b44908129145e250451881410b16143c282850d0072101c2018629093220b427283711a0604e43544a3181be23ec3254a2f8062014c359882c8f5f24045cf824f12b51cc60a387ae8e171c2c041873094532e6c0968a3292b72e540968a308e7b23f449e873d049e047c51a4647875e191a09cc11d025228ec5048a5112b6091409c82db148a292c1878ba4944b26ac5ac824516b525064ab8a27048a28a2465c55506792226444811f119524f6518811f15d124e6519811f15d501360268d529243087c11080d118ad242654b89b900fe2e22310cd09023207042ecc39702d50c2e18586210ca6069c2ec4901939604b44ac46918d2228d2320c64115dd23f64c2811f12b11d3e32583b50ded1a46020803d13851a263a7812b025228ba32cc65907dd192e3a6830b02a2054c34881990d110c2e325815106152086041807d15891c2e4b38081138d192e32581530e151cc603e8aa28d2f26ac3988b5c83431a5c0d481a1028a1eba3a7ca25025a2d7a320c11f146d013602681510c82051c0d087ae8e831d040f081df0e9d1d0641081eb0e8120b62c581410a0a143401c84070c522a423dfc50d16661392345cd030cbf2e5c4e182451721196610e844c8c9b133437d4507883a141a323c52f076d19063df81471059141e1d884210a0e0e62032c64d0cb2191c03286408cb3018403186588c9b1934345805f0cbd23be07c80950161112622488ee8fc70cf42aa86f6830f1fcc0c386dc8eb31d643f945d9829e054c3f140db81b6034c05845cd87622502026c5cd0bb2013247dc88b032a0e9c1db48f5866e0c84281850b0a1e144c21388668a2314440b5422b874608aa14fc29f0e9123ce3f3829f0fe123be1e8826a86a711241a9422b877e08ac1cd842b17de2fb2474c9c7048a2e6246fc3f5029a2d8246bcd270a062b72075c23901d601a211ac42b046923260bc8d0c886312940f784e4885f1164464842f0862107c21280dc919328ac22c405580aa24f21d6c055075917ee02a85fa917f0154484448d80aa1232452c05517751c1e02a870685930154164475d80aa1d721f2c05507c9221e02a88fc90cf01545bd443780aa10da37dc05511f5146602a8c0c8a2b) (ReplayFast.packedGroup 6 0xed4648873786461ae601c8728886f10dc16144e78d72139c4d6472b91d22e4a394c98f0e4f2c141288b0e8e4b094459040838fca020c37a47158036284a0f3c03903cd1bfe45f844c8dfb037428a840a8deb2c3c4768a788cf3307c33c8b0a8dd714541cc423b8aaa08ea374c46d047d1b860678c108dbf11dc0c846bf932626744b182df131901ae5968a7100d62bd2041c0830102258a35bc5b70c021ada226c4910916113437d845e8d73094412189ae8d6f00e41ed841485ab00e458742cf957e0b5417282ce85ab2afc16a893683d307a413346b5872e0fba359c37104f9078e3a087950f0a078c39546a98a1e1bfa34ac70709820fba345ca6d162a05e45794689999e2b5a342c15b0c520de2340cb0f160a0ba453642498a5609221e8c3cd07a119ee33d802b0eb9197e297846f0d25195e10689608c972e7452680a31575191e52b80a31585191617982de8c5b18ec50684ea8c5712ec0548ba889db13b417f43f7986209ea1cacb19025e28621c2c2790d6e09f214fc29f0ea90b8e5a482e3164e0bb45a142e385ce0b8c59441d5859a07520ebc7270ee6075c3b440eb872a03aa16fc1790709077e0ef8928817b0b7c05e421987ee0862098c0390261189e01c89108b9b0bac39e4557854a237a238c2f908e110f6179855686d30e5c1b443f380720fca0abc03902ad05a621e8168857f148415f44318a5610c22b7c0ed0add16ee07a8ce68aff055439440af83be02ba08fc11f0afd044609381108b3b22e442a402b807200aa0f4c2e103d1099e133868b0b75099e5d88bb505e22aaa119c267170907a6173823283bb16740f481dd03c61cd20f4c7e103d21d0a2cec7571056076c3fa459588ee065228dc1a7103d145e0d281a30e2906c60d88ae089cf092c5b1448396da2ddc12289b689032dac4da824516e906c65b181b115a10f7e1ef8bf5171111d64ad84750de6065c37e4475833a068c3eb4447833a200a1efcb6b145a2e245be839d07be182c66b420384062d9c1218b7282b304d40ac4441933a094459644398d860cc43a541a1968214a42738cb9034110862948abd180e120a1e9c6d70f3a06a43c341b1826a06c20dbc47501b905a60db8168848f091c36b430b8df61172124c4a301b9091e1958796848314342734203849a091c5b141eb91de07da0eacc3305a5074631484e2822f0f4c08b41cb83a2072c39d81d50e8d079e5088b13025e2c0a092c51700721f0409241cb8396078439f41d183be07ac0e9880e834314a4271413b960a2c2c1208b06824300e43164113807201e656b8b13024e2842026c0f30cc100e60d08039027a04ec28280d1044a048201cc1a1007201e4089804d0c8a19cc104804f192a035c06788fb0d2a195c37a81990cbd068603c803902261e94090c113009a0922089c03900f2044c10484d7084204841f4841d076a0cf41d8839909061324645814581d207f2090c0390842044c11280cf0242063c0ca84390b99048601c84210226089406783b1076a04841cc84810072108408981a1044a03444ff83b5028a1a220d0c1131672152c01c412d92722202089c3b1076a04b401c841d08420a0c3158c85022603a46168c8b067a00e42118252825b01341da81d1041a068401c842302be04b447b41d18072108420e804d04060ed40f38333061607441d88079067a120c264895303ed0c2e01c854b0d521d3c49c807d023e26220e8c5cd0071015610480550df60c02096c24f10c904861f4803983a20c2c096804d02423254068813b190a00e41568d13025a12540908c85009a00e41568c9501a20504614850d0a1e04ec06b8079036a07bc220844705ea09f2223c6b504f90c2e0268121025a074464a80d1028230a42878c8500720ab4297849908661e9c12941d18242321403c812d0072013461687250c9628c46358847036a31120a7c20f027a30041f2414788ee064a096c12100720134642812d18f21a046168724825b04846428039009a30b41858724824300e402686730242191464a80cf01ae222c34a86f50cae066441641218072013432287d10ce601e409681f303da1a1437a8115028e111c0d380c102421a54184818e825b013432286f50cae1ae2072c2f313cd00e601c8b3901c900e609680e5076a00e419e814f08f231b20a7c3b501ca0ec4642823d0dee1c92096c1d1009a1c240a7864e81cb04b407284d781f633ca096c079076a0394096833d0aaa00e4298820907620514392831301d203745a081fc828b01343248145030f061c26b81a70c4d04b60e880e5076a04b46308c2c825b0134392812d0b2a19240a2818709af1b7c37441d183a22222096c18b025a1672072c04d01c90afe28d885683a324e40968820809b01e40e8804d0412326402782c717f203f443682bf03da045c68a88d70b661b8419f832d0e9e1cdc35442bf809a21b403c81fd1a4e14040e88c99058e0edc68a88d7072a046467441d183a20132145c4c510cd08ce3458ac882a31afc0cd86bc82730f2c66f8873043a135424c404d809a18fc03c8053090a034c13984d700621acc68783ef09aa136c26482a910ce087424c88671116196414582bf0d1e04e419b864702a221243f8883504661bac54546478e8620643f0882300be08cc54541398272191c31082ed15110afe3a681510ff606643f0428b8e12)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c6a3879a87570eac421435390160ebc1a944f9807218fc6aa44ed892a2c7218fc31f17d1139e270872509d113962cb874289c7322c19044d78736182225dcca3062504fe09f863b0ac512ae28585010d2912966508a0d023612ac1a6448383fe07d41b884a51771110607684408633321c18c44818cea00e463887a088ef1d443ce40c18ef21e4c3ca876d01821e02222c37f070220c20bacb1914f205d457e437b86f61fca0f4c32303d10b3e19182ce84930824124443b83de184a003c179000d0e0e29383828517134414544378a0a1efa0e8c52703a107560ea874a884f00e43c74425989e10c466f4421845a1832074c03901d1104600a8ca91842043a206c01b0e69029e053864a87fb0ff40f281db0f0d0ff639681d90e850f7e015813d0ce50f763cd81550f0d0e8e01c8770852b0e8c14a418f831e11121d8c52108210e8e1d18a7f02f62c7a1d1c17d02fe29ba1bdc73303521af214acb03162a0604536423f852e0a54202823e814f029c47f43598fe20a94346431d966a1b8c4ce43139366061e0c382511329061e4c9824b1641054e0c38a14808301040a940a7814e02a44fb43098982133443342d387ea1ea2161c2c305a50b7e3118300835b25b401e81ac857b18ec2c4861c845b1414451422b8a0621fa0dbc1b7063908a660384e4837b12bc3fe81bf037a10ec5ec41d58eae0d643a941bb84de229a042c2c3010a10da0dbc50b0a1e144c0db418b831606640d3877e835f1d2c00d86a6835b240448489e11485068601c8a10833700f45e7418f831e05fc0b98a82831f2a940b88b50830f285c122895482b3272c1228b9a808b301c27140418d220104022895882a7284c58b803f1321054609a875e82630434098414597ce28b2096cb4117e5048e2738480824311ac3744103923e09ea021c3b5008503fe01c812280d706243764043808601ac3f1806b00860f4c03583b10086048401c89b301fe1bda035c3b10086048431f820906f614c459c8cf309ae03340a2806b084610742a58103067a1554210851102a607f2081c59d04a604b407fc555047d01ae0a28cf3019e2ce429882090762010c31f8151067e0cf42aa8649030e06840c5800d067e0b3419e853104121034630823d00d600ac4438399077203fc48f811504f606b465c82f502b2274c4b4897b139e275c4ec89a3045a0e8c0bf839b020503fe07f855312f604d44c340ff92fe04d44c5406b867e0b343e4806b01fe0f044c0418b8d9e1b6c0cd86cc81ff1f242a98acb15ea03fc0c486ce82b3154c4b989a705be27aa0a8c1450762010c0908150825b00ac28881af025a27ec51081710d9905461bd81590a62082431f840d18c208f40c589df035e1554349818f08e611dc696845b07720754276855302a219ba0d7c02b0c92144401e897d12de26940b881890ecd05662ce8507136505464ea803d147d05161bd84d70a6208241d88121007205640a88423083a1f3c2ce833d084205120acc555067a08fc4d9415199e6033c066837b09ae2ce402181210c7e05640a841a182d6144421f83fd083e33f447a41598c7e192419f82cd067a00e4298820907621034630823d0f921f3c20f8511110e0e641dc806b09f207f425881a107ba176a035c33f059a247c08a827b035a32e435f800d02b201aa0d0ca15024e2b6a0a8c03914321bd43248c27003605420acc24514e62cd416f8af6828b0c4c0a2412394fa298409389ec81ff264c03e8a708087010c211848281d3284456b8123160501563ed8a890f5e2a62021c055024218fc2418425083e03a40e380ff0762056419f833d059a1554338863f081a0a9c25d8d25008626b4432862b0aa60af41e089828087010c00686cf0db608a436841598c7e26d45878a2d007a19c207fc0e90906107c212812100722c3c46a833d045606ea074c1e70762120c20f8425024218fc20683df03420cfc19e82cd0976190413d842701d228343388d2502b203fc184803d016e267c4d5895f035e260a320c2cd0c7e103413686d70ce20034692862b935a331c4d844bb931e19c400686d687bf079c4da8b89161e28b45ae803d07be18ac1368b86890718fc33c867100721cea213c3130e46289424184bb0f3d08ae64281b1985a1f320acc0ff036226b4568815915c106c62ed85530b820f043028ae5120a2b9a07fca270e3e280202ac121084e1cf419e833f059a107c298822501a22f441bd8209081a06ec1d8864101fe247c136805507320ee41e8831312821c8c2a989ad007a06c207fc53117ae0cfc166833d044a033c206827b19720bd46168d3b0e461a3c64583b90aa62b445b18b6916ca03fc1154159807a0562320cb051626154c6638736837700e408981bb0c821f3239ec531044a03445e889b5161e00e431f840d145a00f41ef8665123e15ea213c531084e00ac39dcb05131e093c585473787822c2448f8ad68e3f0f042a9447d8e3e1cdc23e87088e6f069c0d188288e4b12940fa417782ee0604540471f8fe61f840d486f288fb069438f444181de193a1eecbeb07b90af61ea8449036d04861da81210846324401c88b882430ed464883b502420ca42aa86f70e6d04861da8c910e760c8c1da832d065233cc06782bd167200e404180390a620cb45eb8c2d088223f448f812104961c92220c03908b6110423e871e8e77) (ReplayFast.packedGroup 6 0x982217c6f90c2e23ac1cf82f307c510b6011826f0df223ac216837d020a0bb42e185f906c60294456442d84e22342213c37d020a0bb45784421802e096c5f082b887c7096c2e7822e86c30df41b0423785da0bcc459402391ce00e411b894f0b0a09cc137894d113624cc00b825b0baa151401180a5005d08de11b887b0b0a0e04473803907c624cc44d819b8072066a1f1c381050a1e3211bc92710f6091448e40f381ee2d32047c6b7046d011e079801b011e074c023807d01550aae4f2871284230f8c3e18211084e0aac4c7863f0a5a2ccc39342ab95b20ad41f242118f860f8c02982ab04220fec14e863f08421e3c01c88410a5a0fc446d442184220f942aa84eb067612b21f2c4470e250f8e3e18bf910350f463c586d10f1221d43ba40ef8e5a03c4077866c805b00b428b413d805a04f215bc02d056d08a60168228877f00b427043ad805a10ba042c02d01090e3e0168970861700b41854383805a11321bcc02d0dfd0d7e016870486bb00b4255432b805a0f42094c02d02510c9601684ca851700b4145404f805a013a184c02d0cb10b3e0168382859300b41d64293805a17ea148c02d091909a601688a4844f00b4383420f805a0b22106c02d0eb9082e01683e4841300b443341f9805a1bea0f1c02d04d1039e01680e681c700b407140dd805a03720eac1d506620cac41e41d58e320c94389418d831a0de42d082cf03c6032a0c6c1d506ba240c41f406d85de01b20c0c0f3189105be0b58c3682bf0a3c092872c82a300b424b8596829303b433e4117866e0c7a086c0f30d450406016851481b7060425c838e81a700b4248848b07661c1c314870481971cac03dc07b0496090c4de407b971e09444df403f9536259c01f824504a2093c54e8aa315420ea418a8a87008623ec1db8a6f0fd6158c0a4406d85da00ba01fc967005a29bc0158039153600fc550863f150e088c1228251153a2a8c52e852d075213e415483b70476045c148815114c900fe01f8a9a80d701ac537803913e219c401e896680d729bc01c803702722994035826f13e22a7c658853d0afa040409a8a5c80d72a6c550803f849e259a016c03f005a082c1078115118900b6016803f11b2227c46a817b0416083c430807d021900b6016803f808608241078506805b227c0e3885f041a2214069802d00d6234c46a81710312218402180cb007e1a1a035c15f041608240b78cab11c20c24472805b073e2f942e185ff00d601b40fc89dc80d705fc46a402d910a034c44f815f04120a4c47180a100d605bc65588e1061200b407a80f30aea1a741b980da80d7234c44f885f041a23540b8807b00d5058e0b085810afa150c2e28603195208bc1af83e2821f016403340cb841a083c10487a30faa052c3ec409d8772043a003c2f3044e10b402c84210bb6039403684b5096616fc2e180ed013a015c2ff88c902c615dc0398c5108ca16a42d685a70b3e032c27f818d00220eec003419f825e0efc00b85e10c16067a227c2670b9a07a41778bc0871f10841c784d688430e6c227861b0bb5043637786dd021a1b321adc2cd117a18c2002c39f00090cce1ad8332827f00d409f436783de0d9a09cc63f02710e0e2518382843b083433d413987960464210821d0272160c29644218a961304296805304e6108210ec21d0a9610de018802b028108760298cdf0a96146c26083cb17f21214139821d032a14b421b8539036a14fe23a80c68a7309cc0fa822c843b322c10e833c8a37337c1558a1d189d130666f84cd09820f2c44e85150c520ada209c52b0825102e1e2840a82af353c3cd402f805e2b1c558825112e900be5588975005e010c45b824515720ea41db8a7f022f0ea401580e70952045c6428c2c805f00bc534413d980e039a017ca5f14fe00ac4ba89fd007a2a6455880390086042c6588135027a14f429f86650afa163428d8053090a0aa4080815711f600ba28dc24f12e90a8634682a10fcd08a61da8497076608a428b445b9456116a184c8e505b6238215bc2b70611145e1d783b7092e123c38242138a5e21320ebc3a91975062e26d869a829f288c5a9818b169e26a45428acf160200e4015803d0bfa094429c8b570a820084658801715be2d541ea81190dbe053c29686488383199c32181990cd1062e5a78b5104262c0401c821f0fd608845018c3b019a033c28185010382064c0c581d684272c045a88b4f0072084c3b5817b1509138624a82fb09c21162243c155090e23e2231c0171792182c011417782ee118c54c44eb8e2613ac28b851a89d71fcc0d487de808b149c1d9804489c3133c26186fb0dd50b0e3e282c2827f04fc27544a189c2127e250849f063506e60dc80b08b2728f41174523962628443448b04885708ec3ff43439952182c2c942b78a5213041f3841d0c9a1baa002c42b000a0b6c15b822e80970554152804a866702441a140c7962229b45088b0515e6306c58a404b81e6003419985230352031c025459787a21bf20a5c14b0dce21622c4c7f103461c72148c291029632f2148c63f052100be31f8589033a1b64365802f0da516263be87770eb600be42c8bc5005d09062828240894f0ea42534149829219da217c495085d058e0bc81628ac73214156451386ee02da288cd1501f216ca285c50b191e191a285caa3146e02945d045078072)) (q (ReplayFast.packedGroup 6 0x71c1ec80bf054e110c02e84fd09ee0df4278884f10a612f4319860107e61e62025c0bf033a0a9c04d800b00320df4025826d06da0ddc1b9884f10a620fc07d82e9075a021c4a48095125903ee04388ab116a02561ed82588097067405f82a906fa13c4682827b050a098c11b86af00962e9c6438851100e0b5c38d404b86fa067405f82a904c61abc153884f046e0a1414380b7038e341404d80870032110c02e84fd09f613dc06284f10646012c04a881501f6214423f861f0c4a169430081b30762155c4cc83c1082103ee2368493066e083c190404b86460df40ce80bf05521abc153884f09e202c407d871b104a012c0aa8bf710a2045c40340c9833a002c00c88b505d20eb44a440bf84b60df41c08833012e11140ce8019088613ec05f826d016e02c40e3870f01f6206406482bb05fa0c8c19b883703523332064c38106fa20cc04b825b033a09b405880fb10321c3c05b81c700160324278882f04c222cc17085bb0fcd09861c0882f0e1e018c3f3425b86fa0e044198097088a00641b7836d069e0aec36a4237995e332a0cec8ad010e002c1be819d0c3208dc46882ef04c2176a11bc019052616ac17c80870016067430c839d086608dc174849d092a22ec25884c3099e137408084690732028c097834308c61d941ea8616846f006414985ab010e002c0ce8619073a0f8c24d8616833b006414985ab0866002c043837f033a0be41388cb50c2e11ec24a825b093a1ed42e982e906c1067600c82930b56021c00588d1014a08dc15b819d11760bdc24e4293810e002c16e82b30bbe14dc2e885f70b86176c30c837d04b6185c1388c4111a108de00c837d06fe11ec24a849d0f6a0b940408363066a17a42fa400b846e021c158800b0a6e237448b88eb070221ac01e82930c7e0a9c3524293803223ac253890d0496245414984ec8563021c46e890f056221aa005c5cb0ba6096c48788eb1182002c253890c8527006417b88a90526244a158c03908410a4e16c82b2846f23ac11b808710d60f0c475425984b62f84461423784e6246a043c87d0df200641c0837d010e0b344468293113209bc4478237112a0bdc44982b30bbe14dc2e885c304b20e241174293911a021c16680190bb616fc2ee82b311260bdc14940878df20064043889705260eb424a84b1056e2264446837d05de0e7458d4293912a08de216888c810f223404386f900320b741748893112a10cc1d684950986133c19c810106220a4a044c3c703c5021e44686f904da223c13980ad1131008e154878c8033022401182b1046e008c1cf80870032226444b859319010ac6043888c815b325c63240898112021c00c802304da2264446888f18ca17242df8be510f9022637c8087810e008c00c86190112234425b842711d5022604380230032186416d88eb011216ac158849d05ea0e6c1be837f17ca0bcc21785bf0b860d1c284853500ae17fc41d8891061e05e446485770a3e02b438842db810e22b2158c8eb033b0944438408998ee23aa043c02305620e6c043808918ee08bc1f185c30bf232040ce892b04da250a0cec0230562021c044839b045e170c2fc8c8107c6067449782db0681067601182b1010e0224173839b07c609b420d837d107e0bd40ce892c88370d941b682eb0e960a9c154848d0f1d0b9e1cd822f0b8617e464082e705b609b41a0c94704a221da16dc2db04da248c122887685cf0e6c11785c30bf232041f1837d125e0b9c49682f5107e0dac42242e787360f8c0cec25110dd02b6278800b1779022604480230562243c0ce8089121e021c1588023015a245c64085f30bf214d43038341119e0b9c13182eb8702111415d882e85cf0f5400c8c39121a002c46040ad811202b20cec9131096111a044c08700460ac41c0825d0ba617e4640891704ae00641be808911fa0dcc1b288530ea620cc15382a9091a1e62044c38106fa20bc41f82a706d6210442283db0f1d021e0438089004502b6136890e8113022448a82eb1151022617982e71161021e01182b10736021c04480ad070209b4487858f00722372056c0870112008c158839b07020bcc13688ab0b1e00e4450400b87020dfc0054089889a02240114087889a008c0438089846e245a043c023056212e4191844d059a0e041be80c5017e0324232833f08361c3c419836d0e920184056856b0abe021c044800d0d4a326440c819d0aaa200220dc0230562112c1be82a908360db43f7441b889612e4191841a891b0f6c00d86b08837031405f80c90de61a3439a841b001a01842ae446588962f72226ccdb00450ac600c82b112350bc600b838106fa30f417842b180320ac44a4825110f10ac6011839f0032113449282b1128a0c3c16d893107c60b3419d42db861e0a1422242b18032008c1cf82db07c60ac4498853704da170c082894a889b00641228878888f09b448b43c384da243c1c0819b11b900661e1801911510f0e1e18023073e111c1f18237003209cc4564447803221f2216c25110b90f0e00c842d11550066011842d00310bc61be8c40803310bc17883c3111a223c211801886c302042f58334803309cc5f288970b7e170c2e485f900320d8444184b119bd0f0e178837d0786243c1398be5125e098613085c285e30bcc1788273122d0f0e1e1839f07c50f0e1be827304b60f0c48b4261814a) (ReplayFast.packedGroup 6 0x18e2028c02b07e20f6409c8c5f00a21bc40958a39039a085a04ec4c7041a082c23680171946080a01bc489001100760be817b005d005e4da82d5002e00dc5c0401782122e245168145161e010c139826f170e2df405280170e5a0074035853d19be0fbc2be8ae30af60272084ca2d16d62c3c1278b81048a2dd4084827f050a066c5be4109985a2dd2075c0eb18610296052800881cf0e4c04d40e38d1a1ea43fa87f10de6009c386855103010386080809a815f07ac05b409b80860eda02bc4a9041501562bc8057071a042201bc24f16d500265448009006e2a5c0868273151d00de4f7804312ca00240868a8f048a09445458a93075209b465d8a8d015e176c2df85c70b92151412e827f013600dc536803919ad002653689ef007201544b2810d151e09bc5468017057214f42bc857d007a296c00480e314c604e4338405584f627bc4b2803d12ca2a5c5448a95021a2a3c122825115162a4c1d482850196112402180e1005e01541db80e7066e12dc045801f0d550436544824f12c903ee03b814681c700e466e81350715032e0218cba815f32941a4409b80860ab203cc1970d9d01d603a82ae80db30cc2aa8bfa806704e45fe4021848a29ca00fc63f0b06007c2828d2708ea12142878194803f032c1548505015e349c01983a50a1a143c31f80e300562c54582801f04da0544588813305da084419b806d0f99007e58280371612284400b8b1514da067c1798be51606171c2a28021003e01e404d8c1909061a2c3f440e3819600ac58940cb855218fc1d281391a32102a057c407006700cc31f8b33015e144431f850f0b062ccc2828033015e327c20083c5079a349c0ee827b05f21e9c0ff80ca815f0f141e6827b072210041e783c5072e143c26e836b1a2a31540928cfd0f8a00ac12380af02ea1dba019c63f0a0a160c1d2850f073210cc01980fb04da343c68a863d0d0900ce31f80330062038a07dc3a50c7e160c5998399086618a40ad85051a4e143468a848512320d440db806d03fe0632064c78702961d82062c43508bd030e23380c304a2092c55340c392d2090c4b540bf892a2ccc1638a2b077d02e63fe84708167017c0ed803e815f10d40b640ad815e134426283870a3210d42b280ad005608ec18c84ba815f0e1c26880b3098a195c21a845d012a02bc05684dd09b61a840da82330d5102ce26884c5086a272410440af815a10d426884c5190e11e404a8565061102b626884c50086125410440a98d8e1b040d286bc80db0a2411c406b80da01ac26c84db016d01ae021806b06ee01b422b828b016d002e005810c800f002c00340a3801614ca04cc00b0ae5025e00584fe812b134426280dc80d70254036806b0a520ed4185406b86ee0254036806b016e134426280dd017209ec13e8265055902560358095012e107c156409786ee09f204ac06d182e3302036c377012a01ac0f984b10136025c04c84e9186a33d404581f100da059c33986f7160a2c54536843d15e50266051809703e602640b3853e8133025403581f307da19ca04bc09500d607cc04b80a3013219cc01583e7071e02cc2ca40a383e202da04cc09703e6341404c8375014605b41cb85948147159c16084eb018d02663118be90326051c23983c90131025e04a806b03e613a461a8cf5011607c403681150ce6025a04cc36f0595025e2b3809b1a0a148c27582df032502561bb8095080608b404b8c6b056a06e204bc095005610241ff806b03e60ab46818475161502561bb8097012a04b404b83ed0129025e1bb8c6d186a025c115409580d607cc04a86f7190a0ab46818b0b007219c43cd815507a1025e0f88282812b144c1bb808b127e04a2045c5270941022614a8358810f19c4152879a80db0c94096405d867e0172035c3771a2a246202ec1e904ce113c0368ac28097077c06180ae804733fc1db80890731006617b8cc88017002c1be804b0ea6021c0ce838110660aa4357801b0f31002e0ce80870032110c27b8381018a13c4011835704da09cc1b2836b00ba0264045800b105e2114035881105520a9c05186a7108212fc31786330b4a18040d9810b0c760a043e1400b80ba008c1b58365033a002c00c8095115e0b441d688b0812b022c030820481170174011836b06ca0674139826d0096021c00583810e921d2c3ab80c9054e1d541ed80fb04b20b74495406b801622ac05688b480bb008c00c843306d60d9422f80188047008c31f804b033a021c1c082a70e921a9400d878c8047012c0ce8019004601746158263055209ec1ae8353069a036467284330aca0a6c045809505760c5c576835f0a5e072c0fd806a812b13dc062837f102632243568849027e31d43e3408b899a0fac164839880bb008c01c804b033a021c1c087490e1e022c1378095024e017417584a5118d022e1c0804b0e921c3c04b8019088613dc06284f104f601ac1ae84db069a20e42b782ea80bb00e403088a0804701740ce838100450176025819d00320dfc02e82ad04c609ec396879706ba025c1a6806b08660aec26d845907de11b4297822680d7021c483806b01160bc44854097810e028c05488b280bb012c02e84fd07021e343cd87870ce230ac13187ad04f60f642bf4095810e22d4052894a8097067405f82a7009609bc1398095012e0d4a04ac0190096067413980b709b6))) (q (q (ReplayFast.packedGroup 6 0x1ac1b884e6816318fc05280bc815f029407080a500660a7431f80af016a03e406080b1017611d423e8827055208ec1ed8ad913be042407840bb814a20aa058c0af0176068c3fa80bb01ea030405781e1016202fa05dc0af014a11d405a82a9018202bc07c823b014a00cc390847d017e02ec1ed810913bd030605780c1014a1e1a05ac0a5016a1e1c05a80af0183276c3b740b5814a07741fd80af016a02fc05889d10fe902fe31f8588816b02940ee81ff015e00cc31f84751056209c15483db047605645ca40b187b6041a057c2a90361029664c80fd0c7e088c693801f1456039c04d886d0a5a140c28080bf0752235c2428d15023205ac0e281fd0162144449a8d3b026a0c4c01c80c0806718fc0198c99009e088a019c175014a18fc0198065805a02d2019c0af07f618fc24288fb003e00cc0ba80a5027201941818301064604f45fd83b301d60344074810e816b09cc18140af8a22029609080a519a6007c24b820b044e18fc24f83ee814b048464c83b30552029405b823d030d0296090801f020a345406e8273193202bc05a80a50a161b0a090c33f001e045e19f832d08fa005a087c63f0f360a741e9850701a9042600f8056820f0a74081c525043616dc3008414817718fc38e87210e121c0c56c80bb0dc903c63c3882b0f76184440640af815e07fa075c3a7074a04a41d740db85e6036a003c179000d038e345817f02e629aa06cc74300be1f8206ac7870ec611843ce40d18dee051c0c8404d8a4e013200ec221043e24842818501019a033c0ca858b003a16d42ec8118803b070c0928167003a1dba065c7f105a6038a05fc52f0a56116a054c37b0152069c08b40a583fe07740ad4093865609ea030c30d00c2018c39a401981ee03c4331400b892a010c05280930032002c08440198032010c24a80a5017e160c0738175190a050415680d904ea09ac31b845a8017024c01c80a50ce2010c24a858301ce00640eb800b01a20502005c4950086075c19f80cb0f96009c19e871d0016323416b88088197010c049849503ae0cfc290814d067a1b9464682d70f61024e09f81750086029405f827d092a0cfc2f3810302bd002e06583a70086075c24a833f014a02fc2c1817509e60afc2f2852106ce09243588817109e024c19e871d191a002c40440d181be138c19e40a5814a18fc27640a582ea029424a82fb05ee3454029827b179a039c154826a814b18fc24a845a811f017c004400182ea26e40008977131e010c01589ad0256255c2ed85bf0afa048c0b083a90f220de44c14001808602fc0ba89b904fa09ec4d6839d12ae263c13689b701aa08bc2e38545007202946338001004a25dc4d6839d131e09b44db804301aa08bc2e086050b7e15e406880eb011e048a075c039092a032c1d08107029a0f84258845a81ab0bbc00440a5814a255a068c98f0072255c1ce89830782058c4bb408f850a03aa037c14303c501b660b8094801b2104033881b0f1e1fa438986a7054a068c0068487035e01ac047884480cf035c389874b0fd2017c00481990cbe200a026c40709321f4c06e8c34807b1104026400f801e14c4295803d075e026a01ec52f001f08940688d2700ce003c01e83c507d2089c09081ba80cf0884021804e807b0894068800f07260f241e28227052e11b411c8252801f05d429780d4800714ec2ac810f00de0b3417980670006010c01e8177001e13b40a7806d035a18c20bbc2cd09da053c036896c807b0b3417482dd007a269403689e2807b0ba416e8177007a003a0bbc2cd15fa01b459e403d859a00f4529806d1441011e39780470f6d05d6021817508b6122c248835e82eb010c06982b681d70ea40754131803604c202ec2cd00b905b632782a50e39056e385869682a324fc616812905120a3426f827682970e9c04d41478a06349c23e4145867a005a00ec01d031d01d619984f500e904fe24a80cb17560e9c1d2809482070ab46428102814f04fc05340b985f202e203ac32700e9007600e8176827f10dc27c4135859a0b0a099cceb090504b60fb806b03e904ae00b82e90011045e36381a30e89044e1568d0300a9043601c8c4b0f35042601c848081bb149c49f80dc820b1f4c07dc3b30705031e07d81a1022600e40748ad71622042458286b9021a2c5406381050b7e172401684c909aa040413783eb00ee2c2412f8b0c821b0d740c584db0c1a0a42084c423022503ee1398112816f00e405b867101c318fc05ec4370a0d02de01c804307b9029e01c8d2f0db1022e22b83710115016605b80a70e5a00e402ac59d14ea2c2c02180550f9e02f41d480cb17f6016453a40bd8b3a1f3c47d809d87520c5202ccb23166e265c59d839f00b21f3c044c3a90135016623d80bd161501565668af902e201640c48997008601f402a85a3035611ec40e408583760a62028c3eb098e137c269809d043a09cc1b8836b07da019402884d90962021418f8be9059201dc04440858962136426f805100ca0fb41b5837104e209cc04e821d07d6131c269865702120214202823f01be03ec044c08901c10216681808501c1042664285551a060b14070cb1716762c8c59b817d0309027626f8c3b08ea0142032c27300a5014626984c701c209cc04e841d09b2137c203837106ee002402880090676042409582a500c904261828d3f061e) (ReplayFast.packedGroup 6 0x122c04a806d005a00ac070400d803a137401f800d00d6018200ec035001a00ec031801f003a00840cc8008804301ac26e80210e71007601a8451004627242b281e502ae008c01a81e508a227243cd801d004600c401a803b003e07940e78025001a018c26e814d005200f4010877a807b06640a44029804e081c035803d00460fc426e855b0ac2161c2a681370092042c04f80470042028c03987f6804b1144614876080431b84445401f806a01ac01183f108a2159461489c9006200ec00e801f03b61eec3d6881906d602e40108475004a10ac411402584320032010cc291392141c2b2832f0051007e01e829f07f21d0c397865d0eaa07240d18525011a105c08880f2803b00d40358021003e076c00e402180d600d40108025039e007a012c02503ca01c2010c06b006a008c26184d909ba011c1e781d1003e079422b806b006e304406080cf0041011e26184dd08a206fc51c80cd10b500ee03586c3006a079436b40358de601ac39a809708a2008c4e487f108a2008c2b289c911e603b40068457185213743f387a90ede074c00d87dd08a6151c2c385d70bc617b460982a3021608c425781bd02de1fbc3ff80750fd900c600683310de600d40ed80310e120cc4006403580d6115c21c403189ba1faa011c4dd0046149c110402380d6115c26185270a3211d4034400d8046149c006845700ce1464057806b08ae01a2006c45708a22724006402d88a22724037402388ae1fa4262845700ce01ac40d874b01661c4a010c46b0329001e1cd8006803304bc06d401392c60084538400f8086004c016800f0032020c07340198026010c007802d0d6a0ebc011809b00aa09cc17180190086003200cc00f00aa004c02186b5075e008c032400f8026010c1f783cb005a003c06a401380d6010c00c80e100261aec04480850296037c0ca803307d604640278c3b00a200c437b80e880630a3c39640198026010c027808900a200e400c80870022016200cc02b008600c404284130a0d004e02180d3093e01ac028804d01ba08a401581c701c21024009801901861e6c04380c88033004c02180d3093e037401580e1081201440268229038e0fc4035801900860f6401a82a5017e007405d8700806b010c1ec8415014a185405d86350a9e00743c187ba8033004c02180d3093e037401580e1081201440268229038e01ac1ec88270eaa1f2c01d80190036009c2778817185605443f8884f012200d402a8c530a9615240638a1f0ad205fc055403580860a7409d81a301cd004e02180d3093e037401580e1081201440268229038e01ac64a8431084a03340a88baf00261e6c02183d9109e1d543e5803b0262205a009c013053a1f3a009c3d900aa105430a860f0ada153c2c385a5002600d43b086d7004e060201ac0c7006a011c37240359906009c0c087028027017400980770ae201ea018c409006a00c405840a580620292019c031006500660188018819700c406540858062021201ec03100790036018800c81cf00c40b640e18062044a06cc0310219035601883de81a300c415040c3806203ba043c031010d030601881c0817f00c410040bd80620d6205dc03111e102860188652813300c4328409780621a3203dc0310ce101de018869880e300c4335405d806219fa020c0310ca900ee01886b0804b00c432d401f8062198200ec0310d3d004e01886ae800b010c4bc89ab000a004c00589cd145600fc465801d031205ac4d0401d935605fc4c880390ecd004e4e3800500861e4403d40058fd626440218005003e0ab464286728023007c1564005802200144d5804300261fac423874c8027022408e40119386264420789cb02ea0042002c005002326ac01f89cd02fe26440188043003a010c1d1400582ea270c4de803b137a273401f82f31396270c5f280bb04ae171c2a2827d06ae21a44ac8991008200e4207811f0b3600942a989850026004405083b9077a01c404c85f10b7a00144e2843f070a01dc02e856507522f8a038c9cb139a00fc4e189bd17ca1704302827d05e616fc05d89910072103c1f084b50aa60ef41dd83b912b201042cd801304ae17741ab886900e201744e2823502ba0c1c1a285ef012d017621f805d00ee0bd439882fe8177272c4e189bd1382189c4c8403b801609344e340298e861f8440c8029007502c60218084815f0f9438987f903321f7a001c0030b8d02963a186610eaa03dc0aa810280bb142413c405380722bfc507812715a900ce64281128063014c00fc63f00660aa441a80b100ba1c7407a80bf0f361fc40ec82150b7216bc14e80a504622cbc3e58031003e0502052c0b10f9901a605a8008806700cc034833b014a02bc03580b50012155423a40b580c20aaa034c0af014a045c29380b503aa005c23a846f00d2126205ac527127601a600f80fa806702bc1b882a901620294019829d017a02d405d83fb0182030c13d80c700d2060c506406984f601a406340c386520512060cc9101a902f6045847c80bb029438480bb01b21f841fe805d006600fc099847d00110176057806b015e02943f087091036018c1fe803f017a0d5c27280330c7e007c167828b00b902f6052870910360cc43f0806307fa00fc057801f017a18840618cd3064902f605880af14f629e426e835a817701ac05740b5815e115c29380a50066)) (q (ReplayFast.packedGroup 5 0x29e2001c0390106000450c8017168e29e4007880502fe2c9c2d88023000608ba000c0010072258c1288a708003003c000802d00560c8c00c8039000e007c00d8025003200e42d88d3100390006040807f000100b6191802b002b006401c8175000e020c00f801b005a00bc0128035003a03143408171002900d61b982fc804b1b241ed8024805f05d421986830636117c245849105f2024a015c0391565008e00c8039003600bc00fc04107b600aa00ec71707b600d200cc01900461d6400e800f00320c8c00687d31771006603580390032007c05a8a78803f0064011801e803300f400e8039001e1acc13d8019050a054a01ec02300d6103404b401d86e200f426e801c807b008c1b8803d003f007c19f403d86e2008c01c85b10fd1007601c800f000e007419f832d0729008e0218023007a137426880ad098a136c13d827d020200fc063817100a500fe61881f908661294611403d801e0034011806b0072079c61d817b01421c540544023801e010c004803d01fe00fc60084dd09a20404011845507ed008e0068c63023607bc01186f6808700e4009403d8072001c09789ec805f003c00340298b3a00a402a803d001626744b1800102fe00bc02a40298052015201ec24f14e201f4582403b8086032a01ac043108100ce021879a8063010c043402f808602f2016c0430b3100ae0218098804b010c36240118696010c2c88371001e09f4015830f066e00440098043001e01ac012843b0c5a0362015c591001e022c19e4025808600e4053872d07a6023a009c02b01c600ac14a802d004a004c0bf87cc804b010c0128089057a027447d816904160eac688800f04f100b614a8025001e16c42ce8083062602243e98407005a0da4389402d863605ac1eb8285047500ae021899d165a00bc58a8171029e09441278b4700aa0c740448011013a0a2424b848f032a015c13440298086039a00cc04301c1005657a8afb05ba29aa003c007168a266c1288b2a800f010c53e8b1300162d2c0bf87c9013a2cac4cd807d01ca191447d805b15fe2fec59f40058a9e0602000c001001e26e2000c001001226b44318019000a255c00a810b000e267c012c1b502ce045463c812c803300244d6801912ad005600a8001800226ea00ac00912ae260c00a83c1024e26b41798be50aa6166c2df857d119a342a011c39902ca1b7a00fc06b0ede008c39a8527003e003c006806b09ce0d5c01280430fe1009604b87e10a4a012a011c76f007201ac00e804303de02f401087a90e6a025c3ee83550fe100860218032803f0a7405e842901a10076006800f0089003622b800d001e007412080fa803b) (ReplayFast.packedGroup 3 0x807b000600140038001002a1b5a001c0010026000c06b8005000e1b5c3cf800d002200dc0cc877b0426005c0a6800a800b004c0038005002e004c00086d70ef60664004805f0e5a035c50181ed08ed001600086d700060004018851d029a003c0138004802b004c3ce879f003207cc3964013816e001c0058729000e002c00080130aaa12ea009c0151a9a01e2005c00b0025005e63c80168033017c0d38008802f00043b0401584aa1b42007c14d07ea185420c400780021dba001c033000300040058019007200a414e80130072008401d40018072000c0008a19002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17564 : (runProg 6 (evenMask 217) (s17564,get4 s17564 0) p17564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h36 h48 h76 h82 h86 h88 h90 h100 h102 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u82 Z1000 82) 84) 116)
  have u92 := (R u116 (R u84 (R u82 Z1011 82) 84) 116)
  have u68 := (R u116 (R u84 (R u82 Z1012 82) 84) 116)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s17564 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5628 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6934 u70 70) u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2846 127),Z3774⟩,⟨⟨Z581,(R Z6042 u70 70),Z581,Z581⟩,⟨Z2001,(R (R Z7095 u74 74) u92 92),Z2001,Z2001⟩,(R Z3093 u52 52),Z4810⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6492 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7500 u88 88),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R u127 Z3248 127),(R Z4989 u76 76)⟩,⟨⟨Z1307,(R (R Z6779 u68 68) u88 88),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7668 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3524,(R Z5356 u86 86)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z5737,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6966 u70 70),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u116 Z2896 116),Z3860⟩,⟨⟨Z682,(R (R Z6115 u74 74) u88 88),Z682,Z682⟩,⟨(R u36 Z2037 36),(R Z7121 u74 74),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u127 Z3152 127),Z4856⟩,⟨⟨Z1080,Z6576,Z1080,Z1080⟩,⟨Z2241,(R (R Z7522 u88 88) u98 98),Z2241,Z2241⟩,(R u63 Z3269 63),(R (R (R Z5053 u48 48) u76 76) u112 112)⟩,⟨⟨Z1404,(R Z6807 u68 68),Z1404,Z1404⟩,⟨Z2594,Z7723,Z2594,Z2594⟩,Z3579,(R Z5415 u86 86)⟩⟩,⟨⟨⟨Z369,(R (R Z5847 u48 48) u112 112),Z369,Z369⟩,⟨(R u36 Z1819 36),(R (R Z6999 u70 70) u98 98),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2961,(R Z4733 u76 76)⟩,⟨⟨(R u15 Z731 15),(R (R Z6255 u83 83) u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2121,(R Z7162 u74 74),Z2121,Z2121⟩,Z3208,(R Z4910 u76 76)⟩,⟨⟨(R (R Z1180 u83 83) u88 88),Z6655,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2300,(R Z7556 u88 88),Z2300,Z2300⟩,Z3375,Z5141⟩,⟨⟨Z1496,(R Z6831 u68 68),Z1496,Z1496⟩,⟨(R u49 Z2707 49),Z7845,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635,(R (R Z5484 u48 48) u112 112)⟩⟩,⟨⟨⟨Z472,(R (R Z5974 u68 68) u88 88),Z472,Z472⟩,⟨Z1897,(R (R Z7068 u74 74) u88 88),Z1897,Z1897⟩,(R (R Z3017 u90 90) u114 114),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u79 Z752 79),(R Z6378 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2147,(R (R Z7424 u92 92) u98 98),Z2147,Z2147⟩,Z3224,(R Z4954 u76 76)⟩,⟨⟨Z1259,(R (R Z6729 u68 68) u70 70),Z1259,Z1259⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7642 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3436,(R (R (R Z5323 u48 48) u86 86) u112 112)⟩,⟨⟨Z1515,(R Z6864 u68 68),Z1515,Z1515⟩,(R Z2777 u38 38),Z3703,(R (R (R Z5538 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5647 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6939 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2852 127),Z3816⟩,⟨⟨Z588,(R Z6058 u70 70),Z588,Z588⟩,⟨Z2009,(R (R (R Z7108 u74 74) u92 92) u98 98),Z2009,Z2009⟩,(R Z3097 u52 52),(R Z4815 u90 90)⟩,⟨⟨(R Z941 u20 20),Z6507,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2211,(R (R Z7504 u88 88) u92 92),Z2211,Z2211⟩,(R u127 Z3252 127),(R (R (R Z5008 u48 48) u76 76) u112 112)⟩,⟨⟨Z1343,(R Z6788 u68 68),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z7680 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3538,(R Z5370 u86 86)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5748 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6973 u70 70) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2912,Z3864⟩,⟨⟨Z691,(R (R Z6131 u74 74) u98 98),Z691,Z691⟩,⟨(R u102 Z2060 102),(R (R Z7131 u74 74) u98 98),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u127 Z3163 127),Z4886⟩,⟨⟨Z1090,Z6603,Z1090,Z1090⟩,⟨(R u36 Z2250 36),(R (R Z7527 u88 88) u98 98),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3292 127),(R Z5076 u86 86)⟩,⟨⟨Z1413,(R Z6817 u68 68),Z1413,Z1413⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7749 u98 98),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3593,(R (R (R Z5427 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z377,(R (R Z5857 u48 48) u112 112),Z377,Z377⟩,⟨(R u36 Z1825 36),(R Z7007 u70 70),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2981,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z737 15),(R Z6304 u92 92),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7169 u74 74),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3212,(R Z4920 u76 76)⟩,⟨⟨Z1190,Z6683,Z1190,Z1190⟩,⟨Z2327,(R Z7563 u88 88),Z2327,Z2327⟩,Z3393,(R (R Z5168 u48 48) u112 112)⟩,⟨⟨Z1501,(R Z6835 u68 68),Z1501,Z1501⟩,(R u113 Z2732 113),Z3642,(R (R Z5499 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R Z5985 u68 68),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1911,(R Z7081 u74 74),Z1911,Z1911⟩,(R u127 Z3045 127),(R Z4786 u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z6404 u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2151,(R Z7434 u98 98),Z2151,Z2151⟩,Z3228,(R Z4964 u76 76)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z6738 u68 68) u74 74) u98 98),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2381,(R (R Z7646 u92 92) u98 98),Z2381,Z2381⟩,Z3452,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨Z1519,(R Z6876 u68 68),Z1519,Z1519⟩,(R u102 Z2782 102),Z3726,(R (R (R Z5568 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R Z5689 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1606,(R (R (R Z6947 u70 70) u88 88) u92 92),Z1606,Z1606⟩,(R Z2880 u52 52),Z3829⟩,⟨⟨(R u15 Z622 15),(R Z6075 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2022,(R (R Z7112 u74 74) u92 92),Z2022,Z2022⟩,(R u116 Z3108 116),Z4827⟩,⟨⟨Z1048,(R Z6543 u98 98),Z1048,Z1048⟩,⟨Z2218,(R (R Z7508 u88 88) u92 92),Z2218,Z2218⟩,(R u127 Z3258 127),(R Z5037 u76 76)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R (R Z6795 u68 68) u88 88),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2524 49),(R Z7690 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3553,(R Z5400 u86 86)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z5824 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1765,(R (R Z6982 u70 70) u98 98),Z1765,Z1765⟩,(R u113 Z2943 113),Z3875⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z6151 u74 74),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z2104,(R (R Z7136 u74 74) u98 98),Z2104,Z2104⟩,Z3177,(R (R Z4898 u48 48) u112 112)⟩,⟨⟨Z1100,Z6623,Z1100,Z1100⟩,⟨(R u36 Z2257 36),(R Z7534 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u127 Z3299 127),Z5099⟩,⟨⟨Z1470,(R (R Z6821 u68 68) u92 92),Z1470,Z1470⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z7759 u98 98),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3614,(R (R Z5439 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z5864 u48 48) u112 112),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u36 Z1833 36),(R Z7021 u70 70),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2992,(R Z4748 u76 76)⟩,⟨⟨(R u79 Z744 79),Z6323,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2138,(R (R (R Z7333 u83 83) u92 92) u98 98),Z2138,Z2138⟩,Z3216,(R (R Z4941 u76 76) u86 86)⟩,⟨⟨Z1197,(R (R (R Z6713 u68 68) u70 70) u74 74),Z1197,Z1197⟩,⟨Z2344,Z7587,Z2344,Z2344⟩,Z3399,(R (R Z5179 u48 48) u112 112)⟩,⟨⟨Z1507,(R (R Z6841 u68 68) u98 98),Z1507,Z1507⟩,(R u113 Z2743 113),Z3665,Z5506⟩⟩,⟨⟨⟨Z512,(R Z6003 u68 68),Z512,Z512⟩,⟨(R u102 Z1958 102),(R (R (R Z7085 u74 74) u88 88) u98 98),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3056 127),(R (R (R Z4795 u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z761 15),(R (R Z6454 u92 92) u98 98),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2155,Z7442,Z2155,Z2155⟩,(R u63 Z3235 63),(R (R Z4968 u76 76) u90 90)⟩,⟨⟨Z1291,(R (R Z6744 u68 68) u74 74),Z1291,Z1291⟩,⟨(R u102 Z2391 102),(R (R Z7651 u92 92) u98 98),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3460,(R (R Z5337 u86 86) u90 90)⟩,⟨⟨Z1536,(R (R Z6890 u70 70) u74 74),Z1536,Z1536⟩,Z2806,Z3741,(R (R (R Z5581 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R Z5728 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1629,(R (R Z6954 u70 70) u88 88),Z1629,Z1629⟩,(R Z2884 u52 52),Z3847⟩,⟨⟨(R u79 Z660 79),(R Z6095 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2028,(R (R Z7117 u74 74) u92 92),Z2028,Z2028⟩,(R Z3120 u92 92),(R (R Z4845 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z6562 u98 98),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z2236,(R Z7517 u88 88),Z2236,Z2236⟩,(R u127 Z3263 127),(R (R (R Z5043 u48 48) u76 76) u112 112)⟩,⟨⟨Z1397,(R (R Z6801 u68 68) u88 88),Z1397,Z1397⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7700,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3566,(R (R (R Z5408 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z356,(R (R Z5834 u48 48) u112 112),Z356,Z356⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6990 u70 70),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u113 Z2953 113),Z3881⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6238 u83 83) u88 88),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z2109,(R Z7144 u74 74),Z2109,Z2109⟩,Z3195,Z4902⟩,⟨⟨Z1171,Z6636,Z1171,Z1171⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7547 u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3353,(R (R Z5123 u48 48) u112 112)⟩,⟨⟨Z1481,(R (R Z6827 u68 68) u92 92),Z1481,Z1481⟩,⟨Z2700,Z7777,Z2700,Z2700⟩,Z3618,Z5451⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5915 u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1892 u38 38),(R Z7029 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3012 u114 114),(R Z4754 u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z6358 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2143,(R Z7400 u88 88),Z2143,Z2143⟩,Z3220,(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R Z1205 u20 20),(R (R Z6720 u68 68) u70 70),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2354,(R (R Z7633 u92 92) u98 98),Z2354,Z2354⟩,Z3420,(R (R Z5313 u86 86) u90 90)⟩,⟨⟨Z1511,(R (R Z6847 u68 68) u98 98),Z1511,Z1511⟩,Z2753,Z3683,(R Z5518 u90 90)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z6023 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 (R (R Z1973 u70 70) u98 98) 102),(R (R Z7090 u74 74) u88 88),(R u102 (R (R Z1973 u70 70) u98 98) 102),(R u102 (R (R Z1973 u70 70) u98 98) 102)⟩,(R u127 Z3063 127),Z4800⟩,⟨⟨(R u79 Z786 79),(R Z6467 u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2168,(R Z7494 u88 88),Z2168,Z2168⟩,(R u63 Z3241 63),(R (R Z4978 u76 76) u90 90)⟩,⟨⟨Z1298,(R (R Z6768 u68 68) u83 83),Z1298,Z1298⟩,⟨(R Z2397 u112 112),(R Z7658 u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3498,(R Z5345 u86 86)⟩,⟨⟨(R Z1549 u90 90),(R (R Z6895 u70 70) u74 74),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z2834 127),Z3746,Z5601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5634 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6935 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2847 127),Z3810⟩,⟨⟨Z585,(R Z6043 u70 70),Z585,Z585⟩,⟨Z2002,(R Z7096 u74 74),Z2002,Z2002⟩,Z3094,Z4811⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6494 u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7501 u88 88) u92 92),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,(R u127 Z3249 127),(R (R (R Z4998 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1309 u18 18),(R (R Z6781 u68 68) u92 92),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7672 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3527,(R (R (R Z5359 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z5739 u48 48) u112 112),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R Z1656 u88 88),(R Z6970 u70 70),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u116 Z2897 116),Z3861⟩,⟨⟨Z688,(R (R Z6123 u74 74) u92 92),Z688,Z688⟩,⟨Z2040,(R Z7123 u74 74),Z2040,Z2040⟩,(R u127 Z3153 127),Z4857⟩,⟨⟨Z1084,Z6587,Z1084,Z1084⟩,⟨Z2242,(R (R Z7524 u88 88) u98 98),Z2242,Z2242⟩,(R u63 Z3271 63),(R Z5054 u76 76)⟩,⟨⟨Z1406,(R (R Z6808 u68 68) u98 98),Z1406,Z1406⟩,⟨(R u49 Z2610 49),(R Z7734 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3581,(R Z5418 u90 90)⟩⟩,⟨⟨⟨Z370,(R (R Z5848 u48 48) u112 112),Z370,Z370⟩,⟨(R u36 Z1820 36),(R (R Z7000 u70 70) u98 98),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2965,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R u15 Z732 15),(R Z6290 u83 83),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2130 u97 97),(R Z7163 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3209,(R (R (R Z4917 u48 48) u76 76) u112 112)⟩,⟨⟨Z1184,Z6659,Z1184,Z1184⟩,⟨Z2318,(R Z7557 u88 88),Z2318,Z2318⟩,Z3378,(R (R Z5144 u48 48) u112 112)⟩,⟨⟨Z1497,(R Z6832 u68 68),Z1497,Z1497⟩,(R u49 Z2719 49),Z3637,(R (R Z5490 u48 48) u112 112)⟩⟩,⟨⟨⟨Z475,(R (R Z5981 u68 68) u92 92),Z475,Z475⟩,⟨(R u102 Z1899 102),(R (R Z7070 u74 74) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3024 63),Z4765⟩,⟨⟨(R u79 Z753 79),(R Z6394 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2148,(R Z7429 u92 92),Z2148,Z2148⟩,Z3225,(R Z4955 u76 76)⟩,⟨⟨Z1260,(R (R (R Z6734 u68 68) u74 74) u88 88),Z1260,Z1260⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z7643 u92 92) u98 98),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3437,(R Z5324 u86 86)⟩,⟨⟨Z1516,(R Z6869 u68 68),Z1516,Z1516⟩,(R Z2778 u38 38),Z3716,(R Z5539 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5650,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6941 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2855,Z3817⟩,⟨⟨Z590,(R (R Z6062 u70 70) u98 98),Z590,Z590⟩,⟨Z2010,(R (R Z7109 u74 74) u92 92),Z2010,Z2010⟩,(R u116 Z3099 116),(R Z4819 u90 90)⟩,⟨⟨Z1023,Z6519,Z1023,Z1023⟩,⟨Z2212,(R (R Z7505 u88 88) u92 92),Z2212,Z2212⟩,(R u127 Z3253 127),(R Z5009 u76 76)⟩,⟨⟨Z1364,(R Z6791 u68 68),Z1364,Z1364⟩,⟨(R u49 Z2514 49),(R Z7684 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3545,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5749 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6975 u70 70) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2920 49),Z3866⟩,⟨⟨Z692,(R Z6139 u74 74),Z692,Z692⟩,⟨(R u102 Z2072 102),(R (R Z7132 u74 74) u98 98),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3164 127),Z4888⟩,⟨⟨Z1091,Z6607,Z1091,Z1091⟩,⟨(R u36 Z2251 36),(R (R Z7529 u88 88) u98 98),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3294 127),(R Z5081 u86 86)⟩,⟨⟨(R Z1418 u20 20),(R (R Z6818 u68 68) u92 92),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2632 113),(R Z7754 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3594,(R Z5428 u90 90)⟩⟩,⟨⟨⟨Z378,(R (R Z5858 u48 48) u112 112),Z378,Z378⟩,⟨(R u36 Z1827 36),(R Z7016 u70 70),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2984,(R Z4740 u76 76)⟩,⟨⟨(R u15 Z741 15),Z6306,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z7310 u83 83) u88 88) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3213,(R (R Z4937 u76 76) u86 86)⟩,⟨⟨Z1191,Z6695,Z1191,Z1191⟩,⟨Z2338,(R Z7566 u88 88),Z2338,Z2338⟩,Z3394,(R (R Z5174 u48 48) u112 112)⟩,⟨⟨Z1502,(R Z6837 u68 68),Z1502,Z1502⟩,(R u113 Z2733 113),Z3647,(R (R Z5503 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z483 u2 2),(R (R Z5991 u68 68) u98 98),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7082 u74 74) u88 88),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u127 Z3049 127),(R Z4787 u86 86)⟩,⟨⟨Z758,Z6423,Z758,Z758⟩,⟨Z2152,Z7435,Z2152,Z2152⟩,Z3229,(R Z4965 u76 76)⟩,⟨⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R Z6739 u68 68) u74 74),(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,⟨(R u102 Z2382 102),(R (R Z7647 u92 92) u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3454,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨Z1520,(R Z6883 u68 68),Z1520,Z1520⟩,(R u102 Z2787 102),Z3729,(R Z5569 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R Z5694 u48 48) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1617,(R (R Z6948 u70 70) u88 88),Z1617,Z1617⟩,(R Z2881 u52 52),Z3830⟩,⟨⟨(R u15 Z634 15),(R Z6079 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2024,(R (R Z7113 u74 74) u92 92),Z2024,Z2024⟩,Z3109,(R (R Z4834 u48 48) u112 112)⟩,⟨⟨Z1064,(R Z6547 u98 98),Z1064,Z1064⟩,⟨Z2223,(R (R Z7510 u88 88) u92 92),Z2223,Z2223⟩,(R u127 Z3259 127),(R (R (R Z5038 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1390 u92 92),(R (R (R Z6796 u68 68) u88 88) u98 98),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2530 113),(R Z7692 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3561,(R Z5401 u86 86)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z5828 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u36 Z1770 36),(R Z6983 u70 70),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u113 Z2946 113),Z3877⟩,⟨⟨(R Z720 u74 74),(R Z6155 u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z2105,(R Z7140 u74 74),Z2105,Z2105⟩,Z3182,(R (R Z4899 u48 48) u112 112)⟩,⟨⟨Z1129,Z6627,Z1129,Z1129⟩,⟨(R u36 Z2262 36),(R Z7537 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3317,(R Z5104 u90 90)⟩,⟨⟨Z1471,(R (R Z6822 u68 68) u92 92),Z1471,Z1471⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z7761 u98 98),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3615,Z5440⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z5865 u48 48) u112 112),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R u36 Z1836 36),(R Z7022 u70 70),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2994,(R Z4749 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z6350 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2139,(R (R Z7338 u83 83) u92 92),Z2139,Z2139⟩,Z3217,(R (R Z4944 u76 76) u86 86)⟩,⟨⟨Z1198,(R (R Z6716 u68 68) u70 70),Z1198,Z1198⟩,⟨Z2345,(R Z7596 u98 98),Z2345,Z2345⟩,Z3412,(R (R Z5183 u48 48) u112 112)⟩,⟨⟨Z1508,(R (R Z6842 u68 68) u98 98),Z1508,Z1508⟩,(R u113 Z2744 113),Z3666,Z5507⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z6004 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1964 102),(R (R Z7086 u74 74) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u127 Z3057 127),(R Z4796 u86 86)⟩,⟨⟨(R u15 Z763 15),(R (R Z6456 u92 92) u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2156,(R (R Z7489 u88 88) u92 92),Z2156,Z2156⟩,(R u63 Z3236 63),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112)⟩,⟨⟨Z1292,(R (R Z6746 u68 68) u74 74),Z1292,Z1292⟩,⟨(R u102 Z2392 102),(R Z7653 u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3463,(R (R Z5339 u86 86) u90 90)⟩,⟨⟨Z1542,(R (R (R Z6891 u70 70) u74 74) u98 98),Z1542,Z1542⟩,(R u63 Z2814 63),Z3742,(R (R (R Z5582 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z5734 u48 48) u112 112),Z261,Z261⟩,⟨Z1630,(R (R Z6955 u70 70) u88 88),Z1630,Z1630⟩,(R Z2885 u52 52),Z3848⟩,⟨⟨Z671,(R Z6099 u70 70),Z671,Z671⟩,⟨Z2029,(R (R Z7118 u74 74) u98 98),Z2029,Z2029⟩,(R u63 Z3128 63),Z4846⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z6563 u98 98),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨Z2237,(R Z7518 u88 88),Z2237,Z2237⟩,(R u63 Z3265 63),(R (R (R Z5047 u48 48) u76 76) u112 112)⟩,⟨⟨Z1398,(R (R Z6804 u68 68) u88 88),Z1398,Z1398⟩,⟨(R u49 Z2546 49),Z7703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3572,(R (R (R Z5412 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z359,Z5838,Z359,Z359⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R Z6994 u70 70) u98 98),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R u113 Z2955 113),Z3882⟩,⟨⟨(R u15 Z726 15),(R Z6242 u83 83),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,(R Z7154 u74 74),Z2110,Z2110⟩,Z3197,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R (R Z1176 u83 83) u88 88),Z6639,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7551 u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3359,Z5127⟩,⟨⟨Z1482,(R (R Z6828 u68 68) u92 92),Z1482,Z1482⟩,⟨(R u49 Z2701 49),Z7787,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3619,(R (R Z5460 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5939,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1893 u38 38),(R (R (R Z7056 u74 74) u83 83) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3013 u90 90) u114 114),Z4756⟩,⟨⟨(R u79 Z749 79),(R (R Z6362 u88 88) u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2144,(R (R Z7401 u88 88) u98 98),Z2144,Z2144⟩,Z3221,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨Z1235,(R (R Z6724 u68 68) u70 70),Z1235,Z1235⟩,⟨Z2355,(R Z7634 u92 92),Z2355,Z2355⟩,Z3432,(R Z5314 u86 86)⟩,⟨⟨Z1512,(R Z6849 u68 68),Z1512,Z1512⟩,Z2768,Z3686,(R Z5519 u90 90)⟩⟩,⟨⟨⟨Z577,(R Z6027 u68 68),Z577,Z577⟩,⟨(R u102 (R (R Z1975 u70 70) u98 98) 102),(R (R Z7091 u74 74) u88 88),(R u102 (R (R Z1975 u70 70) u98 98) 102),(R u102 (R (R Z1975 u70 70) u98 98) 102)⟩,Z3071,Z4801⟩,⟨⟨(R u79 Z787 79),(R Z6474 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2174,(R Z7495 u88 88),Z2174,Z2174⟩,(R u63 Z3242 63),(R Z4980 u76 76)⟩,⟨⟨Z1300,(R (R (R Z6769 u68 68) u83 83) u98 98),Z1300,Z1300⟩,⟨Z2401,(R Z7659 u92 92),Z2401,Z2401⟩,Z3501,(R (R (R Z5348 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z1550 u86 86),(R (R Z6896 u70 70) u74 74),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u127 Z2837 127),Z3756,(R (R Z5604 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5639 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6936 u70 70) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2849 127),Z3813⟩,⟨⟨Z586,(R (R Z6046 u70 70) u88 88),Z586,Z586⟩,⟨Z2004,(R Z7106 u74 74),Z2004,Z2004⟩,(R Z3095 u52 52),Z4812⟩,⟨⟨Z937,(R Z6495 u98 98),Z937,Z937⟩,⟨Z2189,(R (R (R Z7502 u88 88) u92 92) u98 98),Z2189,Z2189⟩,(R u127 Z3250 127),(R Z4999 u76 76)⟩,⟨⟨(R Z1310 u18 18),(R Z6782 u68 68),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7677 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3531,(R Z5366 u86 86)⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u38 38),(R (R Z5743 u48 48) u112 112),(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6971 u70 70) u92 92),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u116 Z2902 116),Z3862⟩,⟨⟨Z689,(R (R Z6124 u74 74) u92 92),Z689,Z689⟩,⟨(R u36 Z2049 36),(R Z7127 u74 74),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u127 Z3154 127),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨Z1085,Z6595,Z1085,Z1085⟩,⟨(R u36 Z2244 36),(R (R Z7525 u88 88) u98 98),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u63 Z3273 63),(R Z5055 u76 76)⟩,⟨⟨Z1407,(R Z6813 u68 68),Z1407,Z1407⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7736 u98 98),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3589,(R Z5420 u90 90)⟩⟩,⟨⟨⟨Z372,(R (R Z5849 u48 48) u112 112),Z372,Z372⟩,⟨(R u36 Z1822 36),(R Z7002 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2977,(R Z4736 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z6294 u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7165 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3210,(R Z4918 u76 76)⟩,⟨⟨Z1185,Z6667,Z1185,Z1185⟩,⟨Z2319,(R Z7559 u88 88),Z2319,Z2319⟩,Z3380,Z5146⟩,⟨⟨Z1499,(R Z6833 u68 68),Z1499,Z1499⟩,(R u113 Z2727 113),Z3639,Z5492⟩⟩,⟨⟨⟨Z478,(R (R Z5982 u68 68) u92 92),Z478,Z478⟩,⟨(R u102 Z1900 102),(R Z7071 u74 74),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3025 63),(R Z4784 u86 86)⟩,⟨⟨(R u79 Z754 79),(R Z6398 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2149,(R Z7430 u92 92),Z2149,Z2149⟩,Z3226,(R (R (R Z4962 u48 48) u76 76) u112 112)⟩,⟨⟨Z1274,(R (R (R Z6736 u68 68) u74 74) u92 92),Z1274,Z1274⟩,⟨(R u102 Z2379 102),(R (R Z7644 u92 92) u98 98),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3439,(R Z5325 u86 86)⟩,⟨⟨Z1517,(R Z6873 u68 68),Z1517,Z1517⟩,(R Z2779 u38 38),Z3719,(R Z5540 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),(R (R Z5659 u48 48) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6944 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2859,Z3823⟩,⟨⟨Z591,(R (R Z6063 u70 70) u98 98),Z591,Z591⟩,⟨Z2015,(R (R Z7110 u74 74) u92 92),Z2015,Z2015⟩,Z3100,(R (R (R Z4822 u48 48) u90 90) u112 112)⟩,⟨⟨Z1025,(R Z6535 u98 98),Z1025,Z1025⟩,⟨Z2214,(R (R Z7506 u88 88) u92 92),Z2214,Z2214⟩,(R u127 Z3254 127),(R Z5010 u76 76)⟩,⟨⟨Z1366,(R (R Z6793 u68 68) u88 88),Z1366,Z1366⟩,⟨(R u49 Z2515 49),(R Z7687 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3546,(R (R (R Z5393 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z5750,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6977 u70 70) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2921 49),Z3868⟩,⟨⟨Z694,(R Z6143 u74 74),Z694,Z694⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7133 u74 74) u98 98),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3165 127),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨Z1092,Z6611,Z1092,Z1092⟩,⟨Z2252,(R (R Z7530 u88 88) u98 98),Z2252,Z2252⟩,(R u127 Z3295 127),(R (R (R Z5084 u48 48) u86 86) u112 112)⟩,⟨⟨Z1447,(R (R (R Z6819 u68 68) u92 92) u98 98),Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R Z7755 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595,(R Z5430 u90 90)⟩⟩,⟨⟨⟨Z379,(R (R Z5859 u48 48) u112 112),Z379,Z379⟩,⟨(R u36 Z1829 36),(R Z7018 u70 70),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2989,(R Z4744 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z6310 u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2136,(R (R Z7313 u83 83) u88 88),Z2136,Z2136⟩,Z3214,(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨Z1192,Z6699,Z1192,Z1192⟩,⟨Z2342,(R Z7567 u92 92),Z2342,Z2342⟩,Z3395,Z5175⟩,⟨⟨Z1503,(R Z6838 u68 68),Z1503,Z1503⟩,(R u113 Z2738 113),Z3654,(R (R Z5504 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R Z5995 u68 68),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u102 Z1952 102),(R (R (R Z7083 u74 74) u88 88) u92 92),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z3050 127),(R Z4788 u86 86)⟩,⟨⟨(R u15 Z759 15),Z6431,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2153,Z7437,Z2153,Z2153⟩,(R u63 Z3233 63),(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R Z6742 u68 68) u74 74),(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,⟨(R u102 Z2383 102),(R (R Z7648 u92 92) u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3456,(R (R Z5333 u86 86) u90 90)⟩,⟨⟨Z1529,(R (R (R Z6887 u70 70) u74 74) u88 88),Z1529,Z1529⟩,(R u102 Z2793 102),Z3733,(R (R (R Z5573 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z5698 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1627,(R (R (R Z6949 u70 70) u88 88) u98 98),Z1627,Z1627⟩,(R Z2882 u52 52),Z3831⟩,⟨⟨(R u79 Z647 79),(R Z6083 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2025,(R (R Z7114 u74 74) u92 92),Z2025,Z2025⟩,(R u116 Z3111 116),Z4835⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R Z6551 u98 98),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨Z2224,(R (R Z7511 u88 88) u92 92),Z2224,Z2224⟩,(R u127 Z3260 127),(R Z5040 u76 76)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),(R (R Z6797 u68 68) u88 88),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2531 113),(R Z7695 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3563,(R Z5402 u86 86)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z5832 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1791,(R Z6985 u70 70),Z1791,Z1791⟩,(R u113 Z2947 113),Z3879⟩,⟨⟨(R Z721 u70 70),(R Z6163 u74 74),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2107,(R Z7141 u74 74),Z2107,Z2107⟩,Z3188,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z1130,Z6631,Z1130,Z1130⟩,⟨(R Z2265 u48 48),(R Z7538 u88 88),(R Z2265 u48 48),(R Z2265 u48 48)⟩,Z3318,(R (R (R Z5111 u48 48) u90 90) u112 112)⟩,⟨⟨Z1478,(R (R Z6824 u68 68) u92 92),Z1478,Z1478⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z7762 u98 98),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3616,Z5441⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z5869 u48 48) u112 112),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u36 Z1840 36),(R Z7026 u70 70),(R u36 Z1840 36),(R u36 Z1840 36)⟩,Z2997,(R Z4750 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z6354 u88 88) u92 92),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2140,(R Z7398 u88 88),Z2140,Z2140⟩,Z3218,(R (R Z4945 u76 76) u86 86)⟩,⟨⟨Z1202,(R (R (R Z6717 u68 68) u70 70) u88 88),Z1202,Z1202⟩,⟨Z2347,Z7611,Z2347,Z2347⟩,Z3417,(R (R Z5187 u48 48) u112 112)⟩,⟨⟨Z1509,(R (R Z6843 u68 68) u98 98),Z1509,Z1509⟩,(R u113 Z2745 113),Z3670,(R Z5510 u90 90)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R Z6011 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R (R Z7088 u74 74) u88 88),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,(R u127 Z3061 127),(R Z4797 u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z6460 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2163,(R (R Z7491 u88 88) u98 98),Z2163,Z2163⟩,(R u63 Z3237 63),(R (R Z4976 u76 76) u90 90)⟩,⟨⟨Z1294,(R (R Z6747 u68 68) u74 74),Z1294,Z1294⟩,⟨Z2393,(R Z7655 u92 92),Z2393,Z2393⟩,Z3465,(R Z5341 u86 86)⟩,⟨⟨(R (R Z1547 u86 86) u90 90),(R (R Z6892 u70 70) u74 74),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u63 Z2815 63),Z3743,(R (R (R Z5583 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),Z5735,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1631,(R (R Z6957 u70 70) u88 88),Z1631,Z1631⟩,(R u116 Z2886 116),Z3854⟩,⟨⟨Z676,(R (R Z6106 u74 74) u83 83),Z676,Z676⟩,⟨Z2030,(R Z7119 u74 74),Z2030,Z2030⟩,(R u63 Z3140 63),Z4852⟩,⟨⟨Z1078,(R Z6567 u98 98),Z1078,Z1078⟩,⟨Z2238,(R Z7520 u88 88),Z2238,Z2238⟩,(R u63 Z3266 63),(R (R (R Z5051 u48 48) u76 76) u112 112)⟩,⟨⟨Z1400,(R (R Z6805 u68 68) u88 88),Z1400,Z1400⟩,⟨(R u49 Z2547 49),Z7714,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3574,(R (R (R Z5413 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z365,(R (R Z5839 u48 48) u112 112),Z365,Z365⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R Z6995 u70 70) u98 98),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R u113 Z2956 113),(R (R (R Z4297 u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z728 15),(R (R Z6246 u83 83) u92 92),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2112,(R Z7158 u74 74),Z2112,Z2112⟩,Z3199,(R (R Z4907 u76 76) u90 90)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),Z6647,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7552 u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3372,(R (R Z5134 u48 48) u112 112)⟩,⟨⟨Z1494,(R (R Z6829 u68 68) u98 98),Z1494,Z1494⟩,⟨(R u49 Z2705 49),Z7789,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3620,Z5461⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z5955 u68 68) u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1894 u38 38),(R (R Z7057 u74 74) u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3015 u90 90) u114 114),Z4757⟩,⟨⟨(R u79 Z750 79),(R (R Z6363 u88 88) u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2145,(R Z7409 u88 88),Z2145,Z2145⟩,Z3222,(R (R Z4952 u76 76) u90 90)⟩,⟨⟨Z1236,(R (R Z6726 u68 68) u70 70),Z1236,Z1236⟩,⟨Z2358,(R Z7638 u92 92),Z2358,Z2358⟩,Z3433,(R Z5315 u86 86)⟩,⟨⟨Z1513,(R Z6851 u68 68),Z1513,Z1513⟩,(R Z2774 u38 38),Z3697,(R (R (R Z5528 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z579,(R (R Z6031 u70 70) u74 74),Z579,Z579⟩,⟨(R u102 (R (R Z1976 u70 70) u98 98) 102),(R (R Z7093 u74 74) u88 88),(R u102 (R (R Z1976 u70 70) u98 98) 102),(R u102 (R (R Z1976 u70 70) u98 98) 102)⟩,Z3087,Z4802⟩,⟨⟨(R u79 Z792 79),(R Z6476 u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7496 u88 88),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,(R u63 Z3244 63),(R (R (R Z4987 u48 48) u76 76) u112 112)⟩,⟨⟨Z1301,(R (R Z6774 u68 68) u83 83),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7662 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3517,(R Z5349 u86 86)⟩,⟨⟨(R (R Z1551 u86 86) u90 90),(R (R Z6900 u70 70) u74 74),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u127 Z2840 127),Z3763,Z5605⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5643 u48 48) u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6937 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2850 127),Z3814⟩,⟨⟨Z587,(R (R Z6056 u70 70) u92 92),Z587,Z587⟩,⟨Z2006,(R (R Z7107 u74 74) u92 92),Z2006,Z2006⟩,(R Z3096 u52 52),(R Z4813 u90 90)⟩,⟨⟨(R Z940 u20 20),Z6503,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2205,(R (R Z7503 u88 88) u92 92),Z2205,Z2205⟩,(R u127 Z3251 127),(R Z5005 u76 76)⟩,⟨⟨(R Z1314 u18 18),(R (R Z6783 u68 68) u98 98),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7678 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3536,(R (R (R Z5369 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5747 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6972 u70 70) u92 92) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2909 u88 88),Z3863⟩,⟨⟨Z690,(R Z6127 u74 74),Z690,Z690⟩,⟨(R u102 Z2059 102),(R (R Z7128 u74 74) u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3162 127),(R (R Z4885 u48 48) u112 112)⟩,⟨⟨Z1086,Z6599,Z1086,Z1086⟩,⟨Z2246,(R (R Z7526 u88 88) u98 98),Z2246,Z2246⟩,(R u127 Z3291 127),(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z1410,(R Z6816 u68 68),Z1410,Z1410⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7739 u98 98),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3591,(R Z5424 u90 90)⟩⟩,⟨⟨⟨Z376,(R (R Z5853 u48 48) u112 112),Z376,Z376⟩,⟨(R u36 Z1823 36),(R Z7004 u70 70),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2978,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u15 Z735 15),(R Z6295 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7166 u74 74),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3211,(R Z4919 u76 76)⟩,⟨⟨Z1186,Z6675,Z1186,Z1186⟩,⟨Z2326,(R Z7560 u88 88),Z2326,Z2326⟩,Z3392,Z5147⟩,⟨⟨Z1500,(R Z6834 u68 68),Z1500,Z1500⟩,(R u113 Z2731 113),Z3641,(R (R Z5495 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z480 u2 2),(R (R Z5984 u68 68) u92 92),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u102 Z1905 102),(R Z7077 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3037 63),(R (R Z4785 u86 86) u90 90)⟩,⟨⟨(R u79 Z755 79),(R Z6399 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2150,(R Z7433 u92 92),Z2150,Z2150⟩,Z3227,(R Z4963 u76 76)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z6737 u68 68) u74 74),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨Z2380,(R (R Z7645 u92 92) u98 98),Z2380,Z2380⟩,Z3451,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨Z1518,(R Z6874 u68 68),Z1518,Z1518⟩,Z2781,Z3724,(R (R (R Z5562 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u20 20),Z5662,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6946 u70 70) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2875,Z3826⟩,⟨⟨(R u15 Z621 15),(R Z6071 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2016,(R (R Z7111 u74 74) u92 92),Z2016,Z2016⟩,(R u116 Z3105 116),(R Z4823 u90 90)⟩,⟨⟨Z1046,(R Z6539 u98 98),Z1046,Z1046⟩,⟨Z2217,(R (R Z7507 u88 88) u92 92),Z2217,Z2217⟩,(R u127 Z3257 127),(R (R (R Z5032 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z6794 u68 68) u88 88) u92 92),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2518 49),(R Z7688 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3547,(R (R (R Z5399 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5819 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z6980 u70 70) u92 92),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u113 Z2940 113),Z3873⟩,⟨⟨Z695,(R Z6147 u74 74),Z695,Z695⟩,⟨Z2084,(R (R Z7135 u74 74) u98 98),Z2084,Z2084⟩,(R u127 Z3166 127),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨Z1096,Z6615,Z1096,Z1096⟩,⟨(R u36 Z2256 36),(R Z7532 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3297 127),(R (R Z5098 u48 48) u112 112)⟩,⟨⟨Z1452,(R (R Z6820 u68 68) u92 92),Z1452,Z1452⟩,⟨(R u116 Z2678 116),(R Z7758 u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3613,Z5432⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R Z5863 u48 48) u112 112),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R u36 Z1831 36),(R Z7020 u70 70),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2990,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z743 79),(R Z6311 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2137,(R Z7331 u83 83),Z2137,Z2137⟩,Z3215,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z1196,Z6711,Z1196,Z1196⟩,⟨Z2343,(R Z7577 u92 92),Z2343,Z2343⟩,Z3397,Z5177⟩,⟨⟨Z1506,(R (R Z6839 u68 68) u98 98),Z1506,Z1506⟩,(R u113 Z2739 113),Z3661,(R (R Z5505 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z485 u2 2),(R Z5999 u68 68),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u102 Z1953 102),(R (R Z7084 u74 74) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z3051 127),(R Z4792 u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6452 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2154,Z7439,Z2154,Z2154⟩,(R u63 Z3234 63),(R (R Z4967 u76 76) u90 90)⟩,⟨⟨(R (R Z1287 u73 73) u81 81),(R (R Z6743 u68 68) u74 74),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨Z2384,(R (R Z7650 u92 92) u98 98),Z2384,Z2384⟩,Z3458,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112)⟩,⟨⟨Z1530,(R (R (R Z6889 u70 70) u74 74) u92 92),Z1530,Z1530⟩,(R (R Z2801 u86 86) u114 114),Z3735,(R (R (R Z5577 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z5702 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1628,(R (R Z6950 u70 70) u88 88),Z1628,Z1628⟩,Z2883,Z3832⟩,⟨⟨(R u79 Z648 79),(R Z6087 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2027,(R (R Z7116 u74 74) u92 92),Z2027,Z2027⟩,(R u116 Z3114 116),Z4836⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6555 u98 98),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2229,(R Z7515 u88 88),Z2229,Z2229⟩,(R u127 Z3261 127),(R Z5041 u76 76)⟩,⟨⟨Z1395,(R (R Z6799 u68 68) u88 88),Z1395,Z1395⟩,⟨(R u113 Z2534 113),Z7698,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3564,(R (R (R Z5404 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z353,(R (R Z5833 u48 48) u112 112),Z353,Z353⟩,⟨Z1808,(R Z6987 u70 70),Z1808,Z1808⟩,(R u113 Z2952 113),Z3880⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z6166 u74 74),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z2108,(R Z7143 u74 74),Z2108,Z2108⟩,Z3194,Z4901⟩,⟨⟨Z1153,Z6635,Z1153,Z1153⟩,⟨Z2271,(R Z7546 u88 88),Z2271,Z2271⟩,Z3324,(R Z5112 u90 90)⟩,⟨⟨Z1480,(R (R Z6825 u68 68) u92 92),Z1480,Z1480⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z7765 u98 98),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3617,(R (R Z5450 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z5870 u48 48) u112 112),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1871,(R Z7027 u70 70),Z1871,Z1871⟩,Z3003,Z4753⟩,⟨⟨(R u79 Z747 79),(R (R Z6356 u88 88) u92 92),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2142,(R (R Z7399 u88 88) u92 92),Z2142,Z2142⟩,Z3219,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112)⟩,⟨⟨(R Z1203 u20 20),(R (R (R Z6719 u68 68) u70 70) u92 92),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2348,Z7626,Z2348,Z2348⟩,Z3418,(R (R Z5189 u48 48) u112 112)⟩,⟨⟨Z1510,(R (R Z6846 u68 68) u98 98),Z1510,Z1510⟩,Z2750,Z3680,(R (R (R Z5517 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z6015 u68 68),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 (R (R Z1972 u70 70) u98 98) 102),(R (R Z7089 u74 74) u88 88),(R u102 (R (R Z1972 u70 70) u98 98) 102),(R u102 (R (R Z1972 u70 70) u98 98) 102)⟩,(R u127 Z3062 127),(R Z4799 u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z6466 u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2165,(R Z7492 u88 88),Z2165,Z2165⟩,(R u63 Z3239 63),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨Z1295,(R (R (R Z6767 u68 68) u83 83) u92 92),Z1295,Z1295⟩,⟨(R u102 Z2394 102),(R Z7656 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3467,(R Z5344 u86 86)⟩,⟨⟨(R (R Z1548 u86 86) u90 90),(R (R Z6894 u70 70) u74 74),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u63 Z2826 63),Z3745,(R (R Z5594 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u38 38),Z5736,(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6958 u70 70) u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u116 Z2891 116),Z3858⟩,⟨⟨Z679,(R (R Z6114 u74 74) u88 88),Z679,Z679⟩,⟨(R u36 Z2036 36),(R Z7120 u74 74),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3151 127),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨Z1079,Z6575,Z1079,Z1079⟩,⟨Z2240,(R Z7521 u88 88),Z2240,Z2240⟩,(R u63 Z3268 63),(R (R (R Z5052 u48 48) u76 76) u112 112)⟩,⟨⟨Z1401,(R (R Z6806 u68 68) u92 92),Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z7716,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575,(R (R (R Z5414 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z366,(R (R Z5843 u48 48) u112 112),Z366,Z366⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z6996 u70 70) u98 98),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u113 Z2958 113),(R (R (R Z4299 u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z730 15),(R (R Z6248 u83 83) u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2115,(R Z7159 u74 74),Z2115,Z2115⟩,Z3200,(R Z4908 u76 76)⟩,⟨⟨(R Z1179 u88 88),Z6651,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7555 u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3373,Z5137⟩,⟨⟨Z1495,(R Z6830 u68 68),Z1495,Z1495⟩,⟨(R u49 Z2706 49),Z7836,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632,Z5462⟩⟩,⟨⟨⟨Z471,(R (R Z5966 u68 68) u83 83),Z471,Z471⟩,⟨(R Z1896 u38 38),(R (R Z7067 u74 74) u83 83),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z3016 u90 90) u114 114),Z4761⟩,⟨⟨(R u79 Z751 79),(R Z6376 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2146,Z7422,Z2146,Z2146⟩,Z3223,(R Z4953 u76 76)⟩,⟨⟨Z1238,(R (R Z6727 u68 68) u70 70),Z1238,Z1238⟩,⟨Z2367,(R Z7641 u92 92),Z2367,Z2367⟩,Z3434,(R Z5316 u86 86)⟩,⟨⟨Z1514,(R Z6854 u68 68),Z1514,Z1514⟩,(R Z2776 u38 38),Z3701,(R Z5535 u90 90)⟩⟩,⟨⟨⟨Z580,(R (R Z6038 u70 70) u83 83),Z580,Z580⟩,⟨Z1977,(R (R Z7094 u74 74) u88 88),Z1977,Z1977⟩,(R Z3092 u52 52),(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6479 u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7499 u88 88),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R u63 Z3247 63),(R Z4988 u76 76)⟩,⟨⟨Z1304,(R (R Z6777 u68 68) u83 83),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7667 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3519,(R Z5350 u86 86)⟩,⟨⟨(R (R Z1552 u86 86) u90 90),(R (R Z6932 u70 70) u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u127 Z2841 127),Z3765,Z5606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17564 ok17564)
