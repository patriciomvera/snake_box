import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496543863466164280) (lf 6936714439023520940044) (lf 57349)) (node (lf 103914386186381) (lf 878287698908119056) (lf 9002893916859104002108) (lf 103914386186381)) (node (lf 94902964506261946789871642) (lf 963853890657894424) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 1117010363386036310) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 40133852274697) (lf 2105583) (lf 134149814779916) (lf 40133852274697)) (node (lf 1368103) (lf 95668450983982) (lf 134154512400466) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298275991627431346204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095471648) (lf 909817291058266148) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11745239183) (lf 3326245) (lf 8707745998485074772004) (lf 11745239183)) (node (lf 1053944578863022218) (lf 5756068777307456864272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 8265105211006091182126) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 1004413780731969604) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910023) (lf 3293523) (lf 7674737340853250474026) (lf 1677910023)) (node (lf 16443138213) (lf 9150512881256066826256) (lf 16443138213) (lf 16443138213)) (node (lf 123709085524113) (lf 109958679593032) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695761) (lf 7231790284410349322248) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597575) (lf 8389615723) (lf 6936741460621285212172) (lf 1597575)) (node (lf 221207) (lf 107212048302096) (lf 9003074060844199149628) (lf 221207)) (node (lf 8389107741) (lf 8043537106642709839900) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 882780300131205128) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 110512261111941) (lf 17249050873) (lf 101165002326036) (lf 110512261111941)) (node (lf 8486322021408760414342) (lf 100066497790006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 8264961092519480180776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 882796792805621798) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3326259) (lf 6936741474914936373286) (lf 79724190736521)) (node (lf 4093943821) (lf 702640714223419408) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114897932) (lf 900819986133090358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899561) (lf 1062958370959122502) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 31337759285257) (lf 3490145) (lf 9003056036550084984874) (lf 31337759285257)) (node (lf 1098981675118133396) (lf 6420169582758764707864) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 120410819158163) (lf 954876376337989708) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 8707610875103090622472) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630683653) (lf 2072701) (lf 8707691942095406694412) (lf 4630683653)) (node (lf 1318945) (lf 107212585173016) (lf 134153572876356) (lf 1318945)) (node (lf 17181409464) (lf 9297978754052024352796) (lf 17181409464) (lf 17181409464)) (node (lf 68725987057693) (lf 882782499154460684) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 5033517067) (lf 3449251) (lf 9003074038853966594068) (lf 5033517067)) (node (lf 57728185999397) (lf 10939662412) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 1116985074618302504) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 14966669354) (lf 7852597349) (lf 7852597349))) (node (node (lf 5570453523) (lf 3195205) (lf 107763280150566) (lf 5570453523)) (node (lf 385065) (lf 7600842263873569800208) (lf 385065) (lf 385065)) (node (lf 8781650092566125297806) (lf 1008906379606097974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726091) (lf 14966997074) (lf 15906726091) (lf 15906726091))) (node (node (lf 828750302635262088) (lf 3408241) (lf 8707908135768241799218) (lf 828750302635262088)) (node (lf 1107986675685277846) (lf 9150341748868272947224) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 64327672045637) (lf 119854284357708) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662549) (lf 7305793433487435923464) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617368583) (lf 139104664395965) (lf 9002893890470824935436) (lf 2617368583)) (node (lf 1843361) (lf 963877533915988008) (lf 134153707094086) (lf 1843361)) (node (lf 97926090784102505085681668) (lf 1134992876326453276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9298167940976811344028) (lf 882786897200971796) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 81000833945388945089052676) (lf 3375389) (lf 97867541135396) (lf 81000833945388945089052676)) (node (lf 828755251310133384) (lf 981902379597906006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99740291233316286277107722) (lf 6863008546213539004462) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547813) (lf 12348809272) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981044251920580612) (lf 3293515) (lf 6936804527508742930474) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 9150422809263519252496) (lf 12550856883) (lf 12550856883)) (node (lf 44535388905489) (lf 8265105217603160948794) (lf 44535388905489) (lf 44535388905489)) (node (lf 138554371817700) (lf 1044956066809110620) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14698373275) (lf 3219847) (lf 8560226100085774745656) (lf 14698373275)) (node (lf 16711622839) (lf 837753101091291160) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 1135020364117442638) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 129751499767816) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 548869) (lf 136905775456441) (lf 7674584201973245181964) (lf 548869)) (node (lf 103914386137229) (lf 878297594512916496) (lf 8560199080687033729084) (lf 103914386137229)) (node (lf 103916399583387) (lf 9298140881439586730008) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 79791760605869319544422404) (lf 2056415) (lf 9003056020057410568204) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 954870335063883822) (lf 134155183489116) (lf 88859811120685952419553314)) (node (lf 127008023060679) (lf 783718699239850024) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564941984) (lf 11006369828) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11745222791) (lf 3260711) (lf 111061680865316) (lf 11745222791)) (node (lf 352269) (lf 7379382255796850196496) (lf 352269) (lf 352269)) (node (lf 59928551710733) (lf 9150593962542034059310) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642341) (lf 13154115652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5838921751) (lf 3359067) (lf 111062083518506) (lf 5838921751)) (node (lf 16443220153) (lf 8265105194513416765456) (lf 16443220153) (lf 16443220153)) (node (lf 123159329751184) (lf 927851481917931592) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991999184976) (lf 6125057697579801018376) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1335443) (lf 8255266907) (lf 8707628891700623392780) (lf 1335443)) (node (lf 86441664369572614215221262) (lf 878287699444989976) (lf 7674755369545411149892) (lf 86441664369572614215221262)) (node (lf 12685107357) (lf 9297915703657241051164) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057755) (lf 1044909887320743944) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 110512261243017) (lf 2105593) (lf 8560136008302017871892) (lf 110512261243017)) (node (lf 22542605918217) (lf 109964249628744) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 8264979106917989695528) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 1004418176765280294) (lf 1990887) (lf 1990887))) (node (node (lf 114908697043081) (lf 3506487) (lf 6936804525309719674918) (lf 114908697043081)) (node (lf 11068532865973654683660) (lf 6862945479326081286160) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 100949364644900102929465358) (lf 9298059833138968330294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129425576) (lf 1004418179181199434) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10330428900450345598984) (lf 3195235) (lf 8560118010396182773810) (lf 10330428900450345598984)) (node (lf 31339772796951) (lf 8043483061248158040088) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929206034056162730178) (lf 113257214492748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306159701) (lf 8560054936911655288840) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074084997) (lf 68727329366077) (lf 7674692288364302270476) (lf 11074084997)) (node (lf 2214797329) (lf 878301993364799516) (lf 9003056050843736145988) (lf 2214797329)) (node (lf 1597507) (lf 9297996768450533867548) (lf 1597507) (lf 1597507)) (node (lf 105181121531399715726983244) (lf 945832893937762316) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 13624254603) (lf 3293449) (lf 7674593222366639472676) (lf 13624254603)) (node (lf 7046766601) (lf 138551552344140) (lf 7046766601) (lf 7046766601)) (node (lf 936859236700815496) (lf 9150512894450206359592) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161191059) (lf 3342661) (lf 114360350015526) (lf 14161191059)) (node (lf 7583686673) (lf 783705507516235792) (lf 7583686673) (lf 7583686673)) (node (lf 44535523156041) (lf 1135007169977909302) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250187) (lf 1062964968028889170) (lf 16846250187) (lf 16846250187))) (node (node (lf 3959660571) (lf 3506545) (lf 7305793459875714990136) (lf 3959660571)) (node (lf 31339772715033) (lf 783709903146827800) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510330785989) (lf 1117015860944044108) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 8560172030501967134728) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9597689991) (lf 9445872513900345000124) (lf 7674755338759085572108) (lf 9597689991)) (node (lf 417827) (lf 1008898681950724136) (lf 115462277578826) (lf 417827)) (node (lf 117111478853765) (lf 954848890426392604) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 945837291984273428) (lf 794719) (lf 794719))) (node (node (lf 702640716170477700) (lf 3490077) (lf 8707691955289546227748) (lf 702640716170477700)) (node (lf 1044936279962452104) (lf 1135024766928781398) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 129206509461643) (lf 9150404811357684154414) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449944167) (lf 1004410481660166204) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235091) (lf 3440975) (lf 8560118005998136262698) (lf 117108257235091)) (node (lf 16308986035) (lf 8265042144118633463824) (lf 16308986035) (lf 16308986035)) (node (lf 62128917192777) (lf 9150566947541339553850) (lf 62128917192777) (lf 62128917192777)) (node (lf 16913375460) (lf 1062977062656868447) (lf 16913375460) (lf 16913375460))) (node (node (lf 51129505521685) (lf 3416479) (lf 127555697705016) (lf 51129505521685)) (node (lf 12416524441) (lf 900803495874592792) (lf 12416524441) (lf 12416524441)) (node (lf 12617996332616565440534) (lf 981901274516242516) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 9003074032256896827400) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 1153058410315284712) (lf 9002749775282748817420) (lf 1106053)) (node (lf 6936696433977169445004) (lf 89619861962768) (lf 115461338054716) (lf 6936696433977169445004)) (node (lf 1126003273486450858) (lf 1134990677303492632) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003542139083) (lf 1135030259722092640) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 110510650499207) (lf 1153058960071049438) (lf 6936714443421567451156) (lf 110510650499207)) (node (lf 96218610196615) (lf 1008913530592428078) (lf 8707908158857985982556) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 8264925063722461151272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942181) (lf 1004423674189283364) (lf 942181) (lf 942181))) (node (node (lf 1140973581) (lf 3178801) (lf 8707800041680603316260) (lf 1140973581)) (node (lf 7315218469) (lf 9150269686876188377104) (lf 7315218469) (lf 7315218469)) (node (lf 59929625501773) (lf 9298276001523035996206) (lf 59929625501773) (lf 59929625501773)) (node (lf 108807751488355205487820872) (lf 1044942872669577284) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14429659287) (lf 3195229) (lf 8707800044979138199594) (lf 14429659287)) (node (lf 12684927125) (lf 981863891120898064) (lf 12684927125) (lf 12684927125)) (node (lf 102158438020456222141603906) (lf 8265105225299742343240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 7231862342004387381256) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 872488965) (lf 16980599019) (lf 8707664920497642422284) (lf 872488965)) (node (lf 1826977) (lf 783715955561054232) (lf 114362363281476) (lf 1826977)) (node (lf 16980091037) (lf 8264925057125391384604) (lf 16980091037) (lf 16980091037)) (node (lf 51133398294557) (lf 666609717040283660) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 114359142055956) (lf 7379454317793297612932)) (node (lf 7046766631) (lf 109964249923656) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077023240) (lf 900812289551695912) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315))) (node (node (lf 936828446616682632) (lf 3359035) (lf 8560118003799113007142) (lf 936828446616682632)) (node (lf 131403384971431) (lf 8264898028930557345808) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967751) (lf 1135007169977614390) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117020815994978472) (lf 1004423676739420234) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520954912905) (lf 3178857) (lf 107764085456946) (lf 88520954912905)) (node (lf 93696104730989123407757334) (lf 9297861658262689251352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056095482002) (lf 981901273039798348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 101164197019656) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 13221601413) (lf 114852675792889672121417788) (lf 8707709956493916209164) (lf 13221601413)) (node (lf 10805813393) (lf 878297596123529256) (lf 7748569368537659473990) (lf 10805813393)) (node (lf 680003) (lf 900805694897848348) (lf 680003) (lf 680003)) (node (lf 139103053766869) (lf 990868890211549196) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 13624369291) (lf 3178773) (lf 6789167521225479897124) (lf 13624369291)) (node (lf 128104447402149) (lf 113262784806990) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249731208) (lf 8265123222106065813544) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906709733) (lf 1004418177570586674) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161240211) (lf 3260743) (lf 129753513033766) (lf 14161240211)) (node (lf 7583637521) (lf 7379517363785671557136) (lf 7583637521) (lf 7583637521)) (node (lf 53331750412361) (lf 900822187572265018) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 14967079004) (lf 1941613) (lf 1941613))) (node (node (lf 10537361555) (lf 3309941) (lf 8707746009480191049784) (lf 10537361555)) (node (lf 1405154423445192728) (lf 9297942723055982067736) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 117112149942421) (lf 1135043453861691468) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 8560181037701221892104) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11208351879) (lf 1007735) (lf 9002920912068589207564) (lf 11208351879)) (node (lf 1466531) (lf 92366493474856) (lf 8707854105766852788298) (lf 1466531)) (node (lf 8412670170696942895236) (lf 9298122869240100470812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843423) (lf 1044916484390510612) (lf 1843423) (lf 1843423))) (node (node (lf 85771571798148) (lf 3440927) (lf 7453331372673524531236) (lf 85771571798148)) (node (lf 3959775243) (lf 1117012567442522202) (lf 3959775243) (lf 3959775243)) (node (lf 1053955576127045770) (lf 8265042160611307880494) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040927463) (lf 12617244732) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268876933) (lf 3244369) (lf 103365502009386) (lf 10268876933)) (node (lf 12685090995) (lf 954842291477512208) (lf 12685090995) (lf 12685090995)) (node (lf 101553901350691461298487368) (lf 1116994970223247418) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7449731119) (lf 6272523563778688778248) (lf 7449731119) (lf 7449731119))) (node (node (lf 51131384569877) (lf 3359103) (lf 8707908139066776682552) (lf 51131384569877)) (node (lf 16711622825) (lf 981868287690899480) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 9298167936022699835476) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 1153058410315186360) (lf 91268860657676) (lf 1597573)) (node (lf 8117414155484147122316) (lf 963877532305375248) (lf 8560280145480326545468) (lf 8117414155484147122316)) (node (lf 1548349) (lf 6862945485923151052828) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 1826879) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 92918464454789) (lf 8658067553) (lf 91269397528596) (lf 92918464454789)) (node (lf 127005875364007) (lf 1116999921649516590) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 6863008542915004121128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942115) (lf 1099000915631702052) (lf 942115) (lf 942115))) (node (node (lf 44531361882121) (lf 3162419) (lf 134151425392676) (lf 44531361882121)) (node (lf 892965) (lf 6715317483540607893520) (lf 892965) (lf 892965)) (node (lf 51132458639373) (lf 8264979114614571089974) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751488355205353373736) (lf 1004418178912763974) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14429642887) (lf 3375457) (lf 129753781469226) (lf 14429642887)) (node (lf 846777896962130068) (lf 1116971880479064080) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 120410953392339) (lf 1008916275210747976) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 8707601867903835865096) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 16846315707) (lf 7305739392490930634764) (lf 1409392645)) (node (lf 1237135) (lf 963877532842246168) (lf 115461874925636) (lf 1237135)) (node (lf 516143) (lf 819740899189112860) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 1004396184787566604) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1006739467) (lf 3318163) (lf 129752305074196) (lf 1006739467)) (node (lf 3825541157) (lf 119857706909772) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035271) (lf 927833887450169384) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 1004410480452206634) (lf 1597603) (lf 1597603))) (node (node (lf 1204243) (lf 3522875) (lf 7674692302657953431590) (lf 1204243)) (node (lf 130853629149350) (lf 6715398548333900709904) (lf 130853629149350) (lf 130853629149350)) (node (lf 131405532717199) (lf 954863184077553718) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255266891) (lf 1099000918181838922) (lf 8255266891) (lf 8255266891))) (node (node (lf 720660063086346376) (lf 3342697) (lf 127555295051826) (lf 720660063086346376)) (node (lf 135802102669479) (lf 756688305382555672) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995624981) (lf 1135023662652096588) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 7674692286165279014920) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1105927) (lf 141304224719069) (lf 107761535320076) (lf 1105927)) (node (lf 1319065) (lf 878301994170105896) (lf 115462009143366) (lf 1319065)) (node (lf 1728707) (lf 981870486714155036) (lf 1728707) (lf 1728707)) (node (lf 139103322218653) (lf 1062972117002059788) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 1946296333) (lf 3375385) (lf 7674611236765148987428) (lf 1946296333)) (node (lf 101716168319113) (lf 1008922875703066708) (lf 101716168319113) (lf 101716168319113)) (node (lf 58829040082955) (lf 9298167911833444024360) (lf 58829040082955) (lf 58829040082955)) (node (lf 16443613413) (lf 882806688410271800) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496403) (lf 3162443) (lf 9003056034351061729318) (lf 15944596496403)) (node (lf 63225878470707) (lf 9150404794865009737744) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412305) (lf 1116994970222952506) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194637) (lf 15838576735) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627475) (lf 3424633) (lf 8707755016679445807160) (lf 12550627475)) (node (lf 12416639129) (lf 7379535382582227583000) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206549) (lf 1008919573745631310) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 115457848393736) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13356032135) (lf 974943) (lf 9002956940865608237068) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 819750800632234030) (lf 134154378182736) (lf 10773348921001831055364)) (node (lf 56630151012359) (lf 1008892085954936860) (lf 56630151012359) (lf 56630151012359)) (node (lf 1843297) (lf 1004406082002976804) (lf 1843297) (lf 1843297))) (node (node (lf 5301723143) (lf 3195173) (lf 8707709969688055742500) (lf 5301723143)) (node (lf 129205167022219) (lf 1117015865977405536) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132727140427) (lf 1008901980485681198) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911047) (lf 1062952873400983612) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295474325) (lf 3162451) (lf 107763548586026) (lf 14295474325)) (node (lf 12685041829) (lf 79172354015248) (lf 12685041829) (lf 12685041829)) (node (lf 101553901350691461298454544) (lf 954873077803089992) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 76974940848136) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 7674728343549600366652) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 1134990677303197720) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553951382) (lf 8265123247394833252438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024313) (lf 9002677717688710758412) (lf 70926621024313) (lf 70926621024313)))))) (node (node (node (node (node (lf 90117) (lf 13872528070710259417144) (lf 7231862344203410636812) (lf 90117)) (node (lf 121506572230797) (lf 756694357259911184) (lf 108864268189756) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 9298122867041077215256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 1135024762163953750) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 40134926082057) (lf 2105567) (lf 8707854071681992327180) (lf 40134926082057)) (node (lf 30239724216359) (lf 107214061273134) (lf 8560280157574954451026) (lf 30239724216359)) (node (lf 118211393167559) (lf 6715398561528040243240) (lf 118211393167559) (lf 118211393167559)) (node (lf 12987084341976450596896) (lf 1004413778584485924) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 13892722831) (lf 3162407) (lf 7674737337554715590692) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 6198790635077291409424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 8265123225404600696878) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1004417079266902084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 3342675) (lf 108863060230186) (lf 3691192343)) (node (lf 16443138197) (lf 9298086833846011674640) (lf 16443138197) (lf 16443138197)) (node (lf 123159329751240) (lf 1117002666804346952) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584194665) (lf 7748299118475156291592) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1204363) (lf 8389615707) (lf 7231889365801174908940) (lf 1204363)) (node (lf 221199) (lf 1116999919636250640) (lf 7674737355146901635140) (lf 221199)) (node (lf 1548475) (lf 8264898035527627112476) (lf 1548475) (lf 1548475)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525))) (node (node (lf 92919001391241) (lf 17249050849) (lf 8707691946493453205524) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 107214598438966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 819747498674798632) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 1004411579695415334) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3359031) (lf 93469628776486) (lf 114908697059469)) (node (lf 7315365925) (lf 9150287701274697891856) (lf 7315365925) (lf 7315365925)) (node (lf 1695823) (lf 7600959378354602573878) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 1062972120894373958) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84626873552489231146975240) (lf 3514795) (lf 9003074050948594499626) (lf 84626873552489231146975240)) (node (lf 1098981675520786580) (lf 6862891440528599253016) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 133605361377491) (lf 963883575726948428) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 6936741458422261956616) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 68727732084829) (lf 9002839847275296391180) (lf 4630814725)) (node (lf 2214830105) (lf 1135014318682636312) (lf 8560280149878373056580) (lf 2214830105)) (node (lf 140750106329248) (lf 837755297698627612) (lf 140750106329248) (lf 140750106329248)) (node (lf 51132995575837) (lf 909804096918732812) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 9597722763) (lf 3383707) (lf 6272640672762163413028) (lf 9597722763)) (node (lf 57727112224777) (lf 7516815427) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 1134999473396219944) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258181) (lf 1004423674591936554) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3227973) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 385041) (lf 7822203192758487072784) (lf 385041) (lf 385041)) (node (lf 8781650092566125265038) (lf 9150593966940080570422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726059) (lf 990907373118521426) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269787) (lf 3441009) (lf 103366441533496) (lf 1269787)) (node (lf 1107986675685179542) (lf 9297915701458217795608) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51132995510293) (lf 1117012562409111628) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 7674728314962298044424) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4764852231) (lf 139104127525053) (lf 108861046964236) (lf 4764852231)) (node (lf 303139) (lf 981891932425502760) (lf 114362765934666) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8265069172313467502620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232520860) (lf 891794096455729172) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 86321394720907) (lf 3391773) (lf 6936804524210208047140) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 1008923975214694486) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99740291233317385788735498) (lf 7379517380278345973806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369543845) (lf 14966784056) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981046450943836164) (lf 3391821) (lf 7231952432688632627242) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 900799095412162576) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 9298122885732774887482) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906717924) (lf 1062970465587028060) (lf 15906717924) (lf 15906717924))) (node (node (lf 1286173) (lf 3244411) (lf 8707800052675719594040) (lf 1286173)) (node (lf 1515689) (lf 9150422813661565763608) (lf 1515689) (lf 1515689)) (node (lf 1098995421161226388) (lf 9298276019115222040654) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 134149546344456) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 90119) (lf 141303956283625) (lf 90169349013516) (lf 90119)) (node (lf 121506572181645) (lf 878301992559493136) (lf 114361826410556) (lf 121506572181645)) (node (lf 138001394393259) (lf 1008889886931681304) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 1135026961187209306) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 79791760605869320014209028) (lf 2023663) (lf 9003074034455920082956) (lf 79791760605869320014209028)) (node (lf 88859811084653856798556166) (lf 963865988708352046) (lf 129757942218856) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 7600842277067709333544) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005126304) (lf 11006631972) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13892706439) (lf 3309863) (lf 8707773020082839044132) (lf 13892706439)) (node (lf 892971) (lf 7600743184681767469072) (lf 892971) (lf 892971)) (node (lf 51132727140421) (lf 9298167915131978907694) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642313) (lf 14966882372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268893331) (lf 3440987) (lf 8707773023381373927466) (lf 10268893331)) (node (lf 12416491669) (lf 963849492611383312) (lf 12416491669) (lf 12416491669)) (node (lf 1008921229322158224) (lf 9150512912042392404040) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1990771) (lf 6272631650169745866760) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597587) (lf 8255135803) (lf 6936777489418304241676) (lf 1597587)) (node (lf 1319067) (lf 756688302966595608) (lf 111063828348996) (lf 1319067)) (node (lf 16980091067) (lf 6715398554930970476572) (lf 16980091067) (lf 16980091067)) (node (lf 53332555816989) (lf 1062924286098661384) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 6198790635083801870468) (lf 2105569) (lf 8707709960891962720276) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 837761897184313384) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 11140849702) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817677) (lf 3522871) (lf 7231952430489609371686) (lf 114909770817677)) (node (lf 1433647) (lf 7379454313390888255504) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 963870381587398710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1049465172316979368) (lf 13556768842) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330428900450345582600) (lf 3260771) (lf 103366038880306) (lf 10330428900450345582600)) (node (lf 30239992635415) (lf 8264843990133075312664) (lf 30239992635415) (lf 30239992635415)) (node (lf 8043744303020015894674) (lf 1117005965339246668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415253) (lf 8707628889501600137224) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221568645) (lf 114852675792889672658419804) (lf 103363488743436) (lf 13221568645)) (node (lf 6509830169) (lf 963877533110681628) (lf 9003074065242245660740) (lf 6509830169)) (node (lf 565315) (lf 900805692481929244) (lf 565315) (lf 565315)) (node (lf 123709890978005) (lf 1004418175020449804) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 11476787339) (lf 3326217) (lf 91270471270436) (lf 11476787339)) (node (lf 57728185999369) (lf 1008919577168183374) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 954855487496159272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 1004411580500721714) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3162439) (lf 8560226090190170095654) (lf 12013723795)) (node (lf 335889) (lf 9150368766067990708240) (lf 335889) (lf 335889)) (node (lf 53331750412365) (lf 9298276005921082507318) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 1062972121699680338) (lf 16846250155) (lf 16846250155))) (node (node (lf 6107144219) (lf 3178869) (lf 7674728341350577111096) (lf 6107144219)) (node (lf 66524279136297) (lf 8043564126041450856472) (lf 66524279136297) (lf 66524279136297)) (node (lf 134705007206611) (lf 1135030259721961548) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114389) (lf 9002893888271801679880) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10134560903) (lf 9445872513899808129212) (lf 111060070252556) (lf 10134560903)) (node (lf 1351843) (lf 1008913530189774888) (lf 120959835799626) (lf 1351843)) (node (lf 1026937276696404162) (lf 9298113862040845713436) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778331) (lf 9932890132) (lf 778331) (lf 778331))) (node (node (lf 79174300680324) (lf 3522845) (lf 9002839860469435924516) (lf 79174300680324)) (node (lf 1400875) (lf 1008926174237950042) (lf 1400875) (lf 1400875)) (node (lf 129207314768011) (lf 9297978763947629002798) (lf 129207314768011) (lf 129207314768011)) (node (lf 7047274567) (lf 1004411581171810364) (lf 7047274567) (lf 7047274567))) (node (node (lf 14295408787) (lf 3457359) (lf 8707691958588081111082) (lf 14295408787)) (node (lf 102816619585683) (lf 900799097828081680) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 1008908578629353530) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 1099008066416705644) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521677) (lf 3441021) (lf 129754720993336) (lf 51129505521677)) (node (lf 16711622825) (lf 9298059816646293913624) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856248672278) (lf 9150566961834990714964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 9445854497302812360888) (lf 6272640659568023879692) (lf 1138821)) (node (lf 8117288054694580748428) (lf 107212048007184) (lf 127555966140476) (lf 8117288054694580748428)) (node (lf 1126003273486450842) (lf 9298275989428408090648) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733373595) (lf 9298276029010826690656) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 92919001325703) (lf 2105473) (lf 90169885884436) (lf 92919001325703)) (node (lf 127005338443943) (lf 95668451278894) (lf 9003056064037875679324) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 783718701655769128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876647) (lf 1044925280483532836) (lf 876647) (lf 876647))) (node (node (lf 1140973577) (lf 3244337) (lf 115459727441956) (lf 1140973577)) (node (lf 7315218445) (lf 9297843639466133225488) (lf 7315218445) (lf 7315218445)) (node (lf 51132727140365) (lf 7379535399074901999670) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807456308923179341512744) (lf 1062957271447494724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12282159251) (lf 3244381) (lf 115460130095146) (lf 12282159251)) (node (lf 16443220133) (lf 1008885488885170192) (lf 16443220133) (lf 16443220133)) (node (lf 102158438002440724053245970) (lf 8265123239698251857992) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 7674584199774221926408) (lf 8255332435) (lf 8255332435)))) (node (node (node (lf 1409359877) (lf 16980599003) (lf 9002812825677532119052) (lf 1409359877)) (node (lf 1269911) (lf 878301993096364056) (lf 8117504248913009967172) (lf 1269911)) (node (lf 16980091037) (lf 783712104586002460) (lf 16980091037) (lf 16980091037)) (node (lf 51133398229021) (lf 738667311078342668) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 115458653700116) (lf 7379454317793767399558)) (node (lf 31338833174537) (lf 116561319460940) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 7600959370658021179432) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1004400584847409194) (lf 1925283) (lf 1925283))) (node (node (lf 936836693155233932) (lf 3391803) (lf 8707691956389057855526) (lf 936836693155233932)) (node (lf 131403384971407) (lf 756683909751963664) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967695) (lf 8265069186607118663734) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 1044946171204460618) (lf 1925227) (lf 1925227))) (node (node (lf 101715094446217) (lf 3211625) (lf 108863597101106) (lf 101715094446217)) (node (lf 93696104730988573316399126) (lf 6420223625954293252120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 1008922871206674508) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 8560117987306438590472) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 11074183301) (lf 114852675792886373586534460) (lf 9002857861673805905932) (lf 11074183301)) (node (lf 1319069) (lf 819747494782369827) (lf 114362497499206) (lf 1319069)) (node (lf 1614019) (lf 927827290380402716) (lf 1614019) (lf 1614019)) (node (lf 121510733455517) (lf 1044912086343999500) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 13624500363) (lf 3277077) (lf 6936741473815424745508) (lf 13624500363)) (node (lf 101716168335497) (lf 1117005970372755534) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 981877085260431400) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 11946156082) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161436819) (lf 3293511) (lf 134151559610406) (lf 14161436819)) (node (lf 1369155862459121680) (lf 7600878292670588829712) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 62127843434569) (lf 981886979388571706) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389501035) (lf 15570108479) (lf 8389501035) (lf 8389501035))) (node (node (lf 10537361547) (lf 3252619) (lf 7674737348549831868472) (lf 10537361547)) (node (lf 1405189058262908968) (lf 8264961083723387158552) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 134704470319253) (lf 8265096221399022469198) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 111059801817096) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355835527) (lf 1007727) (lf 114358605185036) (lf 13355835527)) (node (lf 1351717) (lf 107213658914856) (lf 120960238452816) (lf 1351717)) (node (lf 1026937276495052932) (lf 8265123215508996046876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827035) (lf 1062930883168428052) (lf 1827035) (lf 1827035))) (node (node (lf 1171471) (lf 3490079) (lf 7674692301558441803812) (lf 1171471)) (node (lf 7181131819) (lf 1135026965952036954) (lf 7181131819) (lf 7181131819)) (node (lf 1053962173196812426) (lf 900815590502498350) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577798375) (lf 14966816828) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235077) (lf 3260753) (lf 8560136020396645777450) (lf 117108257235077)) (node (lf 12416606373) (lf 963849490866470928) (lf 12416606373) (lf 12416606373)) (node (lf 101553310987325458780586000) (lf 1135009369001164858) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040943823) (lf 6789032397843495747592) (lf 16040943823) (lf 16040943823))) (node (node (lf 51131384569869) (lf 3383707) (lf 9003056044246666379320) (lf 51131384569869)) (node (lf 16711622809) (lf 1008889885857775640) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 1117009263874408532) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295481) (lf 8117234002149041668108) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1138823) (lf 1153058410180968632) (lf 8707610877302113878028) (lf 1138823)) (node (lf 8117414157133615890572) (lf 981891930814890000) (lf 8707854098070271393852) (lf 8117414157133615890572)) (node (lf 4094124061) (lf 7379454319987958022172) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 129757338239039) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 110510650499205) (lf 8658034801) (lf 93468420816916) (lf 110510650499205)) (node (lf 6715398561535624495238) (lf 1135002774548742190) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 819747496258879528) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 1004396186532397094) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435957261) (lf 3195187) (lf 8707854084876131860516) (lf 5435957261)) (node (lf 499725) (lf 702640711807500304) (lf 499725) (lf 499725)) (node (lf 59928551661581) (lf 837769593765707830) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 13288333382) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429905047) (lf 3408225) (lf 134151828045866) (lf 14429905047)) (node (lf 1098981675520901284) (lf 1134986279256981520) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 133605092925651) (lf 9298167929425630068808) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 6936723444023752441864) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2483134469) (lf 16846250203) (lf 101164465455116) (lf 2483134469)) (node (lf 1826967) (lf 981891931351760920) (lf 120959433146436) (lf 1826967)) (node (lf 12685090977) (lf 8043600157037493141532) (lf 12685090977) (lf 12685090977)) (node (lf 53332555767837) (lf 1004400582834143244) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 2885787659) (lf 3326211) (lf 134150351650836) (lf 2885787659)) (node (lf 2751766537) (lf 119859854393420) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614601) (lf 981877083783921704) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 1004413778987139114) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422724115) (lf 3350935) (lf 103365233573926) (lf 3422724115)) (node (lf 130853629149326) (lf 6862972500923845558288) (lf 130853629149326) (lf 130853629149326)) (node (lf 131405532684431) (lf 8265123229802647207990) (lf 131405532684431) (lf 131405532684431)) (node (lf 7181262891) (lf 14966980688) (lf 7181262891) (lf 7181262891))) (node (node (lf 828750302635278484) (lf 3178861) (lf 129754318340146) (lf 828750302635278484)) (node (lf 100617327796375) (lf 7600815246673852039192) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 981902372551442508) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114419) (lf 103363220307976) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1006706695) (lf 141304224653501) (lf 8117450174931155845132) (lf 1006706695)) (node (lf 15100813465) (lf 900812295390167080) (lf 120959567364166) (lf 15100813465)) (node (lf 1613893) (lf 1008892084881031196) (lf 1613893) (lf 1613893)) (node (lf 139103053717661) (lf 1099000914021089292) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 42333143965709) (lf 3408153) (lf 93469494558756) (lf 42333143965709)) (node (lf 128105521160357) (lf 116561319690324) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233317385855918146) (lf 1116985074618597416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906676933) (lf 909828286174543928) (lf 15906676933) (lf 15906676933))) (node (node (lf 46730922074131) (lf 3195211) (lf 9003074048749571244070) (lf 46730922074131)) (node (lf 11289668611578869858322) (lf 9297978747454954586128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843434513) (lf 1135009369000869946) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389501005) (lf 15839518828) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698111123) (lf 3449251) (lf 111063023042616) (lf 14698111123)) (node (lf 16711622839) (lf 837753098675372056) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 9150593980134220103758) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7305658333200028598407) (lf 115457138689183988937637950) (lf 120955675049996) (lf 7305658333200028598407)) (node (lf 11342749829) (lf 837765199141748782) (lf 8707908152260916215888) (lf 11342749829)) (node (lf 98531217821735768226848834) (lf 9150593952646429409308) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12987084341976450695248) (lf 1004410480049553444) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5301985295) (lf 3227941) (lf 7674728330355460833316) (lf 5301985295)) (node (lf 837765199679471754) (lf 136352529055856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162635) (lf 95665028431918) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 1099000917242314812) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295408773) (lf 3195219) (lf 8560172049193664806954) (lf 14295408773)) (node (lf 12685041813) (lf 1116971880478769168) (lf 12685041813) (lf 12685041813)) (node (lf 123709085573321) (lf 963880277192048712) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040714415) (lf 8707493781512778776584) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663781805736280076) (lf 3539327) (lf 107764756545596) (lf 85837127663781805736280076)) (node (lf 33539064487963) (lf 8265069170114444247064) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568553853078) (lf 1008923971792142422) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515496) (lf 6125057699778824273932) (lf 13872528070710259515496) (lf 13872528070710259515496)))))) (node (node (node (node (node (lf 155653) (lf 13872528070710125199416) (lf 7305649320498383061004) (lf 155653)) (node (lf 121506840682645) (lf 878294295977984016) (lf 8707755018878469062716) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 8265123213309972791320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072629275) (lf 1008926170815397978) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 79791760533807327459983364) (lf 2056439) (lf 9003001976861882023948) (lf 79791760533807327459983364)) (node (lf 30239321546759) (lf 927848737299611694) (lf 127558113624156) (lf 30239321546759)) (node (lf 127007486189767) (lf 6862972514117985091624) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564942032) (lf 945846088077295652) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222795) (lf 3211559) (lf 108862657576996) (lf 11745222795)) (node (lf 352293) (lf 6420151563962208682000) (lf 352293) (lf 352293)) (node (lf 59929625469003) (lf 981880383795314734) (lf 59929625469003) (lf 59929625469003)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841))) (node (node (lf 5838675991) (lf 3359063) (lf 8707755008982864412714) (lf 5838675991)) (node (lf 12685090981) (lf 8265096187314162008080) (lf 12685090981) (lf 12685090981)) (node (lf 1008921229322158224) (lf 1135017065582264392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584194641) (lf 81372987424776) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1335435) (lf 8389615675) (lf 93467883945996) (lf 1335435)) (node (lf 778267) (lf 1134996725959720976) (lf 108864805060676) (lf 778267)) (node (lf 12685107357) (lf 756690506821730332) (lf 12685107357) (lf 12685107357)) (node (lf 53332555817045) (lf 9127583752) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 110511187435657) (lf 2105597) (lf 103364025614356) (lf 110511187435657)) (node (lf 1384489) (lf 107214866874426) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 9297978760649094119464) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 1004413778718703654) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 3408183) (lf 8707628905994274553894) (lf 114908697059465)) (node (lf 7315169293) (lf 6420223621556246741008) (lf 7315169293) (lf 7315169293)) (node (lf 44535523139655) (lf 8265042165009354391606) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835670185) (lf 1004417079669555274) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10330320810210796666888) (lf 3539297) (lf 6936804531906789441586) (lf 10330320810210796666888)) (node (lf 1499191) (lf 7379400274593406222360) (lf 1499191) (lf 1499191)) (node (lf 120410953375891) (lf 981897974504865868) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 7231889363602151653384) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 70926889558125) (lf 7231970430594467725324) (lf 9463472261)) (node (lf 2214830097) (lf 878294296783290396) (lf 8707854102468317904964) (lf 2214830097)) (node (lf 17181409440) (lf 8264979100320919928860) (lf 17181409440) (lf 17181409440)) (node (lf 68725718556701) (lf 1004413776973873164) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 10403029131) (lf 3178761) (lf 6789149506826970382372) (lf 10403029131)) (node (lf 3825541129) (lf 13087146060) (lf 3825541129) (lf 3825541129)) (node (lf 128107132035209) (lf 8265069178910537269288) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 1062972119015325738) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403094675) (lf 3260741) (lf 9002893904764476096550) (lf 10403094675)) (node (lf 925743) (lf 8043564121643404345360) (lf 925743) (lf 925743)) (node (lf 8781650092016033906830) (lf 9298167919530025418806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 1004423677276291154) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946378259) (lf 3457393) (lf 8560136028093227171896) (lf 1946378259)) (node (lf 1107986125593821334) (lf 6862972505321892069400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 64327672045589) (lf 1135026961187029068) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980582645) (lf 7748515291257270468616) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4764917767) (lf 9445872513900345131228) (lf 8707754992490189996044) (lf 4764917767)) (node (lf 319523) (lf 1008898681950502947) (lf 8560226109981379395658) (lf 319523)) (node (lf 97926681115941660810297348) (lf 927827292662120476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135030266232471708) (lf 1004411578487455764) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 86321394720901) (lf 3440925) (lf 101166076067876) (lf 86321394720901)) (node (lf 1044928033423917192) (lf 1008923977362178134) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129207314800843) (lf 8264961095818015064110) (lf 129207314800843) (lf 129207314800843)) (node (lf 9003074085041038983332) (lf 1062950674377728056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10182981046451145187332) (lf 3490125) (lf 7305739408983605051434) (lf 10182981046451145187332)) (node (lf 16308953267) (lf 7600959357463881646096) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 8265123232001670463546) (lf 53331750395921) (lf 53331750395921)) (node (lf 16913375466) (lf 1062972122370768988) (lf 16913375466) (lf 16913375466))) (node (node (lf 15944730714125) (lf 3375485) (lf 115461069619256) (lf 15944730714125)) (node (lf 1515673) (lf 9297996766251510611992) (lf 1515673) (lf 1515673)) (node (lf 1098999269653250196) (lf 8265105231896812109908) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 8707854069482969071624) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 155655) (lf 136905641238713) (lf 8560027917512914272268) (lf 155655)) (node (lf 121508719730837) (lf 878304191582781456) (lf 8560226102284798001212) (lf 121508719730837)) (node (lf 102816351084699) (lf 9298167903037351002136) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 9298276025712291807322) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 84122371432583) (lf 2023647) (lf 6272631656766815633428) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 963877534318641198) (lf 134155988795496) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 7822203205952626606120) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564843680) (lf 14966620196) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13892968591) (lf 3326247) (lf 114360215797796) (lf 13892968591)) (node (lf 4093992997) (lf 8264825971336519286800) (lf 4093992997) (lf 4093992997)) (node (lf 59928820162629) (lf 1116988373153480750) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 990899676537126980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268893319) (lf 3490139) (lf 114360618450986) (lf 10268893319)) (node (lf 16443187365) (lf 9150548910053085855760) (lf 16443187365) (lf 16443187365)) (node (lf 123159329702032) (lf 8265096218100487585864) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 7158066364012550996100) (lf 114248065300118170422165562) (lf 97865930522636) (lf 7158066364012550996100)) (node (lf 1319063) (lf 756688304778575896) (lf 8560199085085080240196) (lf 1319063)) (node (lf 1548445) (lf 7379481341585722294300) (lf 1548445) (lf 1548445)) (node (lf 51133398294605) (lf 1062972116733624328) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7379382255801213173892) (lf 3162371) (lf 107762072190996) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 981894680869027912) (lf 3825541159) (lf 3825541159)) (node (lf 57729259970569) (lf 9150422822457658785832) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 14966636582) (lf 1892515) (lf 1892515))) (node (node (lf 720655664502898824) (lf 3277113) (lf 7674674288259443916838) (lf 720655664502898824)) (node (lf 3154468903) (lf 7600815242275805528080) (lf 3154468903) (lf 3154468903)) (node (lf 114912858300615) (lf 1008906378532192310) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150634525732254580904) (lf 14966931530) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 84122774184073) (lf 3309923) (lf 8560136024794692288562) (lf 84122774184073)) (node (lf 65424633258023) (lf 702645112269930520) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 1135020364117164108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 97865662087176) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10000375941) (lf 114852675792889672658419772) (lf 8117414146134136815628) (lf 10000375941)) (node (lf 6509830161) (lf 107212853608476) (lf 7674755370644922777670) (lf 6509830161)) (node (lf 581699) (lf 7600959364060951412764) (lf 581699) (lf 581699)) (node (lf 139103322218715) (lf 9396019212) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 13624270987) (lf 3326221) (lf 8560036937906308562980) (lf 13624270987)) (node (lf 101716168335525) (lf 1008919579315667022) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044945627757707400) (lf 8265105207707556298792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852564517) (lf 1004413779524010034) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3211591) (lf 120957419880486) (lf 14161207443)) (node (lf 925737) (lf 9297942718657935556624) (lf 925737) (lf 925737)) (node (lf 62127843434573) (lf 8043681238323460374586) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 1099000918718709842) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959644171) (lf 3195253) (lf 107764488110136) (lf 3959644171)) (node (lf 66524279136281) (lf 8264925054926368129048) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510330785941) (lf 136347495825484) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 7674737322161552801800) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208302727) (lf 1056887) (lf 8117477196528920117260) (lf 11208302727)) (node (lf 1368227) (lf 92366493253667) (lf 127556905664586) (lf 1368227)) (node (lf 954873085387358340) (lf 8043744272225569259548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778327) (lf 14966489108) (lf 778327) (lf 778327))) (node (node (lf 85771571798154) (lf 3359007) (lf 7231970443788607258660) (lf 85771571798154)) (node (lf 3959808043) (lf 1008926176385433690) (lf 3959808043) (lf 3959808043)) (node (lf 1053962173398212802) (lf 837765195719196718) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 1004413780195098684) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537345173) (lf 3178833) (lf 7231970447087142141994) (lf 10537345173)) (node (lf 133603213631667) (lf 9150485859658302554128) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843385361) (lf 9150593969139103825978) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 5460866824533992112136) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537050976269) (lf 3506557) (lf 134152767569976) (lf 33537050976269)) (node (lf 16711622809) (lf 927825091357147160) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856248573974) (lf 1008922872280514644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 6789068428839538032652) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204357) (lf 1153058410315284664) (lf 6789149493632830849036) (lf 1204357)) (node (lf 8117414157133615939732) (lf 927848735286345744) (lf 129754989428796) (lf 8117414157133615939732)) (node (lf 1126003273486385306) (lf 6420223628153316507676) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138003407855819) (lf 1135043453861691504) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 110512261111943) (lf 8658067577) (lf 8707601874500905631764) (lf 110512261111943)) (node (lf 127005875314855) (lf 107214061568046) (lf 9003074078436385194076) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 9150368779262130241576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 1062939679261450276) (lf 942183) (lf 942183))) (node (node (lf 44531361898505) (lf 3309873) (lf 127554355527716) (lf 44531361898505)) (node (lf 499749) (lf 6198808649475800924176) (lf 499749) (lf 499749)) (node (lf 59928820162573) (lf 837769591349788726) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 1062972120760156228) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14429642899) (lf 3277149) (lf 120957688315946) (lf 14429642899)) (node (lf 16443220117) (lf 9150593946049359642640) (lf 16443220117) (lf 16443220117)) (node (lf 102158438020455122562727954) (lf 981894677446475848) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 90169080578056) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 2483101701) (lf 16980598971) (lf 6936804511016068513804) (lf 2483101701)) (node (lf 1269903) (lf 954870333587488792) (lf 8560226106682844512324) (lf 1269903)) (node (lf 516155) (lf 9150368772665060474908) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 1004392886252634124) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 120956211920916) (lf 7379454317793767399556)) (node (lf 57728185999399) (lf 117658683621452) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1004406082405629994) (lf 1990851) (lf 1990851))) (node (node (lf 936836693155233928) (lf 3440955) (lf 9002839861568947552294) (lf 936836693155233928)) (node (lf 131403384938639) (lf 9150341744470226436112) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717255) (lf 927841586313281590) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742795) (lf 1062960569982378058) (lf 7315742795) (lf 7315742795))) (node (node (lf 101715631349897) (lf 3228009) (lf 114361155321906) (lf 101715631349897)) (node (lf 101717107957927) (lf 6715371531134182948888) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 116555749425228) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 8707691939896383438856) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 13221666949) (lf 139105067180221) (lf 7453367388276404027404) (lf 13221666949)) (node (lf 15100813469) (lf 819747502097350696) (lf 8117504250012521594950) (lf 15100813469)) (node (lf 1630403) (lf 954848888547278876) (lf 1630403) (lf 1630403)) (node (lf 139103053766813) (lf 1062926485121654796) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 7453250302387237781643) (lf 3293461) (lf 7231889378995314442276) (lf 7453250302387237781643)) (node (lf 128105521160359) (lf 963886881576763476) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081294923) (lf 1008898683024703528) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 14966734898) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 8707854085975643488294) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8264961079325340647440) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 1008908577555447866) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930637) (lf 15570108511) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12550643867) (lf 3375481) (lf 108863999754296) (lf 12550643867)) (node (lf 1515703) (lf 819738702581776408) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 8265105228598277226574) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 114358336749576) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11208417415) (lf 1007711) (lf 8560226075896518934540) (lf 11208417415)) (node (lf 2751766533) (lf 1116985077504344104) (lf 127557308317776) (lf 2751766533)) (node (lf 1630279) (lf 9150566931048665137180) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 1004396186398179364) (lf 1827031) (lf 1827031))) (node (node (lf 5301739535) (lf 3522847) (lf 103365099356196) (lf 5301739535)) (node (lf 102816082649227) (lf 123156241973344) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 9150485876150976970798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257863) (lf 1004423675799896124) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295441557) (lf 3293521) (lf 8707709972986590625834) (lf 14295441557)) (node (lf 12416606357) (lf 981863889644388368) (lf 12416606357) (lf 12416606357)) (node (lf 101553901283135817486237712) (lf 9298276008120105762874) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040943791) (lf 6936606350433440595976) (lf 16040943791) (lf 16040943791))) (node (node (lf 85835946946058649289785356) (lf 3408255) (lf 9003074058645175894072) (lf 85835946946058649289785356)) (node (lf 136901614182553) (lf 83570400526360) (lf 136901614182553) (lf 136901614182553)) (node (lf 1108007568553951430) (lf 1135023662652325972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621122665) (lf 8559955859918876213260) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 1204359) (lf 2056315) (lf 9002758782482003574796) (lf 1204359)) (node (lf 270363) (lf 1008895936393117712) (lf 8707908141265799938108) (lf 270363)) (node (lf 8389107771) (lf 756690504405811228) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 738665112055087112) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 92919001325701) (lf 8658034785) (lf 8707628896098669903892) (lf 92919001325701)) (node (lf 8486322024707362447522) (lf 963877534855512118) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 7600878305864728363048) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 1004400584578973734) (lf 1892581) (lf 1892581))) (node (node (lf 5435957257) (lf 3277107) (lf 8707908128071660404772) (lf 5435957257)) (node (lf 892989) (lf 7600761199080276983824) (lf 892989) (lf 892989)) (node (lf 59929625468941) (lf 9150422830154240180278) (lf 59929625468941) (lf 59929625468941)) (node (lf 136904835915945) (lf 14966898758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7896026202252887867526) (lf 3440993) (lf 8707854088174666743850) (lf 7896026202252887867526)) (node (lf 1098981675520901268) (lf 9298275985030361579536) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 118211795902611) (lf 1117002666804641864) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 91268592222216) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630618117) (lf 16846119099) (lf 8117396131735627300876) (lf 4630618117)) (node (lf 1826959) (lf 1008895936929988632) (lf 127556503011396) (lf 1826959)) (node (lf 17248526521) (lf 8264961085922410414108) (lf 17248526521) (lf 17248526521)) (node (lf 68725987057741) (lf 828739303625916428) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 5033271307) (lf 3350935) (lf 8707854076080038838292) (lf 5033271307)) (node (lf 7046766629) (lf 123156241842252) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147913) (lf 1008898681950797864) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 1004418177033715754) (lf 1876069) (lf 1876069))) (node (node (lf 5570207763) (lf 3547567) (lf 8560136018197622521894) (lf 5570207763)) (node (lf 130853629116558) (lf 7379481334988652527632) (lf 130853629116558) (lf 130853629116558)) (node (lf 8781650092566125297862) (lf 981884781841825846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960235) (lf 1062972121565462608) (lf 16040960235) (lf 16040960235))) (node (node (lf 828746454143238280) (lf 3244397) (lf 134152364916786) (lf 828746454143238280)) (node (lf 828762948696850582) (lf 8264898033328603856920) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 46734814781461) (lf 1008923970718318668) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 8560136001704948105224) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617319431) (lf 139104664527069) (lf 8560172032700990390284) (lf 2617319431)) (node (lf 1319057) (lf 107213658619944) (lf 127556637229126) (lf 1319057)) (node (lf 46734412161093) (lf 85769423781916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232520916) (lf 738671709124853780) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 5167521805) (lf 3424537) (lf 8560054952304818077732) (lf 5167521805)) (node (lf 128104447385737) (lf 1117009268907638868) (lf 128104447385737) (lf 128104447385737)) (node (lf 99739700883462732043010058) (lf 1134999473396514856) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676901) (lf 1004418177973239864) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3244363) (lf 97867943788586) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 8264979093723850162192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750395977) (lf 8265069188806141919290) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 16375513183) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12550627467) (lf 3506553) (lf 8707773031077955321912) (lf 12550627467)) (node (lf 12416639145) (lf 8043618169236979400728) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 9298167932724164952142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 120955406614536) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1122313) (lf 2105595) (lf 127552744914956) (lf 1122313)) (node (lf 15369314469) (lf 900815593925050414) (lf 127557442535506) (lf 15369314469)) (node (lf 98530627489893313900199942) (lf 1116978477548830748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600452128) (lf 891802892548751396) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9731956875) (lf 3260709) (lf 107763145932836) (lf 9731956875)) (node (lf 1053944579064422562) (lf 138551552344176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388921869) (lf 8265069182209072152622) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822122132367603810436) (lf 3227987) (lf 8707746001783609655338) (lf 7822122132367603810436)) (node (lf 16443220147) (lf 8265069165716397735952) (lf 16443220147) (lf 16443220147)) (node (lf 114912858284177) (lf 981894675969966152) (lf 114912858284177) (lf 114912858284177)) (node (lf 1076488969238724782) (lf 9002641686692668473352) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85837127663781805736230924) (lf 95668450910254) (lf 8560172059089269456956) (lf 85837127663781805736230924)) (node (lf 67624059232307) (lf 927825093638864920) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 6272631652368769122316) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))))) (node (node (node (node (node (lf 286725) (lf 136905775554793) (lf 7453223273088327909388) (lf 286725)) (node (lf 103914654638221) (lf 783715955024183312) (lf 111063291478076) (lf 103914654638221)) (node (lf 103916399648939) (lf 981868289167409176) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 79791760605864921497911300) (lf 2056431) (lf 8707908114877520871436) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 954858789453594670) (lf 129757136912476) (lf 56628540153895)) (node (lf 113812943986823) (lf 7379481348182792060968) (lf 113812943986823) (lf 113812943986823)) (node (lf 1013431976714698912) (lf 1004418176631062564) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13892706443) (lf 3227943) (lf 8707755005684329529380) (lf 13892706443)) (node (lf 499755) (lf 6862873421732043227152) (lf 499755) (lf 499755)) (node (lf 51132458688525) (lf 1008901981559586862) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642343) (lf 1004418178778546244) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5838659603) (lf 3424599) (lf 9002902914162754109482) (lf 5838659603)) (node (lf 12685090965) (lf 954842293356625936) (lf 12685090965) (lf 12685090965)) (node (lf 114912791167120) (lf 8265069196502723313736) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584161873) (lf 9002677715489687502856) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1597579) (lf 8255332443) (lf 8560054939110678544396) (lf 1597579)) (node (lf 778263) (lf 1135014318145765392) (lf 8560181070686570725444) (lf 778263)) (node (lf 16980091067) (lf 9150341751067296202780) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817037) (lf 14966390792) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 110512261177481) (lf 17249018081) (lf 8117414150532183326740) (lf 110512261177481)) (node (lf 2751782949) (lf 109962102145096) (lf 2751782949) (lf 2751782949)) (node (lf 57729259986953) (lf 837761894768394280) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 1004417077253636134) (lf 1925351) (lf 1925351))) (node (node (lf 88520417976457) (lf 3424567) (lf 8560090982201348735014) (lf 88520417976457)) (node (lf 7315365901) (lf 6715371526736136437776) (lf 7315365901) (lf 7315365901)) (node (lf 44535523139599) (lf 9150485880549023481910) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117020816129425608) (lf 945866978798223434) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10330428900450345598996) (lf 3162467) (lf 101167015591986) (lf 10330428900450345598996)) (node (lf 31339772796967) (lf 702645109854011416) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605092909203) (lf 1008919572671742028) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867123) (lf 7674611221371986198536) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 10000343173) (lf 68727329366109) (lf 7305757406889440149516) (lf 10000343173)) (node (lf 6509830173) (lf 783715955829489692) (lf 8707908145663846449220) (lf 6509830173)) (node (lf 17181376672) (lf 9150422815860589019164) (lf 17181376672) (lf 17181376672)) (node (lf 68725718491165) (lf 1004417075508805644) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476770955) (lf 3211529) (lf 6936723459416915230756) (lf 11476770955)) (node (lf 7046897705) (lf 136352529055820) (lf 7046897705) (lf 7046897705)) (node (lf 1044949476249747652) (lf 927833889731887144) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852630117) (lf 1004406082942500914) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3293509) (lf 108862791794726) (lf 12013707411)) (node (lf 7583686697) (lf 8264925050528321617936) (lf 7583686697) (lf 7583686697)) (node (lf 1712209) (lf 1116992771199991862) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 1044950569250971730) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946378251) (lf 3482023) (lf 8707709980683172020280) (lf 1946378251)) (node (lf 1515577) (lf 7379481339386699038744) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 123152819290188) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 107761266884616) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4765048839) (lf 9445872513900345131196) (lf 9002902897670079692812) (lf 4765048839)) (node (lf 352291) (lf 1008898686447255592) (lf 8707800062571324244042) (lf 352291)) (node (lf 97926681115943859833552900) (lf 8265096193911231774748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826911) (lf 909808494965243924) (lf 1826911) (lf 1826911))) (node (node (lf 702640716170477700) (lf 3473693) (lf 8560118002699601379364) (lf 702640716170477700)) (node (lf 1044936279962468488) (lf 117660831318102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410416439435) (lf 819750797209681966) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 1099000916973879352) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 3359055) (lf 101166478721066) (lf 10268876947)) (node (lf 12550824083) (lf 8043681215233716191248) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418129) (lf 981886980865081402) (lf 62127843418129) (lf 62127843418129)) (node (lf 138554371817700) (lf 1099000919389798492) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 18143888187405) (lf 3391869) (lf 120958627840056) (lf 18143888187405)) (node (lf 2039993) (lf 900803493458673688) (lf 2039993) (lf 2039993)) (node (lf 1761367) (lf 8265123246295321624660) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 8707908112678497615880) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956185273) (lf 8707601870102859120652) (lf 77978150488493595035746308)) (node (lf 121508719730829) (lf 900827137522073616) (lf 8707800054874742849596) (lf 121508719730829)) (node (lf 846779546229620890) (lf 1116976278525575192) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439131) (lf 1117015860944175200) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 92918464454791) (lf 1958111) (lf 6789140490831622602772) (lf 92918464454791)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 134156257230956) (lf 100617059377319)) (node (lf 118211393151111) (lf 8043564134837543878696) (lf 118211393151111) (lf 118211393151111)) (node (lf 843877) (lf 990882084351082532) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3391789) (lf 8560226089090658467876) (lf 1187857)) (node (lf 2885984269) (lf 684626315713904656) (lf 2885984269) (lf 2885984269)) (node (lf 44535388872717) (lf 1135002771931398190) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 1004423676336767044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282175639) (lf 3539291) (lf 8560226092389193351210) (lf 12282175639)) (node (lf 16443187349) (lf 8265123208911926280208) (lf 16443187349) (lf 16443187349)) (node (lf 1728595) (lf 954873079682203720) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 6936714436824497684488) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 16980599027) (lf 8560090967907697573900) (lf 1089541)) (node (lf 1319055) (lf 878294296514854936) (lf 8707773037675025088580) (lf 1319055)) (node (lf 2072765) (lf 783712102170083356) (lf 2072765) (lf 2072765)) (node (lf 68725718605909) (lf 1099000913752653832) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 108861583835156) (lf 7379454313395251101828)) (node (lf 2751782921) (lf 1008916278633300040) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 9297996775047603634216) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891))) (node (node (lf 7674566190327676371080) (lf 3326265) (lf 101166210285606) (lf 7674566190327676371080)) (node (lf 96218744414351) (lf 7822176171160722800656) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967755) (lf 100063074943030) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117020816129196200) (lf 990902975072010314) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 101715094462601) (lf 3342691) (lf 8707709977384637136946) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 9150287705672744402968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206032956583854226) (lf 963886874261880908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329300565) (lf 7231952413996934955016) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11074117765) (lf 114852675792889672658288700) (lf 8560136003903971360780) (lf 11074117765)) (node (lf 10805813401) (lf 783718705078321192) (lf 111063962566726) (lf 10805813401)) (node (lf 614467) (lf 8265042150715703230492) (lf 614467) (lf 614467)) (node (lf 123709890977949) (lf 14966423564) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 11476885643) (lf 3457297) (lf 8707610890496253411364) (lf 11476885643)) (node (lf 92919941079177) (lf 113257214492707) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747592) (lf 963862686750916648) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6778560549) (lf 1004417078058942514) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013756563) (lf 3227975) (lf 127554489745446) (lf 12013756563)) (node (lf 925713) (lf 6863008529720864587792) (lf 925713) (lf 925713)) (node (lf 44535523155985) (lf 8265042167208377647162) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224444023324234301610) (lf 14764728412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6107389979) (lf 3277173) (lf 8560172056890246201400) (lf 6107389979)) (node (lf 66524279021593) (lf 783709905562746904) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704470319301) (lf 138546787516492) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549861) (lf 108860778528776) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355786375) (lf 1056863) (lf 8707773006888699510796) (lf 13355786375)) (node (lf 1400995) (lf 92369916395560) (lf 129755928952906) (lf 1400995)) (node (lf 1026930679425286276) (lf 8265105201110486532124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 778319) (lf 990873288258060308) (lf 778319) (lf 778319))) (node (node (lf 85771370446980) (lf 3408159) (lf 7305757420083579682852) (lf 85771370446980)) (node (lf 7181033515) (lf 119859854573658) (lf 7181033515) (lf 7181033515)) (node (lf 981897982089117834) (lf 9150422825756193669166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 1004418178241675324) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525703317) (lf 3211601) (lf 7674692304856976687146) (lf 117108525703317)) (node (lf 8929061901273685835922) (lf 927820693310636048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192721) (lf 9298167921729048674362) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 6051162634893771505672) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129237020685) (lf 3539325) (lf 8707854095871248138296) (lf 51129237020685)) (node (lf 12416524441) (lf 954846689524023320) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 9150593983432754987092) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 6936642381429482881036) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1335429) (lf 1121531563521933496) (lf 6936723446222775697420) (lf 1335429)) (node (lf 8117414157133615939724) (lf 954870333050617872) (lf 134153036005436) (lf 8117414157133615939724)) (node (lf 1126002723126591642) (lf 6715371533333206204444) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120410684874907) (lf 122606552866852) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 84122371432581) (lf 8658067569) (lf 6789149498030877360148) (lf 84122371432581)) (node (lf 100617059360903) (lf 1116988376039227438) (lf 9003074085033454960744) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9297942731852075089960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942187) (lf 1062972118612672548) (lf 942187) (lf 942187))) (node (node (lf 1140957193) (lf 3326257) (lf 129753378816036) (lf 1140957193)) (node (lf 303117) (lf 6420169578360718196752) (lf 303117) (lf 303117)) (node (lf 59929625468997) (lf 8043618185729653817398) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487591464) (lf 909835982755938374) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12282159239) (lf 3318163) (lf 127554758180906) (lf 12282159239)) (node (lf 16443023509) (lf 9298167898639304491024) (lf 16443023509) (lf 16443023509)) (node (lf 102158438020456222074355730) (lf 9298140907827865796680) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 8560027915313891016712) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 4630585349) (lf 16846315739) (lf 7231952416195958210572) (lf 4630585349)) (node (lf 1826971) (lf 963859940656201752) (lf 8707800059272789360708) (lf 1826971)) (node (lf 516151) (lf 6863008536317934354460) (lf 516151) (lf 516151)) (node (lf 53332555767885) (lf 765688908842614796) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 1138699) (lf 3293443) (lf 127553281785876) (lf 1138699)) (node (lf 57727112241161) (lf 119852807847971) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 900812291967615016) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 882798991828877354) (lf 1990819) (lf 1990819))) (node (node (lf 936836693155217544) (lf 3506491) (lf 7231970444888118886438) (lf 936836693155217544)) (node (lf 96218677297294) (lf 9297915697060171284496) (lf 96218677297294) (lf 96218677297294)) (node (lf 113813078204559) (lf 8043735279319965663286) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742763) (lf 1062972121162809418) (lf 7315742763) (lf 7315742763))) (node (node (lf 6789122479188201341064) (lf 3309929) (lf 120958225186866) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 6862945483724127797272) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045651) (lf 1117009263874179148) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 7231970428395444469768) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 13221798021) (lf 139105067049149) (lf 7674728317161321299980) (lf 13221798021)) (node (lf 10805780625) (lf 819747495654899752) (lf 8560226107782356140102) (lf 10805780625)) (node (lf 1663171) (lf 963856087936237596) (lf 1663171) (lf 1663171)) (node (lf 123709890928797) (lf 1062926485121916940) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 1155085) (lf 3326229) (lf 7305676355290286866468) (lf 1155085)) (node (lf 128104447402121) (lf 981901280086278228) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435877294091) (lf 9150593959243499175976) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638241445) (lf 1062972119552196658) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3457353) (lf 8707908129171172032550) (lf 1220629)) (node (lf 32439284424723) (lf 819734304535265296) (lf 32439284424723) (lf 32439284424723)) (node (lf 62128917192783) (lf 102262098198586) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389533805) (lf 15571083368) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698127515) (lf 3408249) (lf 8560181064089500958776) (lf 14698127515)) (node (lf 12416639145) (lf 9297978751853001097240) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 8265123242996786741326) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 974959) (lf 8707800028486463782924) (lf 13355901063)) (node (lf 6778331173) (lf 1116999921246863400) (lf 129756331606096) (lf 6778331173)) (node (lf 47834058006599) (lf 9298140883638609985564) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023))) (node (node (lf 5301723147) (lf 3178789) (lf 8560136017098110894116) (lf 5301723147)) (node (lf 129204361715851) (lf 123158389456992) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535388921925) (lf 981880382318805038) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 1062952873400721468) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537312389) (lf 3342673) (lf 7674728333653995716650) (lf 10537312389)) (node (lf 16443187379) (lf 1008885487811264528) (lf 16443187379) (lf 16443187379)) (node (lf 101553901350691461298487312) (lf 927851479636213832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911055) (lf 7674476113383164837896) (lf 16040911055) (lf 16040911055))) (node (node (lf 85837127537679366701088780) (lf 3441023) (lf 7453367414664683094076) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 1116976278525280280) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 9298276022413756923988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 8707529812508821061644) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1335431) (lf 8389615731) (lf 6789167508031340363788) (lf 1335431)) (node (lf 778273) (lf 1008913528579162128) (lf 9003056046445689634876) (lf 778273)) (node (lf 68723570860061) (lf 7600815248872875294748) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 846751503112175624) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 110511187370117) (lf 8657969249) (lf 97866467393556) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 1008906383028650038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 8043600163634562908200) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 828753597277077542) (lf 1925349) (lf 1925349))) (node (node (lf 82209907356971112272592904) (lf 3309875) (lf 9003074047650059616292) (lf 82209907356971112272592904)) (node (lf 892941) (lf 8264843985735028801552) (lf 892941) (lf 892941)) (node (lf 100344827939109294114947084) (lf 9297996782744185028662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 1044943972181205062) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253401) (lf 3473761) (lf 8707908131370195288106) (lf 1253401)) (node (lf 1098979476094877844) (lf 6198808653873847435288) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 133605361361107) (lf 1135017065582559304) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483200005) (lf 9298289549712696230074) (lf 8560117989505461846028) (lf 2483200005)) (node (lf 999887088542466190) (lf 1008913529116033048) (lf 129755526299716) (lf 999887088542466190)) (node (lf 12617973920) (lf 819740901605031964) (lf 12617973920) (lf 12617973920)) (node (lf 53332555702301) (lf 846753702135431180) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 2885804043) (lf 3416479) (lf 8707908119275567382548) (lf 2885804043)) (node (lf 31338833158153) (lf 123158389325900) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 92366493548584) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 11409285162) (lf 7315726437) (lf 7315726437))) (node (node (lf 5570256915) (lf 3178821) (lf 8707709970787567370278) (lf 5570256915)) (node (lf 1071952929991475342) (lf 783705505100316688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191291231262545068174) (lf 9298140897932261146678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846266603) (lf 14093639762) (lf 16846266603) (lf 16846266603))) (node (node (lf 828750302635278472) (lf 3285391) (lf 8707854092572713254962) (lf 828750302635278472)) (node (lf 1107986675685277862) (lf 756688307798474776) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 64327135158293) (lf 1008926169741606988) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 8707709954294892953608) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4764803079) (lf 139104664527037) (lf 8707745985290935238668) (lf 4764803079)) (node (lf 15100813457) (lf 927848736896958504) (lf 129755660517446) (lf 15100813457)) (node (lf 97926681115943860034904130) (lf 1116978477548535836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1008927827197329564) (lf 828743701672427540) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 5167620109) (lf 3490073) (lf 8707628904894762926116) (lf 5167620109)) (node (lf 128105521160329) (lf 1135023667417153620) (lf 128105521160329) (lf 128105521160329)) (node (lf 99740291179273090748661770) (lf 9298275998224501112872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 12348547128) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182981046451145187346) (lf 3260747) (lf 8707664936990316838954) (lf 10182981046451145187346)) (node (lf 11289920815357025861650) (lf 837748703044780048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843418185) (lf 927843785336537146) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554371817700) (lf 16376389748) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14698111115) (lf 3187075) (lf 114361557975096) (lf 14698111115)) (node (lf 12416639129) (lf 8264979098121896673304) (lf 12416639129) (lf 12416639129)) (node (lf 990909030104334484) (lf 1117005965339525198) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 127552476479496) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 22541666230281) (lf 2105591) (lf 129751768203276) (lf 22541666230281)) (node (lf 1026913085091496068) (lf 900827139535339566) (lf 129756465823826) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 1134992876326748188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12987084341976450695200) (lf 1004411579561197604) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9731956871) (lf 3309861) (lf 8560172045895129923620) (lf 9731956871)) (node (lf 1053937981793255562) (lf 1135043458626453624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 927837188266770478) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3277139) (lf 9002893906963499352106) (lf 1237015)) (node (lf 12013838485) (lf 927820695592353808) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573265) (lf 1008916274136842312) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211049) (lf 6051198663690790535176) (lf 7584211049) (lf 7584211049))) (node (node (lf 86322065875085) (lf 878285499884830736) (lf 8707746011679214305340) (lf 86322065875085)) (node (lf 67623924949019) (lf 8265105198911463276568) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 9298167937122211463254) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 6789140486433576091660) (lf 13872528070710259515448) (lf 13872528070710259515448)))))))
set_option maxRecDepth 524288 in
private def p35243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb409c86a50d3e0c041fb835f06ce469a997d3210d4a1a8c99190e5267a4734025802d0db647ac771832520760c8c99791c2a67b4cf498e91ed0d461a7c9a488f7115e25e49a68045008e40ec85085030a32171c8ed91e725ea13ca9a6d34911fe22e44a388fd116a234c99e932321ca010c2259321263a47b435e86a50d461a740168139268e42842e3846502c2126c254849f033e477c8ea80ad092a04a4296934ba076140c8ed5347827223fc45c894711ee22bc4bc844b263a47b435e81470292469c8f2878f0b76164c23285e7268d4d2699190e50086098c35e9318a67b4c8c87280430896098c98e91ed0d7a4d2402390a1267a06029a4d32321ca010c1319321263a47b435e86a50d4600b49a4933d928e22e447f9318a6474c8435286a3009200b436e91eb0dc6473498e91ed0d7a4cf481d851b007a4c8c9a4c44b0302119c85085bb02924792991c6dd23d61a943518049005a04e48f6869f127e22bc48c932306f2469c134878f06be0fdc180831322cd4d1e351869d0936127c9a2c49723a94cf699e9322a687093c0dd5323a646470a99ed3210d4a1a8c024802d02721b8c8e6844b0dba47ac98e91ed1dc64cbc85080410b8e4cf40f1820f23ce145c0c09341928a22d44698162a67b0124077532fa65608240a2812101cd4c86990932f23864cf437191cd00824cfe1c890a0a67b4c8499791c30d4a1a7c77190e5007640ec99e916726760c0299ed321265a4ce636e86db21ca010c8e6532fa6424c8c8728043239a1b6c19191eaa6471b7418e91eaa6431a9434f8ee326424c8c87286dd23d64cbc8b3933920760c0499d831d23854cee035806900224cac204823ea6734c8499190e50dba4cde18f91eaa66b04a4075533392864cc64e989bca65f4c8499190e50dba4cb618591eaa657081c994c12701cd4c8e036912f04ca1af4991532784ca1af437190e526470aac13c532180de475402c801d2646473499093258dc64392990c05900de475447b88af120601b489782650dd60aac1459321065a459a991c8ff1172251c47b88af12961bac226931d23da1af435186a1093e120423285e70b6616ec2d691e4a6431a7c352806f23aa1bac036912f11ee22bc481805904ca0aac145832b05fd4c7e42487b2a63b1b8487286d926370c648f55319857a09e20d8c49b03614c5e280851b23b6032481d53158a4614b48ea86eb00be11fa989d1e70c164792988c7ed03360f020d8c1b1261b476c97ec0d30192459c81d8313061e47ac36e90e483634c3497e81b1127e22bc4ac844b0d3a02dc013801b093e475424a852309be1cec39a916723d6031c36e930ba0760c5c87252fd9dc600f40208043006e40ec85090e51f62031497e86d723be12a48f441b1836247b436c86e126154c3e98190e48363112c35e84670b6606042e085bb2142479c8f281b1261e47520d8c0270d42008c2d781df0b5a1a7400d80131dc612542f88107047e08140be81b11f6212b4986530f893e4c368f486d70da24c2e872930323d54c268f2860b0b5d4c1e4ac89df127d4c162c391dea6070c441929167018e40ea980c0270036148c292849523a94bfe2d791e4a5fb006c00980c3025206b405648bf88960604850802300263b8c22f84630b8200f401b91e720763ec410580c302fa06b60d881ad047d060636580410b8e119a02dc16302c2003c121818103f6238447188c3117e23b446d822900b606a297dc5bf027a058a97cc7ed033617e297bc247045219fc47689f313314bd62ff860b23ca11443c6813d0b29202e4df88d2900f201c4058890a5e7014423752f1830a1f64977c1a910064bb646f89a313b94bae117822d067a222c1e152e98e861aec0138300a5cf10dc0c187db0762200c49189f313a94b96419861c9edf3dbc18c83171ef53dbe7b7831f1f3102d606380e6816702d400880b2a5c719c4346400989f6002296fc45725bd4b8637b82d5076e01d415052df8e9a034c27852dda2c61fdc8bf4145828a050c11f52cfa59e240a96dcc4d185a4b663bd8540a58719dc3bd85448013002400192c2a5af063c1ec81b6a5ab19dc2a0490d917a24324a9c99712a54b4e4ef8958a5a322bc4a54007800e0004376828aa59f277c4d852bd88a64af2966c94d12b54b2e0c8823e925f22f4497497f916a25fa964c00900024b1e375847ea58b22c44d952bf8daa4afa48ec8b512392536458894ca5871cd426f4905920a278448d52c193c2241295fc453097e11ba95ec6df0bb611ca4b0c8b912c14ae695c90030daa403295dc9df12054ae636b86e320b9233e4cf89c7119d1da60ca819900591d963b4869f0ec9064e0cb819300594ade0c6818b00594ad641981d70c394ace03c82a0a5631094957c25308894ab649889f313c94aae047809900594aa618c8317060a40a2953d117063e402a88fd11f063e40428bac31f061245d2952c7870f0a47c2951c22d0466085a950c49f095a3f3a1b6c26d0d520db4151529d90fa07542094feba53a3fac94f8d7f0ade2d8a94fc5690aa6369a94ed29d1b8e2de42b58d80a53b4a6c6cc856516d54a6e2ae85610a922df27f5c55f0ac615346c34f7f91063db60388075047d00e60288472806300e47b68031006a3faa7b6c0391efe00ec7b64039806600e401f8f6ea5334a6483f8519250d4a6628d851720f5) (ReplayFast.packedGroup 6 0xebe21b83aea60302144a052ff8dae03c297ec03708c53a9e22a8073021a1262481c4550cee240c75352f5a462146c83952d98dae4b1e02780f0a567032427752678cea1da401681d1047d48de2b7855716dd07de334868103ee48a64cd906993d2238a418c259032206fa417c831105e1aea13fc25d020204d2078c26b04fd03b6076801301e10a7e136829e9dbf03242784ac384da4aca4dec8a907c2111a4d0c9bd246e268491449bd937a140c2809076937b499c28d906893771b4c40687289367072c30449a18a12140482b49598cee043496c494b819213ca2a0c455067a1504481c0790931234e41b859f0c39231e4d189a0918701340a2802c9183063c12c83df037d22e602a846e8437040412e812c84330864115821a9163171c09d816284f31b1413c48af8dde019c240481b84ae06fa291c1d9005906c6043813f91f202164f088c680b7016c8f486d721ca1b4498d405b8d7a016c7d8813f0362439413182c3010a44bc29191cd117a22bc4818279095a23e445888c71366206a291c6db23d6016c7d88085225e017437681b121ca0b0c131813f0d4a1a7c188930322ce4c9c17f88f7065622bc481828a810b06c487280850db64c6a042c05b1f6206c487282c304c604fc35e82791182016c7d891cd095a4c7409f808523b6113c8f686bd11fe22e44a3846308ca140c27f85b30b8e16ec291903b23ce42848f28079009a082c9a385f102fa06fc12b80f09183016c7d891cd095a4c7409f808523b6113c8f686bd0d461a842918079118223fc45c894708ca16cc2e385bb214247949a385ac9183016c7d881b121ca0b0c131813f0d7a09e2291c05b1f62473425681b121ca0b0c131813f0d7a475402f88bd115e148c0878087118e22c447c8278917b098c47b82788a47016c7d891d500be1c1426691cd095a04fc04291db089e252c96385230a4a4c1240dc2650dda0adc02e828b010e205e1a487128363016c7d882c9036117fe40d887f102d17a610780ee83631b748f5805b1f621b8c8e6813f010a476c280878304fa32fa09fc037006a4c948e64085a5fa1a8c34f80850896113422891cd23aa479436d91eb09e613c4305852d23ce477c28887811585021697e805b1f621af4351869f010a473437186db21ca47ac16184f1064a40ec02885e711ee240445788bd1306252c0d8813f23bd179e131827883631e0402d8fb1095e1a8c34f92fd09e2148c27985ff263a47b435e86a511f222c44b789b30e261a5437586ed23aa44bc03c802d027206c428891e70c1647942ca85bf2142082c07741b18aea061e08780ea827f4c5429684a723a9021697e86a30d3e02142794115930a27cc46c4085810a479c98e91ed0bce4bf402d8fb1095a06c449f88af1296116c38286a30d3e1a74278931523be13442858d790bba17942c786170b32055c6bd811500b2017c9a241158e0a116c02d931d23da4bf47d884ad036224fc457894b262a134429189411162231c351869d258e475408a8497030a01e404482b7225d045602d8fb10d461a747718ee123aa17a424b8537130a01dc03c88c3047e44bc46c8241056e069c0444085a63a47b42f392fd00b63ec425681b1128222c4463893f115e25e44a5845b0e0a1a8c34f8edf1dc2234c2ff860b25ea4794850878d0b2a16440068187027e13c498a91df09a20214287850d207647ac026820b01d21b7408790e50586021a042c6231af2194c328864b189636146bf8247113219fc97b899d022a230404288dd034d234e97e86a30d3e13ca2f3c5c70b8216ec85091e723ca052446941b18d7a1a8c34f84650b8216ec98984f280b74c8402d91cd0db647ac371930e80b74c84986932100b640ec063916712b24cb202dc45b263a47b402d878f234e1c1428181b123d61b941bc83272385016e990805b23d61b6c8e685e71376459c06380d3269526ee02d91eb12b31b7418290e491a71a8c35085b30b764c2245fc8630ec9179e02d91eb03631af498e91ed26421b6c8e681b10bce251c45c88ff0dba439413193392631016e990931d23da1af499190e50dc6473498b81b10bce24fc457805b23b6034c06488b5a2ce0c4c81d45e78896118c22f803d0b6640ec06288be80b7016c39a93212646439437191cd262e112c05b801b0d7a25644d384df0a4622cc8ea86eb0d36099c2f391672386031c193903a91671a8c34e84bb0929179e1348379234d016e39a93212646439437191cd262e112c05b931d23da1c1435e869d23be12a43c088b30eba21248e185e7115e256402d84df098e4c022f3c6e3239a112c98e91ed127e060499f405ba63a47b435e87350f024c8499190e50dc6473498b84a911661d7442491c3108e479c22580b70046006c35186a10d3a3b7c77088ad123225644bc84e109be17fc29184990bce16bc2d985cd08be42844a28041116a234c1bc91a704d204ec1af831f039e016a2f3c5e70dc6473422591e50b76164c0a0813d234e0dfc85048b3889602dc01186bd0d461a844dd89bd115e22cc4ac894309c2117c2ff85b30b764bfa991d30326434c748f693210d4a1a8c99190e5267a4734025802d26920af499753498f1a1e3c8f28153234d4cbe99190e5267a473436d91eb265e0c448b3532fa6424c8c872933d239a4cbc850803f04c61af413c88f7115e246435286a30096)) (q (ReplayFast.packedGroup 6 0x113c27145938cd21a0223dc44d08f512062268480876310dc1d8428d84ca0a32144c26505110a2e132828a89bf113c26f43b3886e0eca1afc26906bd118e225846288bf112c22f44678896119a228c4510b2511f6226847c88ff113423f459188a216422cbc4510b2d182633586088a5319bc29448f1927a23c249cc93d127124ae49e892a8453268c11448e9934623a24b2c9a312c924ee4d1898c91bf268c46f400f9276003a48bc93b122d240649d8900919b24ec46648cb9276232a490c93b124122de4cb88b692eb265c4ba4981932e26024e2c9c7138925ae4e3896a92af271c4ab498793b6261a4e7c9e913cd258e4f48962926727a4499490f93d2243a4d5c9f3135522ee4f988ba931327cc4c4498593e626124b3c9f312cd24c64f98930924727cc49149bf937e273a4cac9bf132924b64df892c905b274c416499393a6264a4b8c9d312e125764e9895c9227274c489496f93c225ba4d3c9df134d22b64ef88ac92f3277c4bc487b93f621ea4f1c9f510f526be4fc887a935b27dc43d49ab93e221ea416c9e310591a6e4d5869a935326a434d49a7934e1a6a47ac9af0d3523ce4d6869a845323cc11448f191ea08a2476c8f1045122ee4768228801f22ec00748b7916e003a456c8ad001d175e02a85d72795100621a8400880710d42014405886a1012303c66b0c0d17ae33685ea8bdb19b42f6452b8cde14aa94fc55f253d137622784dc89c3113c27044db889e136a2cac4510b294f3e334867e8cf719a433d467d8cd219f29d8c45327614e7e167939ea73b0b449ce539588a64e52972c67325c94de61679378a0b7098482d536b84da4daa01cc45300714dde2299376a69319d49a4537d84de4df29bac45926e94d761f2935ca637097498d52b388ae4aca981c7a12605252e22b894a8303112c0c048b380de22ca76fc4571dbd22be22688ae9173114c45c52f388a64bca469c67311a54ad632a92b48a8b19dc2a242fb84de0bea17fc26f05fd0bf613782fca79b115c01c447188a611c2237c45308dd1866339861888db114c23653cb88a611ca235c45308d513d622b84f489df115c27744ed88ae13b229fc6770a7d14f633b853c8a8719dc2a145a988b216a2150c26d05410a76136829c854709b4151430184de0c022d8c4590b6116ae22c85aa853709b414d449788aa125a2fec6750bf917ee33a85fa8bf319d42fc436f84e20dba181c26f0605126622a8498892b115424a449188aa1242249c455092513c622b84f089e7115c27945af88b216ba2fac6750be917de33a85f68d1319c434446218ce6188230ec6730c39186e339861a8c3f19cc30f46878ce21a1a342c6710d091a2e338868aa75f11549d7537b8dba4b1a9b4c45926d14d6613793588d731ae49bd531984a64c6297cc67525f14afe02892bea5c309b497052bd80aa4af2471c6690cfe266c4f488e3086a072497b81fb01e6035c09653c9834e4f1e4ce88dd93b623729e2c29b05421bec19d53c3866e042408080aa91df23bc11453c1829205149a48ea6a77f010423253bda65e1192493c9db124d4eee3d88465128e27429dcc13b27054ede12c8444a76b23544e853b38dfe1bdc40953b18db611ca19ac891066a08fa9d7c0790e0212629d6c109020a00b29d5c06d00ea06fa232c44b08c94ea600c86a301e14e9e3558021053d4e960c783c0a46f158c91b50b3a16616fc2dd90aca16742cc2e39238a74745042e39098a74306449bf539f84d601249b5869d01e14e7613586f725fe0044150539b839207e29ccc1df01fa08fa9cbc247134a07e4475c93d11d51a0e3348682a72b012c2385393a47a42dc2e19284a723063c1de538f933a27664ed89d8a71b19a4123863b0cfd4e2e37b8728a71301b402380aaa64f1b8c993538786ba4e1648c893ea707112c0208161265e11929c0c45908a6178a9bfc6750fd612242fd537d88ae1d3435d537b8d5600841505379809201b4055537780ae11ca9bac1490b5d4dce00c802101554dc69b3936aa6df444c2da90fca6db0dbc01682f503ba10529b5c06d05414da633986750b514d9e37f86fb11210d76134835ca6cb16f47e34835906a104a9b1c8a5088516b622c85aca6c31b74078535f936e23264cb88c8a6bb09642178442a6b7075410b53598e9a034c180535784a610fa810d02920420c2c8285029863a0c1c8145175863645d29aac6c30e294d4e3bc87750d751186225846096c72d8c06c8c4aa6a34d4491e84a724494d4625684a124b941b681d81a11fe1416e45584468a2f145c836905b0a02420a836c51720da13fc82f534f895a1b0c232506d8a0a145e837906d0a2e41529a6c88510fa20626e7cdc11b9e18a46e3534b9f420ac47f35349832217e29a3c5070a0649129a2c03d26794cfe115823303714cf63648466928f265c4a348d5932e235299cc3cf0f614cbe4a488d79276235a993c05701e120fe35386a9107d2b0e3808ac2a64b4a1c2808509247600e483d5323915609842215321914a21aa98ec8ab04c2111298dc10102654c662189317914a111298ac25d08894c4e225850d0d92118a417c82f11422242987c4550cee19d424c530d91561a32984c809101e224248cc9df123104de3ab87591b9504c609b822f02611a3633882610d194c1612b81c1820604ba0dec1bd045a0702981c1530b61) (q (ReplayFast.packedGroup 6 0x317c44f81aaa86f145ca659437299b0d3461354cb81be31f2a63d4c317de145c9c9834d01be2eb29c9c0df173d2fbe5f794cb17e918362f285e30cc6183433993669b931994a6693931b9145569ac826f00fa151c080888b111e1dec19887470ef250b4009801b0046009c06780b1047e160426084bb098a05fc0ce87650dca17d435d859b0b4619948aa94c72726533628b80df18460d3463c53939b8e32f49c98db2a98f1d946fa93252986531c32094c917de532e5dc93938e1a4e4aa64c5170eaa49c64e39270a98f0d345cf54c3913a50be125942ea64b4c9463b8c610c4e1d649435325913a530c0d5863b17f24c9493554c39b7250de06f85169beb2274a1b8c1118fe06ac6fa5437a98a530c62e94371759531641288231acd530e12394411336273c320889d109e1eb4a068db4a2ab1d94a61915518fa38546e682471ad250328aac665113e45546408c13035637da8aad4951ad21d5c9e991552522446c12382ab184d530e6ed8e0f1c26381c63d93fd1b91530619d833711021de422383e307aa4daaa5bc10104ba5304a5b833b07c6220422354c1a97a384c2118d6d104a10b463d81c908320bac20289311c1e27943ab8897297f525442854bd885e4c5aa5bd4b7172a0974080833b066e22042228447085a52ee1ea89f32973004400d80eea96f0d2c66b54b587ca06daa59c1d508520842a58c2550cae1a1aa57c1d5047d52b641588251c19362ea5694af1b3a156c6c554af8aaa15b46ef54ad97322e042a98b6ca9570204a2354a982de06e2a53c89f0eae208c3148850a94b52947078b990ab2377aa52d4a50ade156c6ed54a5972a155c5c054a38ef604342a141bf831206faa50c0c728ef1d0c17f4b658a9615942ae8b64a6db4db46e6854b1bbd4db62b185691b051cc60e4882b0c561014397d47703f50a5e397869d0e6105ce0848297067905a60b48173005923b602280e683eb16642fc41138cd206149b686828223072421a8245022607d4088811711da23740d1411391ca238446e88bb0226068a9ccc77b2731527e19b8239078952764558688a9371d2c1805499a8ee07e2a4bc75513dd5256a498c7b0c8e3722a49c6410c7a317aa48c06b0159523e294896b92d6267aa46c63904965222a45c19b0bf552269e793d1109d521e495887aa7a722649e95485a75a0cf2a41c8850c39520622c84570c3550ce2cc819ca733043419e41bf8fba0eba04ec95926b24f72049c093037e06f40b992b68127024c04e92b7273200b24b4d43312d151fe0ed823ea8fb21f4440947b8c3e51e611a92d49ad320944118d68a8df0f74223887f110251baa3bc8e9126d27be0e4882513de07eaa3ac479109d51ce0c892f6a8e308d430f546f851e0cf4a36c239078551ae2cc92f8a7bb04349ee546980fa0a04a33c70505cd5196048802ca8c701449d85461808e01ac016545f890614f2a2ed217214a171c8fd545b80d602aaa2cd3d1279d515e11a813488db012c23641ab848e05740d5938ca8ab41a40fd5453829600b2a28c1dd0a45513e24184c6914750ac2324659914619624c2c98513321a0a933c0e524cd51260e49448a89b07440e9802ca897076411f5449883e50eaa23c18303514c5e12e931683574f1c0d55445a58a23e2a21c881067925864b088f2a883190444c8592a87f22949db543d839250ee4128404a8731d0c17e52cb8cea4b2aa1bc24b281950d64ab899ea867261c2f654319156507aa17c683278e06a2a16c337067a1dd4180542b92022522a14c0a304ae505ca13c239036d509641584d50c11508e0c983c2a84320f4310541f84b20fbc223541d8c42187c2cc8664a83711dc3ee9419831217b2a0bc0a3282b095c0965413809a03a29fec755112e191c0e5882309aa21449fe860893df214423cc8eb13dd088e0bf823e838f063c1e141c59132091c32085931336273c4b190691332259c06f875b281a14840fd81fd0a3e214c43988211046207c11181c5038e171c3d889cb25a6269c45684e308f214aaa08c4850d75503e036829ea81b226431e875b27a74f4c2c9540b8dee0a7a345c6db08d5196612a86590d15502612a92e2a80f151c986540583ae187aa01c76d0a5150063808496a7ff08d409753fd927627b2982c0a526094fee0ae81f8a7f3040419d53f7a45207ea9fac01b06014fce0c781baa7e307240fd53ef808a4fb606480eea7d723a40fd53e9915a24fa9f3d06911b54f962c093e384be4b8a9f0c2550d114f7e03580ae9393231c4e453dd8ef60cea9edc101015d4f6637b936aa7af25fc4a253d5939e278a9e9c85127a3273c4cd53c58a8e164a9ddc94711e54e660b481baa6e306140d3536d917626629a7c253088d01ae034806b047d4d1e45b88f2a68b1b44394533d84b2111a99dc229135d4cae00d80aaa5fb1b2c9dd52f7890617ea974c641279d4b9e05a80e7020a0cda814c40513f724e44d248e3848e238a4fcc27126d922f636588bc93ef19a497b49f580364cea4f9c26d278927c6136937083ef091c0fb49e9a16649024f3c31b205119fe44e867e93c309bc97449df8d9a4c7a4edc3cd25cd274e3399398938f14249a349b38a364d124d1c037269d11ce22b8472932f112c99e49038cea240a4c6c44b25f924f633589b284f3098c13c48b1808a4caa340c04111610d6e134835a89c7) (ReplayFast.packedGroup 6 0x266446e8931034a10140ae94ad1bee35344fc85a105ee4aaa1d9c24b0766311c63e88250eae1a0c9e989990c4618a44988c75080a070c30f43b384961904a20899d1332266c46e89271262273ca1e8d711a3a1d5c6ab8183034a4f4c3d2815710e20e7c1aa83b2938f20940e490288c1b24c4a1e43b1879a060c3ed83b083570974080821b29824c6ca5e860d10fe2204455833d0356271c21f84231ae54fce18f831920194f1e18f83191ffd4a9e820831721d135ce03692a70982012c6b9846f0d3a49ac15052a7a6b24a9a9c9d11d062e421a953d2a7026f04dc708875b1b8d4a9e3b2903d2533371c1a68cbc938f086c306810111020cf4a5e83d526d61a74353875f273e429a17ac26f05ea514c20945178a2e271c94c922aa523072420292ad109949c638589da9a9b4d641378621019e076c18086b10059317e6a68d51298a317c6284d4d8eae529c42888251a9945563ab93d2a14f4a9c701c319062e41fa6abc75710a531fe0cd85fc97ef18a45d846ff90464f4a236c24b03510c9e3ec87fe8443060ca6141518d4e0c020a6c151029a08fa0d5c21b02021834440833d115622a4441887d10fe224c12e94c1263652f40d58327085a108c21e9359044202940ba85830a8a4fcc5614221a6b210648aa8101067a01b417585470dfe35cc2368bf70c46088449b88c70cf508862a38d73044231fc5ed421d843a091c5d1943b176131fe3b28bf9207908862a391551ae611b403e824b0b26267446e946b04961d9463f90830442385470183cf030a530a110c2211aae1d6c81e4221904a101411081c903520f3c63e508399563374a1e8c2498ff1d9463f8ca70eb240f6937907f0a0648fa63fc76518fe1c345f78759058e47aa63fc76523d241f4936928b079e14245f74bf784de186430f84590b4208cc067802d0782011c1be85e488db198c5fb824b08da31fc34189991262373e6e78c778c7a18fc3138c769b9f329c1a68dce98ff092c3b28593133224c463f8ca7079e47bc18f903c98ff31fc93885169ae7130402580b098ff1d6c3ac8e0b18fe35cc06f873098bf07242024bf78eca35645ed8bf717f336dc3ac8c1097ef420c94891ef058e4e4a5edcd5917b51bfe9ac876500da01f42a3939f26d62b0c3538545060227e42c180cf0cc6130411f817f08da1bfc6ac8bf717b72e9c5ed8bf9048e20946db93d297ef145c18b831f22351bfea6183cf079a328c6528c9b193e18a4a64446d8eca50dc62f8dd10c822fba193c1ab043604043068881067a01b445588a9110621f443f825d29824c6ca5e843f07ca0f549b58ac30d4e0c9c9ad86ff17ee429c23646ff8cc61bfa9adc9f903c208fc209814b033a3fce2cc85f493f34d641808023019e274ca1986208dff1bfc080833d26d61aa43538ac30d720f1c3b2806d00fa151c4fc9359060215140678583047e13040bf94c3286e2fba37fc101067a4dac35486a715861ae41e3876500da01f42a386230dfe27e49ac83010a8a033c2c1823f098205fca61943729263742193c101067a4dac35383270c461bfc6accd590c7a19045d34d5997f218fc5d849f984de040417a935b047e104c0a5837506ee27e402585e4864f040419e936b0d521a9c56186b9273e1d94036826f1ab20bd4853935b047e104c0a5837713f2012c7f9832702ae17929adc1d903c200b4279809b264b15142c150a783aa2fda7f9c66303c208fc209814b06ea0ddc4fc819d009616642f143279fe602c402383269fe7026c1938df582d600b26acc7650602008c067823f033a17d42cc8bf70cc6356418e831b21050c9e8538ff3064e42f25fbc179042106ae30694bd2636086c0808881067a22ac441887d11260974a60807d0a8e06ac2169357078e0f941ea939f26d61a9c37f86230cba075c108823f02ae0dd40bf841317ee37d4992841d18220d345e1532597c20d345db4df58eca35666ac8db7182237263ac8bf89b6f1d6c3ab8bf49ab3414418b90f898d7303c1a68bc097ef092c2c993c703452fbe6e68d5917ee37443ab8825083a092c9e946ff842e4d6c236c1d3060106ae98d821b08da1834a5e87651152455445588831126097408094c100fa151c3328c6b26b21d34069842309e610fc0f083c707ca08fc6fa817f17de1bfc6db8bf70356317a5f7d4c317de1bfe37f9299247531ae98d821b08da183445588a9297a31ac6e4446d898211b2635d4bd0c1a22ac33287652636086c45491550202220419e806d110621f403e854704ba31ac1e3843d07ca0f546fa939f0d724dac56194c70d3a1aa42a2817f0faa160c11f83a10136053c4fc4c6ba97a183445586652636086c45491550202220419e888310fe224c12e94c105d6151c21f8419084631ac05285830a8a2b0c935d3a5031e0dec0dd4c6b9bea31aa8aac4c5052d37d60a2804702f937263328765286e37341a68cc098d71d946358bef04961a0c4cc8931194e0f3c695d1eb063e40ea653ccc3194e50f460e4c6b8a2e271c93586ff8c7a18fc31b8c6a8c1b0974080821b298201f498d8547297a11142238419085a108c1e38389070e0e141f283d507ce4d648aa833d0d7201b49b58ac30d3a1a9c37b86ff0602004c058858109821d8430686651b92532ca63817f13a617ec6fa93251a5618f4a644d2b97de060c0c28d2aa99750dc6e68db717ee)))) (q (q (ReplayFast.packedGroup 6 0xf541f3887d11062f5c0d2492b8d060ec449589a497af1ae4137806d26d600b435381d106020bd411f41a5834a09fa4fcd4bd04ba224c44f889d088e0f9c70a4401849619e412e81010356031c5d883310502024c175826f01ae52f44fc89bd07aa05cc223843f10fe21f4441841908464d64180869f0d624b1c4618bd3008a09fc2a3840107824c441cf817f04661e94341899d133227644988bd717be2f6c47186230c3e373a5edcc2917b631c25efccaf1ac62f6e1e7832697af32046e88d750c7e238a200c41904960d541dd823f03861a0c4cc899b126241a42008d5b189218fc0fd4bd3832600b41b183c097630cf444084451747108ca1649f9812606ac063826f020209744fc844510fa220419e86b9174609fc022806d26d600b4353830103b22ebe1b384129747024c12e89f9088a22a4a5e81a58a8e06924fcc0930356031c0808423285a239e18086a707670a840e7c01101dd06960d28cdf069a38520d2c24b0d06267449383b1194a0d346a440938356031c06b94bd020209741f1946f088e10fc4498881110622a420c842d08460cf4180828105260a4434f86b1034a09fc2a383b30126073c12588c313f2087402782e90e0a2e8c6408e151aea378c6e8875903921db431f81fb0f1227144734ba38496276c3418d1f188234c44cd81c90c7e5152461c0c704de230a4fcc24b033e151c06383010d5e106410e8015009e0dbc174839f0e0a1e944fc94930b262fbc4cd89cf0eb6214a4fcc24b13b61a0c4ce899b13b2273c3fd8871109e190431e8c38843b031c07741cf8126069413f81ab04ba0f8c21f84230202111c440833d052610b420c88a910fe224ca3794bd13f2151c06383010d5e0bac174821d01de0054026836f037a0e7c6ac8bd717aa1e940e78d5693f3031c216827b01dd08762a380c706021d0c357869f05d61c9c16892bf0972126c0778015009a0dbc0de839f1ab22f6c3d287d517f216cc5d185cb0bea073c4298bb117ca300c0c488e2839f27b44f288c7126208742c940938356031c1f1825d088e22a421f842d0202220419e829308460c0434f81a504fe0ecc3a186b10d5e0a4414093590832220c43e887f1126416ca37826f01ae52f4a5b81cf13f20054026804f00a20dbc2c182e9073e126c38284b90f4a1f540498137175e188430c85f50386188c6098c0d18162f7c5e98bff17f6214c21a88250fb619b43b693d498272f7442989eb13da27644748beb187a090c0fd4beb8fb60f343fe4baf8b66172c5d18baf181a2f764ed8d44975f2ebc4ed8c3d0c8e34b25d7cbab0c8e2fca5d1d11b248a42f47f291ef237e1b3c0d093b893f30c04358826f005a05346a641cf84ba0f8c22388a9087e416c0d594b7018e10b40808881067a0a4c21183010d3e069413f83b30832224ca3794bd039d24d631a86311be1073e06383010e861ac4357869f05d609bc331813701de0054026804f06de0e7c3d287d5012627e461e8c7918e6311421b87db039e24d24fccba313f235046a28d3327fa34b24fcc4370fb627e47088c0b0c6a0f348f74ba39c123594412929093f3072c49a8d6f1aba4ff46aa49358cd620ac2028931126627944f1884d0eda37721d9c57d01de1c9c02782e8834b09741f1844710fa0404440833d052206ac022843f0846220c06383010d6209bc955814d1a9a029c094809d05ae51bc9cf80a30e860a0421684191152224c82d80d7297a0cac1d981a526da52da1d9c0a7014601f49ac82eb0766304c5d18825175e0724a1e8935126e24c446e88e913ca27e442881fb0eae090c6054baf987a2eac63c8c4f18c60f343ab855323c50ece1d98baf17ba2f8e2b4855118c92f7696d8bd98aae31425d7c247174a2ebc32093cf1332266c49889cf287a317c2b48d66975f365c2b48e0a974b091c0e5862b0e634fdc9e743b38e62092c11086831332266c4989069139e2e945d78d3f0766347a5d7c641287a07ec0e58d16974b310461d94a7187d1cc63988baf174a2eb4385875724f52ebe1238641288226644cd893120d250f40fd81cb17b91cc66048bb117ca0ece1238730835752f4080825d2636086c2a3807d29820bac0d583e328de505c053844720b610fc449887d1102220c4548419085a108c19e939f05020b5c0d283b317462f645d88beb18222f94123870b03921a0c9f98999133e24c44e28bae97b3092c11086831a52310468f8d491332267c38581c9126227149f98baf880a21cc3c44ba39c2230346a292711b350ece05394170a8e0ecc5d18c3d175631e49388c4e9747029ca0b807d0a8e2e8c4128baf174a2eb438587570eca4e4a5d7c54704960884a068c38974730dc1108ba28767029ca0b807d17c60ecc60982470b26266c4cf89cf138a2ebc4398c4718ea08845ec870b17c131d6689870b1a3508861e68220988f4fcc3c48be113b6346a609cd4f1ad62f7c9388d188767188c3208635076635925f1d41705d62094a1e8935126223744f28baf0c8227e25d7c851109e4f1c3fb93f293f301f431186350766301469d8243079a511a1d9d3590132023c1378d4d0c3e11640a680cf2555069617581a51ada383c7098c7b104a50f43ab893113ca52fa0d2c1a517c62ebc6078c13104a091c3209154834b4d6404c808f05d609bc03e824b076632046a58d7515fe060c0e48683133a) (ReplayFast.packedGroup 6 0x10d4412943d0fb62eec0d2c9330cde27e2045c25d0e5e04040d580c71762024c06b94bd034a022c1f283d50406078c12389c117862efc5168a2b113219045eb81c5176e108c1d9842114a60044017804f00a20a845dc876523fe1b9c2b1940d243a43e4361881f104209e448088f497af1d545dc49c184ba022c1f2872f034a52f44e08bd70eae37225efc3550f4a0e825ebc08b07ca097439781a5297a36dc60849c18406091c0f1808b07aa0f9412e872f034a04040d580c71762024c06b94bd069a303c608889d0c8207145f08423076610845298045009e1d945ed82bd21f10ece37b83b28c1b4dac963938b17b5080e04583d507ca097439781a5020206ac0638bb1012652f43068203088a10b45eb4203887a270412e820317af0d345d64203910621f4063810101ca1d940a88bd703ae0754101830118d61a7c963938b1b6e2f6c3868be1180e1074314921a97b73f9c15d911c8c1b022c1ea83e504ba1cbc0d281010356031c5d88093297a2f0c5df8b9f01ca10b45dc8765088a18f43aa815103aa080c5db841d2435022e12e872f034a04040d580c71762024c13794bd088e10fc43f888308460c0435386b113de022c3068bdb275604fa5edcbc30eae2efa306c08b035609bc063809304ba04045d8844710fe10fc21183010d4e1ac44f7827f0a8e1cbc21684191106069417594bd0c1a04fc03a881a8c1b27043ab860d175927061a68c108c1b091ca208757133218345f0408b835609bc063809304ba04045d8844710fe10fc21183010d4e1ac44f7872f0d3e4e2c963874301161c1e383851e8117022c123825d087e108c22388930e5e069404981ab01ae52f44e08bc3176e295e32081c4938306ac13780c7012609740808bb1088e21fc21f842306021a9c35889ef085a220c0e7813e934b1b3c232413f91864b5c150408b835609bc063809304ba04045d8844710fe10fc21183010d4e1ac44f7872f0d3e4e2c963874326b210b420c887d1126069433482eb297a295c0458707185230646128b9f086a209409f89c110e6269460f87f313f31db44f149ef808a01b45e9936a934b097421f842d01263094223889304fe151c43987890eda307a439c42326b210b412e81010356031c5d88331012615140778ac3009a4b5a09fc8251266273c2028851294e070c311861f1841022e08791f121d20af46128b9f0e16306c0528fb5006a09e409f808a8e5f0f9c17ac8a9088d07f60e4841f0e5d071620f89ee834b07f40d2824b0356024c17580d713f2071452b842105ea0d3443941c593f226940fe81a5049619e412e81010356031c5d88093297a108c21f83d5292a071452bd4cd18f9071644c80c701ae10845298011005e0114027805105421d9413f90f923fe1bdc90e8fbf0a8e098c367844b058607146604a538d720974222826f020205440e181d903f600b4834806d13364f1413f49f9934a07f40d2824b033e097408081ab018e2ec404994bd01ca10b49ab8765088a0f5443e888302a22f5c0eb81d5040609fc6b483010a8e1a7c96389f917de18a46e149f98c7a503418a911a934b07f40d287570eb63732397c72f287921ce63e8d710c8250f40e4872e8e0f0b1c15c911c85eb22646568c2719b619043ab89ee83fb069444c824b04ba04040d580c717620cc404982eb04de52f43f882f503fa111c21f887f0832108c9ac83010e661a9c34f86b10e864b1c9c583b302e62f4c017804500a209fc2a386831332266c4cf8931139e271438383cf194e420c31e875527a6214c43987f70f111c1e44c86831336273c4cc89310a3e329c841863d0eaa26948ee91d121d24f4c42987090e0e113c45e8263103e269a28fc51f05920aec873451f9f660af47c641fd85ea069444c824b04ba04040d580c717620a0404982eb01ae0f1c1ea89f90a3e108c0fe49f98496060c1d88929118e237c34181a90a8e01f413f451f9132147c64c8c9b182e328c31e841f292d147e28f89f914a630fc20f8d1a94a71c344d249f99a2a107c61c49a5913218f42b18755279e258e4ce899f13b227144d288028a3f147c3868963187230dc31e85630eaa20949e94963913219049e7899d1332266c4ec8931139e200ca1e88711a2a1d54428451f913230fc68d8641287a27ec9e741fd84ba1114441887d10fe04040d580c71762024c1ea8ac3078e0bd40d2889904960a0406b94bd13f20044022804f05421d9413f86a70dce1bdc2a38683133a249c1d881fd187e328c69784210eb648741648fbe83fb092c44c8683133e27144cd896320d226744ec86790a3e295c64d8c1714a61d6431e842103fa148487c921d1f7e50340ae89a30d9e207c41093ba8a3f067c386851f0cca4d6c33149f98356031c17a80ee8a3f2014401851f134b21dc3c4451f9092211c90c42f5834a2264125825d020206ac0638bb106620a04049826f01ae03942169357088a0f1c1ea887d11061ae45618bd704fe151c341899d1332266c49389d91312258c1d8851f02a2070c0e881d703aa07fc9ac83010a8a1a7c35792c706de0e843d288050e1a327c64c8c9b193a18a4a1241518d72220c43e8f7f047e0a8417a81508a3f220c43e8d2f0eb618f428f84d30a8a34d426a8d3d03ae18847bf8401829a00b20d2c25d020206ac0638bb10502024ca5e89f9080203942169357088a)) (q (ReplayFast.packedGroup 6 0x18ac31a8c0c9be312b42538f0b1e3a124c24880110d3a11ba6f1c6750ce604e409e813b1c9638ec3d085b09b9f217432e4d9b8cea19cc6cd4dc98f3a4da26dbc2110cbd366e0a485aa99b31e3c09d8465127e25244a2891911ae33626cbce4b1c7635d622c93029ae72504962894911961bac02f8713069e021a6b7c6730cee35b63a084ec9ad301bc24948539132214a41ec83d03c210523cac795104a0d7a6b3c25907e6111a626c26d04d60b8a5fbc07928012f8e33486390f5a19fc9c787fe97b310ac41a4bab97c62f646264ba997522fdc5d54d6584564ffa6b1c3f70601356e033828a89c302f428384e09aab1bd424a48d192f223426a5c58f0c46352a6a7c8330c31352e30c86010a0e36c26a2c6011b6134fe3a187629a7b1d042784d31862e012c02b8f949a5f0bfc353829e9a5b1d3427940b9817208a2694c1d70c412f961618be49a3302f439a8d189a3f1bac253805f08fd34761da82a09a33142426f4d17a7e64a2a68ac8d702c1344e3e7886681a30344069841498ff1fb463f4cdf8c164dd266cc9bf06be1a04657c41f0f6532b61328285050e4d1a05fc85f017d23d60a087970b2903ee07d89ae817f1b645da406186be248447a400f84ca02fc030800e995318042ca4ca7928e0602652c1a1095a4e0a650c023002a03aa64fc015004603a264ec6210cc5326601180ee99031b443934c7b8b7e1e3498f4817810e205c1454c758fee1ec2270c60109c1156e25786eb00be1c4c043855b08fd31ae3758c6a98e3021c9af871298d7128c632c7870e2500262928009259a4b2262fc6eb0e25313e2928b7e9893179ca158462988f1b443b14c45806e11949808086987b1a9c3af4c3b8db21f54357875e98734bb40d34c378e823b7a614c6d910ba1f52613c9bf0f61308e2e393b88113017c0444c218f3a05242e985ac9147228c2f34c1f80be06840444c1ba58a1c4a181c74d01a60c0a60cc73b09bd305e00893ca9827240413c4c03802a4f2a5fcc60118b12fbe4bf895097cb00d413c40fb8cde03ec1144bdd930223fa5b2cb652536361c2a78b6897b70dbc1cf4bd78e0201e41514bc38e82252a5e0c4b7272911ee375847a977b182c4a54bbb80de125a5dbc6df0baa00e25dac7410ebd2ec6025846e973f21043af4a658f1e04ec532835d123e246446a89cb14d34ce40b04a6587920f2c0b093b50f61294e06382fa945b012c261846e9457012c9e549f98f3a4dd24f7c435104a26aa4e0c26f04da0ce24b2c82510a1249636f92f2921f1d0c3af48e78466188245ed2d50a861394a084873832206e2410c7d9030a17b2383c04900591ae612680f5291e1a0a306c259087d148644c9488880b03f407f802c83a7195c45393e083a3074c0e88403812e023401643b383922094201432984c21a1a17ac8990c52164a101c58725c5070e4408f7f067906ae12e81a587e20bd20b9c33d285a2204958415188420bb4a1e408b84ba04040d5808b06760cdc4408445088e10b41f194ba827f19040fd4093830a1f642f5408b8126022ca5e8173026d024e045825d0e5e04040d580c71762024c137813f02a20f94223905b087e21fc66a8af708460c04353869f0e8627bc963938b0e0d054609f808b012605cc0a88cd482e7097408081ab018e2ec40498a2a82a352f40d5825d0e5e022c09f8101018e2ec4140809305d6035c7078e111816225452983d51a820ec4492890f02a2108c222888307661d940b98421138231e20b9c329057a48720a8c0c705d6035c1808d6b0c1a107415e8328827f022c12e872f020206ac0638bb10662024c175826f297a05441f2844720b610fc43f8883083210b421194b706021a9c34f86b10e8627bc963938b10e604fc0b987071952069466c415184ba04040d580c71762024c1018a2d112e294c1ea815111ce4c720a8c08b04ba024c3978151069a335a0a8c25d020206ac0638bb10126080c516889714a60f54045828101ae52f44fc844511060d345328a6919420ec4494892511d2259449989cf0d7209fc2a38765080a0ecc5cf82a10d3a1b9c96381c302a200bc07292991846191c21088510a42214c87c921d103e208436189a71179070e0e181d503c2308c6688243084218d40fd4b9f9106004403a94af01dd1016175830119521a9c412841d054210140e18f7e8d731ae4063826f008a01b49b58151005a1a9c0ec83008767040412e92e1295e0eca306c6a70d3e1d0c30649f984ba04040d580c71762024c1018a2d112e27e452948e7885a108c47341a5904a10d444b8c2319423314a1e87db0349278e49989e294a7022c12e872f020206ac0638bb1012609bc06b844720b610fc43f842d084652dc18086a70d3e1ac44f792c72716294c6118ca9048607143238cbc94a70f3c28f4a2d8116024ca5e8a2d20b60d3466c4a2d8406022c12e872f020206ac0638bb10502024ca5e83d5145a0c04211931d088a384c66c88930e1a2f72516c08b04ba1cbc08081ab018e2ec404994bd0d4e1a7c3a182a126d64b1c9c5801101de10b498e8e1319b21c345ed42038116097408081ab018e2ec404994bd04063034515d31d20b627e6216842307aa239a4e0c0e503aa0542101c34d112e022c12e81010356031c5d8833101260bac3978bc1177a4c7482d8419085a108c1ea8b9f26b22edc5618bb50a8a) (q (ReplayFast.packedGroup 6 0x1612601c3111c712b3e35382fc92c3101c1e045ab913a2e92276c2cf015d056e27c8da48113153466240318062022478585c71ebd022604485b31c95022601885bd1e1500c62d980310d421b7c371936901123a642df8e86811300c42d986a126d21b7c7a286db1fce056a018c5b30062012c9d8803901123a340adce4f064a3d6a044ce79006216cc9ca84c111061c1402593b109da00e44af844d1c16223433b881101121b047968e4f1e763d6c29287810e6a34646ef87a9159e2582044ceb1059e4c9a018c5b312be19d433991bf1b9200e40188c030b5500c60188e230b7e05bc717403182ae00c42d984ed1d1a017c253844d0d8a0b0c0ad8089010a23e4780415b85861b14131815b0bce23dc4568f2d017a393a7a2d1dd1ece16fc7a251dd8b8a16e47a64dc98b6647746e48f510b8a3d7a8eecf510b723d028dfc5b326ed2ea63388231046e19cc1c987d1042a2ea27d9c6710cee16127b2c20928253cc621980ec9ac7246413489a706be1ccc6b14f238d8a0af477a94450bcd3c0616185e69d230104232893f123204ec1ae83b12705197e105865e9cf70b042f34e3585a64daa451d2bb118916d602188a2864339b475c803b1eae19cc7838f011d0e38d45e192bd1f663a0c73d8e910d8613fc2da832108bd3c5606382fe9e1f19d433b8d689a8b16d427f8d449e033c0473692bd1e153c067808f570d8a39b4783803b0ce6010c72785e7178623fc4a3846308ca3ecc78785b51ea13c3e7a284ff1e513c1e2e98d9a9e030af47ab4efb8db64bca77ac6c5057a3192774c6730cee032427a4eb99d7239b2764c5251b113b1624f8f0a9d871bb419683a705113ae61c58eaf8462220c2234e79910608c4706c393071a110a475c6271c1900ee01d8d6f11d527862e58dc891d73d6c4f0803a90f723ac43d4e0b8dda1bac4af49e19c120c4c76048f18f1a1ec2106c325061e3b1201dc3170075014e371937680770c7c7ad88f10f4a00ec73681eb0ce219cc029831b1cf20834431866280a7222411b888d00a60e4436e80f106fe104c3d189e106360c2475a49e1911e08f43a182fd13c20a4c19e47958a4a1e526f7c41f06bd23c601d8e6d063637bc47883971cf137be74c83911df5370e0f188410cc1352e256898c99771bb402e82b705151976361865c97eb19d433b805f00ba3c8c9d78eae91e3083433886730bb22fd2004c4a300111ed63a183008cbb118c0f9c4a91e7507ae2e68d9a82df19c433985d50cba23c201dce6d00763d443da8f2d02de382c441888d1022141c3398f410c02370a0b7cf5100761ed479685071c163d5c33a86731bd6352c7af87f51e8218046f781eb03e636ec0b7868283e719cc33b8da50a4a154478e8eb91af905be33981eb078e267446e816f26e22fc20b7c67302de06cc62c8e2703e63bcc1f7839119760b0c74641eb83d6092c62c816f17e13ae606b823d046219cc24984b31c4e3cec097811916e937be33886731b7d352e7af88891e8216dc6a54deb9ebe1fdc7714c0980260c023dacf0b111a00ec44188111ea23d5c7af87b50fee3b8c18b838b1d1926ce02f849f0d8619c433b8585021e31124afc6750cee3ab49d78f1c91eb01b405847b59ebe00f436186710ce617046048945137e23d42ee8deb1bde18a43da48f58b821b0c33a8673029216c43c587b08c6301549d8403b807639b495e8f5111ea22244af89b31c95138633886730c621382725cdc91e8126ce2da8d4a92bf141c6e480d7111219c411882370ce63c1c3008d4b1b7e18e431d8dc518b2085c42f8f15072e0c9473d48f59b92035c7948f311e0214642da8f651e6e19c411882370ce636c46d986290c5636e462a885f042d138631d8dbe807739b47a88f570b66176c2e9803b11ea3cb439d84e11e0e18044af44e18e76141c361803d08ce24fc96984e1072e0c1474348f59d723aec75e8ec30d8600f43008e4b127e25e447a83831d6500ee2e985db0b6600ec77489b31e0e3c0478786010e6a257e270895f12fe23d41c18ec8936726cc19283971d2126ce22589b3127e4b4c77a8f2c9ecb0c941cb8e829deb1cd42708325072e3a1a774cf571e6e3d947a58f150a061804361803d08ce24fc4bc88f507063b5a01dc5d30bb616cc7ab803b072e39ec7488e871d061b0c01e8c090643180449f897911ea0e0c73b403b9eae16cc2ed85d300761b1419091bf1dd23bd47778eed0c02302449f897911ea0e0c76351bf8db2217c4875155a68211826dbc6730cee4aca4c7c7fb131727644d649398ce219cc42e866291e32edc3388231046e19cc95e8db68cbb218432e479580ce1bbc23f4607825a1612007c78f11ae1b2c225868102761ecc3d8824303961e541af835d0c6a181c20f81831316263c493893911e20ec4007943ca17b1a7c180502980de4c3a7f3c889110619c4339865d0cbe083c4334fe58b9e3722249c6750cee124a61ec69d1879373e33886731b9d124e03784b709253ece42e86710ce6176432e4f8d8db6175a725c50308cd38ee2608bb09c1717446cd4d159a2a2522704c6730cee034c3a684f497eb218433044ef8ce219cc420866289db19cc33b84ef09da004c34f93ca97db152c2ab8bf481f32fb42b18bfc81ef03dc07c88ac9bef27644014c0d8cea19cc6ba4c098a32119a5d4cba9181a30143208c08981b) (ReplayFast.packedGroup 6 0x1b8c8ff838b2156010435e86e12442171c2328945137e24fc48c8ef91dee1dac140929924d646bc3c7813b0fe922ce256849f11663efa9a3c06f0929001e37684a90e2626c44db92bb128e001c2314e9192320d7a3fad2fd06be0d743d987f50fb63a444129486a593221c44092c8a67342748d1917d22be06043c7813b127e252448c88d706be106c34052998d3e0dcc94c52db871642ac443888f11020ac416492db227d4c7e98f831d0636403a98fd001063e43e2982ccbb05163efc03388b3a40a14c4459529b8d3e1a7494d5303869e111412e8b3708422c5296dcfbf00da27c468e83a5235e4b5e09d8262a59b221c44083732593104c95ac22b08894ac64f8812907b24de240bc05d127e25244a092bb11964b1440b4e39910e0344208841305fe07843bd8e38a5370cc414f801b05fd4a66443841108260cc406782fea5230cc417e4d639ac624fa938c13b0f1e0182935c6a10d3a0ed468e801d06dd45be8b7831d060e46428b7d20f061645ba2a0cea70a8132963618ca48227092c0894c758d8231d2761c2b11d852f8e44a8be28dff18a437f46b98ab21ae26abc8971aad04fe123813ea4af2264a46524587b249aa913c2492955280e1a18a0281c31b0c07049358c5624d2911c2592969070e08481c28cff19a433f521b913a276a8dfc6cf237d138632184e0a43315f498243b3883e0eca4fcc2472881268e22589a293a701244e945d38ba627e28f7c8a526b9477633992b4a37f010c23150b584da09bc7f3d18f065a452a7e8c22b046a04ca501c3411405352e3618d4a93eb01449f6451f8a3e0ae41638f9689e7182c2794069818e01a403689f5285a0bea7e6c1070a7d39ee36180431cf53f263f6948a9f871bc43798890945b1b545164fc18daa4bca780c6531e013d9e3ed83ae9e8b0b8436b82e69e0f031c061833a92d7164c4b5852a9e0316647684ee9a4da4a14300927c9da3075c30e425584aa1a1a758c24f295139e635586a30e4d392e72584ab094a4892725cfcf093a3f1a71dc233045a084a71cc74509e938be37c84949acf222c33a81990bf62dde039823e8aab4a6c6b38b770aaa369a6b3c56b0aa22dba654cca90ad615a42ae8b78995332a45c9855f16ed32a62b685611b8d307e162851e97532ea408e811b1ef12ea67ea811720e528e66548a39183e129c5d44a39995228e47e184a31f9132a66b38c1f19522ea26b3ca391f8132a660f84af24452ea65d49234983f12ac60f4c6d893e12a4881428b8dda0a2a60fc4ad0942495a5d4c4af094a489a51cca391fae127c7e64a39895212747e84a3786ea0dc410a49d385ba4bfa4c5c677020608fa4c2ca3714721aea4c0c99312f92496334866d1bf923ce31d90b4919b1dcc35d48b7910e4b523c9c26129391e4606383008eff095c4e984030ce651fa34cc8a91acd1a4612984428bb71f2c2ff42f5849a156417a4595848e07ea2adc4fb090314946d442638f1e0d720c3c89d0496261404940e1893e4efa05bc231046e19cc38280e11fca02dc7278f410076055c0b782131ea207bc0c38f2d1c1235bc76083131eb5061e300850718b1056e33886750ce6315c636862718dd02de07080510dbe4f2c0708bb71ea236dc7968fe51e82180436f895f0b66176c736813d124a056c24d8f3b1c76389c01980b70d221afc36285951eb63a344c1937b071a232c1528c1f1dc502de070895f1b6e3cb47f28f41016e113470581870f261ce4479826304d23a341c08ed4830f03842ed8e6d0dbe257c5db8f511b6e3cb47f28f410c02056c79d8e3b1c4e00cc02f8925093602dc4db88ff027a16cc70c87a51c16199c0c38595130625ec16488cb129a1c543898c1f09021f6444d87ff0efe262a0c3cfe51e821e4c3c886910bb639b45db8f511b6e3cb43008e190dbe1e94705823b0462199c492849b02b63cec71d81b91c4e00cc16487150e26226c3bf89ad13b21ffc2f381a117523a320adc6730cee056a05bc0e11fca3d042ed8e6d027a16cc5db8f511b6e3cb430086df12be19cc33b89810ab61a64492849b016e3cec0adc52502b502de4648051089a38ec713805f00660b2445b8087016e061a2adc13d195103864af844d1c1619cc33b87051d8a3c2c36180e100763ae473683211e0e156c7278e8d1eb63d0476a826300861e5c46689a7127e118c2808e23a5663cb2466c7330e6a3ba4796455b81c20e0c73640e19e161b0c4af8ec5006201042328949120203842ad8c0d0702233409e8e8704f20b041bb8edc919b00c436193828ab7257c0708f0b00623b1436193830272156c09e813b1da1156e33a86730f3a16c2070c55b1e1600c44af8ec51c462784361804108ca25049628949119a3d44717878701c23cec4d981291c9e02ec05e8ec11c123cb2070c0410f0e3cec4d9810f0252393c0f7851901c1388e785803112be3b14361804108ca25049628e231c5f382c3888713079e3b8c1c682bd1d19388e7a08f0b02ae388c2ef8f510ce61e0c7ad8d451ade3cb2711c55b12be3ab423a87051c46131c036888f047a19c433b87831eb61b6442e875f0b121a9c3a180a706760a7a711c6710cee1e1c6e4c5831e7526ce33886770b11156e4af84750e0a133478580311d8a1b0c020846512824b144a488cb127e4b4402080310d86257c71382c91366156c79d45858252))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc2044d55a606355434f900727e63c548535007a5420b926aac2072606034434f869d1aaa4ae43be843b2602254c78a857d200d4ae60458206a193367c3ad8d808a97152c65f50078a62401c86b8cb6a00f522c164949322393ff603c829e9f133e241588f969aab4c0c9d543b780ea0eda661c9e722012dae3ab87591985081e98180d10d3e1a746aa90c90daa3ff4803872305aa2dac9df90a7040e102678a93f2840f1dec1038408a207221c447888111164b8419a500781a24c0c8648ffd1aaa2ccc8818f95055e432a7fec3e306961c146aa869f28fe1dec9ca8793197e4b6c06e92b9201e401c18592df1ff94e561a5947f0ef6331c66a85590b12108ca4750c981a24c0c9da83e321914a8619893f2a193355459990c90f264b6c9ca50c99aaa10ec95090c8a2074a6c9f950c9a8fe1dec5bf832b261a2e4c881849b26724322881d47f0ef62dac7f59102a76b034498183e327694fd61c486e4a76b0d2c6aa947f0ef6331c9da85890f264b6c85353b586964c3466a8559221935569da93ab0e4635529f9d1170616436a9dac345069e4ed49f986d50b0e1dec29893bf16794e5668b82c91edd435ea4593950616437425390d6a7e70d141a7869f0d3a223c21d949707e20f7417293f527fa1df459e82a3169614cc9ca8011003601d438593f327fe08faa4ed0df0612403aa4bc69d069a0d141a7869f164a2caca4b8409272a1e0c185875727e6437459b84270f21525e34e929b27ea4e543c1949386164372a47d11121b20c7c3c89008a72704149c9548d99960d2c5c35487885a03b2864c69f0d7a3e4c887948721920b24967c6ed19764b3c389548b9f323e2e1858f8aa9130c7c1858ffca90f444486c831f06623c5480451038d3a3e4c88790d9094e4a6c2049102a673152c5bc50d9a2220c2c86c4d55869a0d3c2178b370eae445a103cd550022081a950d33928fd3f7e7ef92a11f8d4ec611a93b1066d51fea3f8b3306822d22a3fc3430696324aa35cb0f06862f3aa2acb6b068633caa29ca39288b32dc1a58b6aa88351145998b6b068251045a4544586860d2c6498cb728831dec2c584951471228e01988a2a87b1dec2c1543ba4ea1e0c93b44098ef61022a1bc9ef11b150d61c4842d0dca27d425b853ea867004c00d80b080d3223c02280ab00d24f0aa15d1150562432aa12c08b0afa1df2a0bc89d04961a0aa08c57d0269500688e9107093e44029ffc20101cd4d7e2bf930c9acf060ca1749538d3e1a749af44099c5e124400d81091ace50b420483369217242c4a988aea7fb1dec2c353d5911e49ac9fe80b1035e08fc06793d4a7fb223c00d93d500d54fde443888f110227c403683df01614f569ea926a876f0edc15053c5a7ee1e149e253f7a23a1e1c88853f58a6201e424a53e1818a080407753d5881250b29cad11d272a3e629e2c783221d1fd600987f4a77f3e5487e84a122094ee6a1a8682a76b445c3c2910ca7574eac88a53b18812033ca1653ab8f06445a9cac4a7220d4e4e0638336840f08bc10380b5066d4dde9e48682a6e3094c0765301a6024da611c812ca6bf09fc09a81030ef94d769af8086a6b70974223534b9f6a045c82053398ef6162299ac7f7251d195e32b8588a60b1a7c9358791018e10940775303870a034296dc20f01d94a66440888b102138e6164934a81a32204068929908824b6c71c53018d3e1a741bb812d131604043be52db8dc21b4c88a4e39863a38e2964c7db100548264ce87db1bed46b61ba82109c7338e487a50a9806e42a289cc4bd00de3552854c0872602263271cc6d70dc61a7c1c5831f063a0c2c827921f23fa42a48b9879106e60fdc8d68e390f1e04ec904835f0a0244e2958d3f5066d4a6606891170dae4a2a4e1c789100627644e1526b82020cda907c99f23ef27143c45139994e247a068c88108820f8c06851378202094409a50078a3614048034f9b8a1a14548014c1b818e03aa3fac01b01590dde1158235025903463fa83770f060344158831d0616431c94d90d281a31a7c4438881259a32fc433931f063a0c2c36f90ed21a61404286879121e2034487949e7806e12b4451c05d1976228c04343778fea4c7c34f90f9060e437c3c889e706ee4b224f3c7f521f20c1c86f931f018e1c1444086e500a24abc077452f808a03aa068c8870a5e034427848b384a208423fac88711021b8c370886711661e1c3fa92cd05620b2460d831d13cd306e1a5931516f1279e34f869d0a1a145427d8fb7226e411493591f68feb22cc44388810dc2219c1c586e30d3e1fd490782b105920c6c183837325924a64183869f0d3a4a6c4f38fab22fa4ce4a0784f70ef63b7c8c547f58f0e0e2c37086e30d7a47fc91090ab095201042e387f508ca44fc4a086ed0562306a459c8b3063a22cc3c1888711021b84433831f06164b3415882c9256244e47cd9017224201240639334a5634a6c8b7902125623e8a966ccbf0eb63372958c887111e2204958526ba81e1dec76f48b3910e220437088670d3e22cc18d8307241e0ac41648373259249ac94cd01b0f224492935c307110e223c440929b22de279c9588faaa41f2204966920f19ba1074655520fa55e4c0a459c38b0dc21b8c35e869d241e47fc91090ab116601042e38465127e250495d8919258a4b6c3fa913f0dda4c141a287128feb) (ReplayFast.packedGroup 6 0x1c2c8c253d59f2643ec256910e866b1c2c90740698d4a220419a806927a30f8c9ad53c382e603ba9d5c40d047d4dc6094907ea6bf1f6c1e68802a41f227c9078682a697064c1e0814f047d4cae44f8569285d4c167f3878522ae0cb48cf53018aae0882976d253094248c2966c22d088d380e0d492ed0ffd258608e81a880d301a44b08e02a563066c1e1519d87c6416a8c5c3e305c5461644d89da9f43010c2f34d5b93b21fea643d08720be127c83247cf8f9e1b924a9c3e305d1233e44093ab0fea4abc476477da33e3eac256917c823f233c08f46d58dde356a298c70b24e90cd60348273066a429a1d6c42305f90cd61d680690d3a0c641828531054e0aec7d086d5230a0cd236ac69f0d3a3c54a0791248a630eb434f869d259a22041d6825d088a01a418283190d3e1a746438cd5197e022c3be8f15020614c402281292322157465b86d501de03248c5853f09ee12dc8be46d5a632083c66e863d233914c612e89531f5615f429886d5196d4616440825d088a038c10092b0990f01a41828319075a1a7c34e834501161df478a8c911912158c8c881290afa14c47d58c870dab461425384a1233e1b548be529b9fc248fc250925e9f433eac94d8fa0a59b4d7c980433591020974222935b008a403c07793e1014a031c19a93c2a5630974440935b02020cd40b9487b8cd221ec09f52918a8e4b8a689c8871102344a1d6c06912c20eb4153831925520c5c94d901aa3c7188c3c94e559102295e21692ae875b27c43bd8881075a110482d84470482094c20c8423085e478c3918319062e0d3c5948b31166e227c52b43ada5224ac44f8877b0ed60f9c1ea8423085e0dc41d68cc7184a337466d8ca319560c143378895289210dc3ed89e2875b1dac3918319060a4aa418b834f1c72395c72a929b20622cdc5948b271136406c1d6944913c720944f152b1885a4a4618a8319062e414219ac887111e220444583b70669355e32089f927a2355a8f1ccc7166633746558c2519aa0c6488fc5591aab209432093d2962b0d3c5954961a90e220495780ec8e470d341a78b1488771a74068869f0d3a1df424a8109066d03467fe80790ef638ba034c69f11020344034843b1aaa111c9ad941f045a09f48f1809912c20b8c39187f5035d258634f869d111601b4198929112c20a8a804c30b21a13d160ec92aa9aab10ec03480d10d3e22046aa844726b608bc12c89f1214e01249bc80ab08464ac26aac43b00d203444408045088e4d6c12c932b1161330e16382ad219910ee03480d10d3e1a74440888b260a111c116843b1e8a402436b809906624a4417f840700360f0415149f59a1a0d0c5cc443b88761b5c853443b91024d6c4f8832b088e096435e843b1ede026468b9371058a4a6c4fa8cbb0dda4aec4d88d551c721fdc88f86df19864ff45df80810e25330e1a78783198538e659a834f19b53556440888b1aa910ee440935b13e21dec2238259045a416c44586e30dc2204c9ea91f525361624445888126b6111c116825910264f5471c89f1065610bc9668b9b08761d6c5bc52cd86964b349a553d5a7aa4ff41a58bbf19b60f349da8ca2a7fb2ccc5cc93f7879e2c3a9fac4cb28a54f561a7834d166a2c0c1e68b27276b0de41e051f5916a4104184916aa087410c18f91f4a6e34f1c874530580d2478e440844726b64dc2597c34f069a2cba86acb2d0aae2cc2804c27d05d138e695291e30f0647826aac7c91025152e663854b19a92c9603a82a0887747c47da91d11c72279c8994409a23a3e642569100840f47c47da84ad23a101a6068838500d2429a0d7c42306010266a44949c80d303441c2869f00d2022c204408d868a0d346464069840e023406882df00d227c2046c0d1070a429c0468207035e026416980d1070a1a7c9828408835f0344103838508762c940d745339aaa44020dacd0f06862e6a0d7c385214e223c02293ab036a06bc2c38533047e3fee06293fe887703441c290a70d3e03441038385011a10ec05093f31f371e4421280b488770e149e282d30d3e1af4440843b283e40249d58d171f36515425184a921aa01bc056804b1ff644027cdd3ab111e0cac9d88f9b00d6012c05653ab8fea01149ff87f5111e01144589490a72b0d141a692a10e163252981d0d51a2e127ca008ffb863e400a046c0d1040e0e140468ffb0252429a86ad005063e441a7fdc207011a03441c289f10ef6161c592c4c127e927d6867831f1ff527c6a3f834f068a0d34592408d81a2081c1c2869f0d3a27c421d808b0efa040c09994350d3e034410389f1011610ec34e877d020604cc02286a3111e222c86a9303035e02344c58201018a27d4016853f029a4d2424b5303808a02c4037842d13ea14fa86ac0d1070a4fd2807c10108764fdc9ea49f181a2081c1c293c528fe429c034c43b111e01144f893b100d206bc11f810501d527c6443888f110227c403683df0155402686c948f200e031c21288ec9f3740247cd91010a1e403a804d0d5063e400c8048ffaa1ab440486790098562001a803d111063e40226aac30b21a9081e98182071aaa0f8c80352b98eae1d646c250078d3e1a74803942525714c06045877ca5731a7c34e827f0efa040c12e8134a00f1b5434f869d200e022c3be8531277e33ce9508cb7068233ca950c345069a321a803c69f0262)) (q (ReplayFast.packedGroup 6 0x226433e4a6d910229b233ec63d0cf5161e2c3867ca31f17eca1a85f4a303032c17f4c6da30231b4182918ea4a749d4918849f24a54fce31082330bf9464618c9190a7cf4f9c9f94d438496060c6a14969a0d24fc223cc18912d107e623c81f8a32346441829110a88351644b25405904a26b24b4c4770fba25a286bd0d727cf0c1418c9198a67b0bfc065812c9f3f0af41538f9ea3a71fdc93a51cba3c2474c24f91caa5530b2415782bb219949c61828faa81334aa404c521ba63e3c5486f51778caa50120d1d3e70345447e61c87fea1f722743414f77878e11026a1d3c90cf932ee1b09310920f463c256917690f7066c1e24069910229b403440d1a7ea3352034c90701a201a436e86d10db2220494c8c0f10f64d6c04583e317672f3c1a08bbe90f722043b58b0f28d60d2c5df83e321f6110482d8bd50832108c217842d181610dc3ed8be118222eb444e81c9104a036443d49079102241c536c3e52679241e06880690dba1b4436c86a1110229b4467890707c60ba4171844100da02b42118015008e0e7c1a2834f06de43ec5824a6da6b6022c1f18929869a0d145d9490781a201a436e86d10ea21a7444088cf29560f8c17482e30882416c22380950832108c217842d04820a8c3bd834f161a2c1c5898b0116162094320855727a5233e1a6834f160520b60c485ea8e73510461243ff99ba0d2c5cd40d180d21d94068931d1a8601a2068c8cf00d2220490d80d100d21b643689299119e1b74440877b07fe2e4c6ec93f51c1e092433780f519aa0f8c87d82e3088235041408423085a10dc0c183b11ad631e449481c9045118165ab8d351a92346c88f8c3e87ff01a41ff83e311023dda1ffc0d100d21b643689299119e52a45ed83ff079e0f3465143ff8ef60cac35e876b291e0ffa294c18311ba276453681a887ff092c334889d0d0626744cc892713b229c46518cc7166614a421b818304424ffc96487db01ea1ae44208f6719761ffc4d588bb0e721e3c483860507fe20b2538c24b113a1a0c4ce89d906962d5c1108a6d85924b22294c24b113a1a0c4cc8967133a276449386691946331c5388a6d1666337421b818327fe4b243ed80f50a524ddc7b386ed0ffe27bc4d5873924e151fe03f822081a301a4467888101a2486ea3f89f081a301a436c86d12532233c44080d128fe0d3482b40d1a9561dec46780690dba1b443a888810ed603441e384410832108c217842d294e0b8c14094ad0ade1e1ca52855724362d4aa56c24b069e52b45b08b9d1aaa2c8aa56c3cd16322d6ca2987f71aad529e71c834d079a0d3c59340d1a9561dec46780690dba1b44068856f294a155c1a68b2d16a60f8ca5388de81a352ac3bd832b119e034424d80690ea222043b588a328ff0f8c7bb48a38496227c71c834d245251fc1a78b2703064c049ff88a326ed52ae03494a991020f547bb54a780fa0ba2a47d48f293b0d2ca4bc559198d4e5e9cb8592a9230f84409548fa6722dfaa20c34b16414fd61a58b92a4530d3c5965057869e2cc271cc34d1c713e4e91493ce8b0f48a42ca40d181a2416c1f180d1263a233c03489f10ef6161a5edccdb06962e62068c8cf033e01a436e86d10db21a8444080d11f26415c22082e905c601b40568015008e108c5ed505787c603427c9c06901a222041ee8f778882362e217876488772e4c1a18d0684072c841a18c3281a3233c101819f00d21b6c36e86d10d3a27c4059877b0b163fac7c98cb7166651049fa93d50102004400d81090876034418b8173016a3dda6b3c5830265080e0348203119e27c43bd8d67263a161e2c387649acf233c1018b5113e21dec0cf80b300d21b6c36e86d10d3a162c7f58a3927aa10ec06884950666004400d8173016a0c5c7bb9075095a415a5a8c34d1629233e03488bfa97a1d92101c19f00d21b6c36e86d10db21a74440949100fa349446788bf16a2462c5a5877b268e359c13082029acf2d2c3bd8d8b0b16523c1e3834f172a2d6444f8d66a91f2db45a582e3066231b48c0831720e9462e440888b07e2204a5a8c88111160f741718813051e2d2e1a2834f169522fe692949100d21b74368875111022d4413088bf291e2cf22c3c8630b0d22fe03487510da21b74a488d2516a2416c1ee82611102523c385931d20b60f1c03487510ed646143ed89c30a8e22fc1945185868a0d3c59c4b5180fa525c8c28b3d0ef63fac1a78b5104422da28c2d4970ed64614140918aa92f22043b583dd05c6111c147824126560cd459ec345069e2cf219ac56906694cae1a78345168d350e43187929217242c36a4ce9911e33a46a181012762088c9954d2591024f4246fc18311360884236878711be27749644d23911e338c692877b02024ec4691823f0aae05fca615493a6321d92a48c0690dba1b444a945878b0e0ca2a47c77b04052db61a78b6ca30b46141a78b550ad2092c19a496992d214aaa45c315221f0c6c8054c6d98da443aa44c115035151fe2ab94538496483a4e1c89b138550d60ca85aea30331b41829181093e45da87dc28f07ae0b8a636cc6d21f53f5e1b08bd89f273f5c16482bd1f2550960c18f66a7e3091c20d93f0a81f187c30c81db0b593f5e88782bb1fad2e966058bad174a301aa00c89d27fd17b63ec85eca7ff092c49553fd913e1a0a9a8c89f0cf53f7e9a88fdea30b) (q (ReplayFast.packedGroup 6 0x261ca0d8ba317190cd60458aa08447181419a8101113a092c0c487750ef6223c440825d26b611141e383af04fe4c6c03e8045201e088c169926b27624e4c180823f02e6109c0bf8bab08da23744ce93cf0c8237842a88d9e8c0b0cd408081890cf20cac440825d26b611141e38605051e0ebc13f807d05a6088c46f85691a45088e1e3888f00fa0b4ca6193b104451816440833504ba11149ad8189075e09fc98d8045201d0ebe0c4867928790cd63bd86790312162c7f5889d0496220419a83af051e0f8c223844104a61064211842f23be0f343028b56875f0cd4034882d078e0f3c1e6949f14de328c1d79352905b0624125877b0cf23fac87d8335288a267446e882d14e22ccc9138ca2905b1dec33c81890b163fac1ea91de866b1dec33c81890b163fac1258069299a22041a78335051e0f8c223844104a61064211842f23be0f3458c4335869e0d343b58b150e160cd43ab831d166e10bc9064805a2ea408239cd3c7254d1ae618c8305213914ae3ab889f084227e46ab899f0fee47da1e2c65329750ec61d888de8313022c3bd8881100a228c0c48bdb1bbe2e64607844708820a3c07a82531a8e31f421b8183084610bc6b88e150392226432089f68313228c40283c50ef6221c440876b113a29540c48b0f17aa2ff43ed8447088208ac1298419175a0364a6b86b90b5626742698c07130e18842c785a3105a30020c4ca55113a228c40283c50cd222043b584470882094c2958b57164210dc3ed83cd03064e345c38423085e06245af9405173514ae44084410832111c129824b113a126c3bd8423085e18141e681830fb62274334877b0ed614ac7b38559023a357c6f0943708d9181669a8c3f0c0a346c6a494d70616271a295c77b0a561ce2451c8050cf21dec440834f1146529458884470882092c12984191646108c2178b6116fe2e72451c34f100a1dec44088a31616111c22085570482094c5808419084610bc5838b7f1625228e1258a55069e20143bd8881088e1104129841911460f34211842f1631228e4028881088210642238253049629541a7834d09361dec3b588a3084610bc58c88df1ece155c58e83b117052c665a98b19169e2d6c2ab8b7f8eae355252ac805078a0ebe440888b298d06263ed892703120ebc9648b8a900b0f8c1e383c509362a841ea88a3100a1dec39c889d09362954295c89d0ef60cac3b5834b29ae14aca628ca294ab2ccc5ab9339279114ae44e949d0696535c07a8ca313324ffc4b3852a91472a8444e877b06561dac1a6834f2452233c59385570496228c87d878324112016587834b177d1ce6663834b16fd0f1644083c50e724d6c1e2873900d220149a984530032115405381011102097410d93c3088a4f8488184cc8e7301a4440828f0e724d4c52a83e31bee47d41a78aa3079a29028faca0b079a27fa6fbc019004e2204223825301ce11043ba8069084610bc18094d523e9295657d834f14451ce6137826d066e08bca3443c5811601a4a678aa1113a0f1452a8df726a6115422993730e72527c26583cd0a8e4f226fbc0691102005c137826d004a09ac19b822f088a10b421780e729aa02621e2c89d11160f14a37935308aa114c9b987390996151ca46949f079e37daa4fca05069e29caa46ca19069e2b9aa37c26f04da09c4a4f473994820d3451747238e461ce2550ce3917b5295652a935315460d3452c4a5595420d3452a43c59116066ca378c7f08aa4d4c1368271078951be3ba877911161164a37935304da0f121ffc3ff069a0d3c59b4b2f965e5232a6ec6f10e55536e00f8494919302a446454d984da09ac17054d7849a1564341511f83061f6c88f4115845a17e2049c115012552de96380f1009204c20cbc3c1077e065c14f54b5847204d29c7c23902653d9e12590fb271e3d9a964c355296d3d9e44e92c88b37166c2fc48c987d252d240fc15d223d0ec612586690fb6060c21b889b0c824f3c4ce899911ba249c4ec89ef1356069c7b383b11006207c0ac803306be017438580871192247aa6ac73d0ec1534e1368271077d53463a38f14a99f1bc439454998766107c0e49498a99b1bc439354c1913e1eb431c94c1100221c43c1884aa9971cf43b154c989064642a33d19d13e124ae125889b0d0626744ec89f1079a1f6c46f807d12560a041f19467100523363bb88cca98f111c1169434a98b06244ce490b86d2104a295c90b0a55530644a87ad0ffd0516447814502f952fe85c8783216d098613081a4a977167c768432783aa2f620c4c9d903121e9419354b7910e222c2cd87c10f4552d60ba81bca95b17e42fa8199092952ae22c84550be952a60cd83c525f251be13884590f421aea5d1c3e30882111c116822f17454cee1f894a6a3171eec8c552eb904a072499d428f87ba51bc14792ea974717ec24a801b05222e8aa53c88111161c9440c546987c6111a964d3ff044251a4964548f87c651662178440a78749ac053821b018e4f0aa1ac365078106fe02280b083131f740c488871116261c49381bea8570fb440a4df78fb206141258683285e26741648df6a793092c87d852913394e36125815d27924e32402c26f04da49aa2f5d42b057a20120dfc5eb037e163c436c3550f452016153914e900320144368800a323166c2fa4c1f80d21d8a28fcc1f0a3d43668c890d88cfb) (ReplayFast.packedGroup 6 0x2d460ed8b5081b7036c0e24bd580ce0a325d9c64527f52eae44a92e89747055c0d348d391a651225ced1d324f1047e08f8592972f054c2d748df86c2237c2094b95808a02b24b5c89912d52e3644594c911992e2e00b802501d12e1e2c484c8970b406419690249707221c44593f28b0f07242c34b81a3aa47a424f91cc96ff1904a204b6d83aa46b42094b6b8db21d7a5b0c1dd1e892d6e9dc84b091d723ac5ad4b5d808600fc8564b5ba92a384a475d4951ba2525447545a98fa21efc2d44b59829205f25aac6f909312d465a8862096a7040c29f4b518c3e1684332420380ea080a5a7d43b0f0e1e149454b45a4763f74250925a96874544196919896834654196914c966f262c2c14b239c964bb47ea4b1f8df2124258ec22d26d12c6611694b4962b1404588c6c92151080e443888f1102080a538c88f14db0314061823e81a329b40684a5582e603b24fbcb512889272602a85d1279501ce03984948ed749c47cc47478e8e0bfa294c0cf047d10e63ac86370f1227249a84203a6ce0a8a0ffc1ff01dd0346068820313ee0ec64948bb2840710e40688881076214a41a089f719b609742228203084652f420c82431956337444a876b0c8e32fa4fbcd250871278e115945691bf08cc1e0446d879a11b23b5c1510392237c49b831f27d514a606883b10a523954619452987620344294876b1a1d14a612183b101a2343444a852919f61d6c32380df038a33b44e3c423263914a61d880d10a5234324b4c22d271d24ae412841d24ad10e6495843906860d1458749618c82054446f8937063e23a49f8492b81a210e4582834f179d237e210815111a74ab44b2443981a20ec44fa80d128ce10e2467c0ed013110e621c876b81a252f43b548538206029ca08476b9102214a21dc3e3088110e621c852906820ec4068888108764f4466a44398a520d041d880d1110210e4101ca5704064f4461244398a520d041d880d111021dac467825d26b611141ea83e308462274334843919ba328c65587db13c60542467c89d04960d0c4408b9b13e219041f193cf08822664211893102a22d7a451c62b039627da294c0d1110214a4a5e8853885e110437fc3e313e114ae846830b212914a61d880d10a5614a4440825d088a10b46194529910214ac9ad83b101a2090c1e38d071a1e227432093cf07aa0f8c4ce8ce70a52324a295c3b101a2220429583c7088e094c10188810882111c12084191a0e343c5a4889d01b2108c41681c919d914ae1d880d1110214ac52b8c328a5714ac37f482d8c823e4c09f46ff8486341c68789f11692339c44e864103064f3c1f1899d1ece23744b0452b910214ac12188811a0e343c4f88b49113a19041ee80d9279e1104211899b12d233b2295cc3313e2094c1ee8446878b0c2c81343b187620344a5e83c4876303441e28345069a22041d893d119290ec644080d1078a4d6c03494d507620f8c29546838e8e0bf2295c881069a533c5b593e5272a4a2a1d8c0d111020f149ad8345069a0ec41f18c90876322041e2935b07c6220412e844526b60d3c1a2834d0ed6325c1d8842d18290ec61e383d50762320a1e2c9f116960f148ce932a878b0d3c1a283c50ac62cfa1e2c3c513e22204495918507ba51621e2c24b069e0d145038a0900d2221c4408b4d0eae1a0c5a1852b119a20b458b8b3f255e0f142b184190dfe2d12416c757113627c41a783451102108432093cf07c6266c22089cf0846259459d452b868a0d3c5a688810ed62d044168557078e14ac2238253162d20b61a2834f169a1d5c03494d513e22d042ab892b230a0f748f54683913618e43d693cf133a266c4ec89cf10a6530420c8f768cf3006c084942c8c0b52ac57343af8eb248fa0c4cc391005034604580d103120ebc6058b0f20b60d2c1f18bbe875f03440c4834f119e467458640d1831203441d78e0f20b6022c1f18aa088f34c0c18b8c86875f022c1a780d103122e548ce8e3881a3220452b808b075e0624440847901a210bc98e40d1a91e034223cc3af031211e498e905b01da01a4a6a8531870a429a236c89508d911e63bd88810ed6034463c8dd91c222e4c14782430cde225407a83e31a82110421b87db0306108c9758d6a88db090c0ae87ad223d0ebe045834f03120ebc23c846d233a287223cc3af051e226c1a781890ef622043b583e320b6111c2208b7d16aa08ac1298419085e108c33787db163e2e5c5ae89ef0eae20944f2884d10a21eb43118635170a234c5c7446d875e0d3c0c4806926a6467450f43af91360d3c1a681890ef61dac91490570cde4c7420c8223164e10bc21187db07fe2ca44f7875713ca478c4b2422387aa416a0c4c08b044606246078335869e2c420c4c1890ef619e47f582230ef222043b5888b066a2c3c5f48bfd069603d45df828f17aa11e45d18c00866b1dec33c81890b163fac1118069299a0d3c2988b088447088c0c483350ef64db4045877b1bbe36743bc88810ed6222c5ed8b99051e03d46a384791746380219ac18904460cd43bd936d11020a3c236825d26b6111430283af078e227c33c8779065601f471a942f030633a2302c88108da4d6c1e3818904460cd4147889f0ef64db469381830c0a0ebe1d7827e8c0b01f4a17446d8312088c19a828f113e0d3c3bd936d04961de4440888b17022db45ac8683133a)))) (q (q (ReplayFast.packedGroup 6 0x13dc30786dd1ce63c847158f35041601640a1460f8d4a1a8c34f86671c3a397473e8e8100de082c0a1c0c91dbe00b40a1860e8dcb16bc3728b598dba3a2a431c94f25a2257449f84dd0006118a372cf5d040a173472686230d3e1b9428684f71e911b9633786690dca218c0c046e58d7a19bc33486e508be218e4a0896f10c51b9633786690dca218e2b887811eb11b96350869f0d7a19bc335896d12de4b4c4a084630006137443145af8b9a1c147ae820504e61b947a385ae90c7337c5ac45af8eca440c27b80430cde19a443185af021e1e1c15e8579182625da2d7c6bd00863d843508d2d1c863c9c0768ca10caa196c2d74d2d8d7a010c7b0869f23c6392471f860b1a5a0c3471b51e3977a252c8ee80eca2071e1c88f4f47840a143c08d9102817b19bc33580bc96b3399c5de8e688b9b3d741028f550dae2d6428685cd127e46fc74545cd92f217342dd85908b9b2d6428692d3235a1a8435e8f4719be117c2e6894499bf16cc2e08f4f1e7e337c79545cd932a475c7a78f3f1e56173466f4f4796b2143436b866f0cd23d1c72e8181128225bc3c28570a3af19ac33491f69e8f2d642868785223d2d6635e8b5900863d847a39103069e447a02cc66f0cda0164037847d1e413d1e2858f469ec316ec7b04b5996b23da436e8e929e8f143c27b8f469ec311949eb85909e8f1a7c7a486d11ca63d847998bbd1e8d3d267b18e571e6a2ef47a445918cd619b43c6859096b31b4436b8e94840b08144cbcf09130312a47aa4649824e262a307c045129614dc0648613265208fa2dbc66b0cda1e342db860f13021642307c66b0cd2211c2db8648880303240164205840a3c22191c0c70059081636b86d109361a9435186a10d7a1a7433384ab093a474c8f18e251e363a2c89c806f0086265c79f90550646119c0c085b30b8239ac9ba8f4f008e0524307802d020e08fc0d6820516b10c8e037893f25a646b41918f2b1de214dc35286a30cce0c947268045019222c420049978cd619b42dd878d23ae265a8fbc8470c91478e3688f58a3af4f5c2c851d38a1a3d62279c74109e50956337866d0cd2151c2bc810f01d209546fd51cb8dc611ba8d6c66f0cd61cd426d48cb810e232c4bb447b8cde19b423d40bd817a13728c8c14900592e7e337866b0cda19a46df8da51b7622e43438483045a17da4c9c66b0cd225f44c98b9f0c91440e3378669237e440c2b9511f8cde19a488f517b8f2e0d72341c8a5088113b6024806d09d90c0e341830325a9214e12e88529a5b034c696513180f244c28bbc22f0a8545d600b802501d53db67b682a2a29b4164831849f20f944c63808494a2571fac2fd440b8816526a842c14d0bc541e6124807f25e1042619c833b02120a82838d071210a41846a29078a23f46fc2b8910392e2250a87dc79b0f322242866c245084203640fd4ee39dc608fa3f0c7e10fbe1aea854c8a907ce4d3a84ac58d013942363f18810a0ef120c97b82390a8541be24184cea0af22a49ad50558be201dc24b50218fc617ea807c6fd1121401e7e187269ffb1b8c2384fdd938200b49d6806d06793f6e15382b9226106de0c781b69fab1ab4a6d40b7816e3d5a0b2c8a725c5057e0b2800502bd31c602f87830d7e0b2437584a718e13e7e16382b12255384622a8f9e98f33814708863518f1320e8e58c83239e12748eb4c7b8d8e31ea6f0c20b1bc1166e3f3859a9f972294a474fc58fd250d27dec3cd28493ee63f391909f6f20cc8bb4fa98fda4ac27d3c7011ff935ce2538d7280c309a40304fa590c621741d14f9f8df21aea4d0c9a1196332c4286851509f641527c9c75d2666117a7c4c04926c132c665884fd0a1e48ba658d05f09ee41ba2b1ccb7196a158c6584f87a4260ac489d455da4a615262ae929f0a9215446d44f838a3241ca6e3d3750caa2d622aed29f0a92371a0a2c0470289152694f855d0a9237627a2c6db17613126443888b0bfa08cc30e46338c6618fc6f3454b8d9e010c62440898a963d142b180889f03097c2bf81c09eef17240294b3782620ddc58e8b369ecf1b14253805f00690c3e8749041061e45aa7a2ccbd0aae32e272ac51509f641aa725cf73095a40da60cc0c1183138e612e842f26c50afe15f82a92269384e9548f9f1f11380609e85bd27050b2e1d183b507410ace70082cb05660afc8664e019c02431415b90e69c030b0c154913093cf0adc4f34df79bee3e047c185bb1f0d37de6fb85c70b7a3f6a6fbcfcb0b7e3f12693c2a91a4d378602685cd16b1326600a8c989ba31e343d94d9da60e137a378c6f10da21caa6b5c0c501dd357e58c89e3026a262c0394d559aaa15742b48ac09aab2af42af8af49a8f1dcc4a58b529803299c2b48a6e920f241c7d28fa909523e9a483c907095e300269acd351f7a3edc2548fb89a6b34d425784ad23f134d68fe84ab2419349e02e80348363424c0d090e4806b00d40d885e6972f01042e392fc8f431e845cb4d25a00e0c6483b8317200d348e44594ab0bea168c9a94d13910e22044338d130f7e233221cc89f0871161e123858699d318ac6d84c8784d609ec0164c83a39612a425191c89873005c01280ee963f222c37c94ad163d301e13e8762980312ac8bd48f382ba23ca5fec22d047204ba5edc45508a613324fdc45508a613220fcc1f910a127e64fc89fb2891) (ReplayFast.packedGroup 6 0x318c2d98bfb12da057477f8e6109fa05f40268e4092f72abc50e8561157925de77f850b1e5d25d627b84f91e1925ce79984f71e2125b628585bb0a1e13dc2e38f2f1c86399c6f08f2692a32e0c29e483b906e20ec35d494d8eaa3d8a490c5c70b8a3c320c4c879043e089c437818892033c7c24e8f1090c7040c2a1459180be16445f7847c8de719b43348dbd1b22157c6fd468b8cce403a32ccd930c1f36fc2af8e048b6f21e410f822710de4bba2bcc88b0a6a17f22bbc4ab1c5115ce23d82550ed205f42fe81470dea1e8c35d447b802e00a40be44739aaa2aba12ac6f30fce1aea102c5110a2a4f2c0288e5083833d740e085730f021c1402c866f0cd2151c10286590c1e15e412a8f4f08e611ec4a789710ae214542bb8f0888e73bf478b85c908e611ac02584ce84ab19643c0866f0cd214442b8896d25a2095478d4579840a19647ae81c10ae63c242db85791e9d19662518f1a840b3d740e08573040a3c2432c8f4f0b6f14442db8f3e8cb3081402c8579093612bc609457983821e0402c8f5d0cde19a43078f3f1e56175c73585bf0b2225ec4bc896f139615c42bc8c7b0a2a043c7788e4d041e014406480e8840b3d740e0857300b23c2410285110a2a3d3c2bbc68b1c99081632c8f5d038215cc7848059040a39342bb8f4f0d17172401c45779eba07042b98f0900a21e0402c866f0cd21a2c4c8896f0ae2126c23742058cb23d740e085731e121e0402c866f0cd208147128bc10b6617247a791d7132225bc08d8576840b3d740e085731e121e0402c84af12ee08143078e8b12e63cac02b89950d163d3c2e484728d17192c8eb46599eba07042b98f0900b227222b9c7810d8212a428685af223e183c4b6896f25a2250412a818108be4c4c4c685bb005e00f47268f2b08ae03247458f1b1cd6389479f826b029201bc01644f38cde19ac4314255894611ea102c66f0cd212bc62b41c199be19647ac81c1040a518c72642059eba016410285d70b9216cc4c986c11c9a39ac79f92f30f1a164409e84b7130625e471288d7124224044e5803317ca31d47458ee1070a0dcc7788ed325f637bc6e842058b66114c02c8f5d0a8e08140258bb1096e3d3c7268f1b08f625444a7897f12e225742c88f3f09e6528ca508ebf01823cac5e180c90b321e1c12a44f38a8e13cc27c8c371e5513ce337866b0d163692271c10b00590816229870500b23d7433686690a8e3d3c7268e2500a24bcc26784e30ba2081427c8f2b1786032469e85a10b32121c0168ae329621a1c12f80e889c716cc2f08f3f0f1a16444c189791202272c2718be51d15138e1c58c751dc1070666f86591eb21c1402c8f5d0cde19a42a384f30382015c029846f0b66133c2718f4f1c4a144c5ac81190ba215cc79f894d12d9138e02985b31eba172479f859112f625bc27144f388a601647ae804b17624f2c25b85b309e625d47a785c913273c6c70e8f3e92eb0164337866b0cda19a42a386230a2617843458ab91b4a36ec6df8b8d22ee1a1a345c66f0cda19a42cf8599156a36f46d18687119a45da279c05900964f2c2d98f5d0a8e175c27941c18cb23d6402c8f5d0a8e07042eb86310b6613ce2e88f4f0a262e7c27989930b223cfa279c73f0e8218620e0ccdf0cb23d6427987051eba2d640e085b31c4a3d3c74585c917ca2f7479f41c18e0a337c32c8f5909e62d6402c93cb0d1625d427e80130a8e389408c81c11a7a3caa0e0c0d70cda19a4241930d1712070412880df18dd25d606b8f5d0cde19b433489751b7a368c7c0811b16e525d6337866b0cd2120c6d38da11b4a3d3c3268dad0f5a25d46d54b5988a601647ae866f0cda151c3118513040a1a2c3258daf20de3682325c5c51cd50816337866b0cda19a42f082050c962ad46de8da31b761a14242859f28fa22e63a086ba8c9719bc33584830b323692102c66b0cda0812279c70500b23d74335866d0a8e133c237846b1172004c2d9864b09e6188c28982050bc1192e698859113062d6474544f381ae19ac336866909e635ec6bf8d7d0b32192c7a144f3862e38cc7428e8f09fa13cc7404bdd97ba164270ec47b17de164262bc1190ae52d8e2898e568cb3337c78486591eb11cee01e80bd260e118a32cc0590cb213dc39d465980b23d74337866d0cd2151c3b28e1d0ae6043c3b194cb0e8219640768e4d01b22d8c629945f18ad196633586690cb23edc6df4e1d8d8219bc335896d12de4b4c4a084630006137439dc7630e823caa271c66f0cd21e1c08d8578818319bc33580c10e76138a696c66f0cd619b43348df90906375a66fc059093612a42578f0918272ec471249778f0219bc334857112ee2d664808be48c1f19bc33484fb235a15c44b7895a80b3183c02c4975914e4232307c6e30c1e0c64745460f8db63d622e6c5151c9908166bd85991af9016602c8f08828719bc33586690f0e15c44b6897525a626dc26d86931de901667ae82050d7a173402c81431e9e142c2e0860f08bd25364bc85908dcb142c7b1460f928225bc7ac85af8cde19a428687810ae1050e0a1850b1e9d050e10286dd22063a2a02cc5cd1eba081435e866f0cd216bc02c850f007a118c4a0896f0ae21e045ac8f5880b316bc2e68f5d040a1a94351869f0d7a199c72686e50b763d842c8802f006e01044bd897f129a251423d845f0a1a)) (q (ReplayFast.packedGroup 6 0xda612a866f0cd22b34565866d1baa15cc10181c100b20da46e9897388d22f744b6c4b51ea922860ed802c86d307047aa805904aa16cc9e681990cde19a45668acb0cda37542b982031eba151c4508921182e0da2490c66d0cd219bc6ea937f27421c7c5fe8bfb198a2df403f8e24914301642b98255096a16cc9e681990cde19a43368dd50a8e17dc5fe8b7d1c4a046472643698b4a168c30586bb09d600b402a864b1e9d09560cc866d0cd219bc6ea8573040601647ae854709a2132437a848b04aa374c1b4873b9e1216ec2e08f3f0c163d3a1b4c66f0cd23d7402c8203033215cc2a384d109921bd43368dd5091609546e983690bde1cec6ee87ad1bb60f9c45488148f5f0fb40de473b9eba1cec337866900b2080c0cc85730a8e134426486f50cda375424582551ba6192c7a783690be216946988da70372095c490473b8cde19a456685730332151c26484d10dea2b2c02c866d1baa080c1b485a30bde17c42d28f5d0916095441d873b0026077c30f87af1bba371c6d388a107d325b41f4872892db19bc334881b12432df4457c5671bb12286450942a8f5f19bc3348dd30f5a376c3928dd9198a1ebc1f6881b06a22df23d7d0a902f91cee3378669159a15cc0cc85470992134437a8acb00b219b46ea820306d216947ae848b04aa374c016817102ee34b2279ccc50e4a376a1b4c66f0cd23d7402c8203033215cc2a384d109921bd43368dd5091609546e98acb159a20ec4c686190c4208cc0ef81db0bf200b43f18ddb0f5a37740b88d3084ab19a43378acb159a20ec3368dd50b3217742f18f010ca209543108b5103be05ec01642558cde19a43288ddd0c4609540bd866f0cd22b345658df484ab19a43378acb159a20ec3368dd51e02318c0ab8599043e13ac35d82550f460d541b494991ab906663378669159a2b2c3368dd50ae6080c0e0805918f606642cc85e3008e369c5ee84bd1e2225cc286850f1ed230dc72941999eba01640e082030ae631ec3378669159a2b2c3368dd50cce374c7aa913909e606642fb85f5131a08cc116819504aa18842759460833319b4334866f1baa080c2d28dd31eba01642b98c7b1596126c33385471f92131c69984f30332026c04f80a1008e01145be8bfb198a4f6432593a307923d3c141860b19fa34c46918ddd0f5a1ebc6ed93091bb23b6c76c8e3d0ace1cea0cccf5d00b2080c2b9866f0cd2374c0e08c7b0a8e131c279866d1baa3f2469985a3159a2b2c66f823303221da45fd81991242187c27586bb0e3605946ed44f38cde19a45668acb106620ec6ee871b17dd066633686690cde37545668acb1ba6337c3b48191033208e41198f5d00b2080c2b98c7b0a8e131c7e485a30b4a182c6988ddd0f5a1ebc6ed871b0e4a1aec59280ab09e6038c6d389a10e860352279c66f0cd22fec6e9857309363d743368c6302fa25b40ae93a31cc2399c73184f3115d34c61018f5d0cde19a432a8d2d92da369a66fcf5d00b2080c2b98c7b0a8e131c33686690cde37542d28acd159617ec810937f10fe221412a8ddb0f5a37746d38cdf0c1619544b680a90e51337e337866904063d7402c857318f6376c3d68ddd1b4e19b46ea85a510d221942198741268a02a44b64c7b8cde19a45668acb0cda375425b804b17ba4f2a5f7c7ad1bb52f762cc8fb91fe617dc44287eb04661da435d84eb0c4115ce02c866f0cd215cc6c38bdd17cb304c5d88f1b094a38925eecbdd03822fba5eec6690cde15cc6c38059092a4d1c5ee45738406016433485470ae6116437985a317ca2abc4668c57091a1aec27292d502062da65b48d990ace35fa62bc8cd0a7a150c272823922561aea5f2c57304061bcc2cc805917ca11ac609cf09093a3c6a5f2c57304061bcc2d1859908b20164334848d1826139423586bb17ca2af2609c6f30ae6080c2cc805908d62dd42a386f3091a15cc2f780591e1212ac7128c1325aa08bc39381a50e55304e44094dd299a0b7c40a45738ae61bca5f7c6f51ea92f76008846f11cf3c242558e24916f08cc11c88b70c4115ce1018547172215cc44588870a6a239c2fc45738a8e2e44246845504060164334857304724b545ee86111076005c5578abd08de17745f2cad908ba3c225eec1c11eaa151c5c885730be6199c448848d115201643934613a3a63c222b9c5471722123422a820300b219a42fc88850fce2e7c96a84e50d762abc5ba85471722123402c85f90406139c2728885173e1f8c22a8f5d0cd21cb412a8017157a11bc2b08a1d17ba075c30989e30bba028c56c857313192f763338bc384ba08fa5cfc2350a6e18825c8c5f70bea08e44458542971b53347aa4165879a062208ac1650fc60452101c547261a080a5bac1c11ea92d9e10185470cd64f8c5ba8d9516ce35f25bacb8d1722157c5ba4b8d8ac215b46e04b678ace2d9a5c1c46b1e11080e334866b0cb219a4335866f1bae151c69694a31a0619b46fc8fc91a7636fc7028567171e040c2a1888b1a8e17ec5fe8203014e33441418eaa96e74b545acc103171e2ae62b08dbe931b263478285c71cd126362dd898c956b14f429f888b139708e42fe49c98a7a14fc44382350c41265633686691bf619b4334854716a6264e5c489918ace36f24c6c5bf1cc1260e29e853f110e51c230dc6190c36221ca3c497f83c250824b6c6690cde) (q (ReplayFast.packedGroup 6 0x151c05e822f0472040c12a828325c619ac3348b8f1c0e130c55c8d9289871f8c97b42838a8e19a43358039017a0954261856d1b26120c0868d0302062e3c11782350cce15cc9d08b911f923db469d85d31d5621cc14180a919a115de2638a2b099d15ce2d980390f4a21e4335821f044e21bc3348c050ae634ec1e6811d1c0515ce3d28c7f0f424c441e383d71c0601fc668456d84aa02f4261866b0cd22d62261c0bd045e4a42247c48f0aee3c4212ac0bd045e151c971825488db36146908be7189611b46c14255817a199c01c84c321f6040c334854709b614ec29e84570ada25ec12a8c568adb02f426184db0ae6151c29d853d0c1613943f580390cd216842b686df0da6131a2d0c5b30a25164622b80390a8e11f462b451380723d3c28585131e12393436f93cc8ae7130c2a380bd09b62e4429dc8850bde2e7a26dc1030472199c2a3889109b611542468537090619a44bd883b090e32a46bf44db8bfa185429e44c3817a08e4445853b0bf5123e25484af1c4111f60a186df06d111ae35286b70fa90da61b4846a88e3199c1b488910c2211ae786850d1ec506662a392d50332121ca6a847c88bb1914a3a8bb286d3142c2888f1284b7143488f42038dbe11c400b86ba822b1ddc24685428183240425484a31df902f601c866b0cda19a42a3811504b6222c3b9877b04061e2c3cf879d172217e42418535045a4b8c6c98e050abe3cac79f8ed30282165c4be895d018202f475f8f151c99080e44594ab0ee616cc01c918f0906123c29a82030dbe11c400b8e10840700e43358203119a1b8436c86d3090e3d644cb84c309b6365212dc1150a8e150c2418b66840719ac3348547002e2ab457588e727c64b8c12d80ac83831b7c235414388ae1b6445c41158b6600e433386690a8e050c96a854308ae1394241848d04aa11ac0e082031eb243ec35d937d04da0cfc1b48eb71d4204541968a8e822b1a14305811518510da6334854708ba4c3455742038286151c2a1848304aa070428683688383151c2a1848d09064b5422b8667038219a4101456d88ae1e7430586bb0d0a2af21b4c543090616cc5c1425580721b7c78480390db23d64369850d130236043c08f54828700e4334854706d2095436f86d90da6050c30585350d0a304c2638d991afe138c3728f1289c7143426dc7811e21095601c854706d21e7444594ab0ee61ddc12a86ba828700e436f86e10da6121c0a18f090987260426191ad1e663a043c0911e89874b4c49f895b12de16bc8df8e928287121c01c86d30db21b8436f8f351e263da474a84a90285121e01c86d90dbe066423ecf3509ee3c4a1b4c88b172217e429a88b684ab1dcc3bb888b0b66151c00b826d295209549e583690d0a4f8ca0492e30c9a2e2c11694d50bf614d44d0436984da1dec3bb888b007219a42a38af5151e2a7c2398567090651cc2638a1d099228f405389bb14ce0f241418e9e84ab19a42a38255045a4b8c55e4255911619a497b82038a8e2af45608aa727c615b450841c19076224496a87e709ca1aea0ccc4fb0a1a3bfa085c88110fe41da02cc6a90d5a123462b4039a80e080c0e080591eba19b433485470ae600e40cc810b1eaa095422c847d090637ec2438dfd0f5a37fca5e899106d1121e241866d0cd237ec39d89591a021c941a38ccc88fb151c01c8f5d04060664085873b0ae614f429f888b04724bdc4ca42559eba080c0cc810b0e7600e42a389c90a8e3d74101819902161cec01c898d03823d542b980590cda19a422a8483090e121425e8ae3107618840ef81db005a37ec0268d651325042e0cc80390ae6080c02c866d0cd2151c23e810b08aa120c243848515c6379441d85dd0bc62e7c31186510ca6055c6ff8c6f04aa139c0bd8df484ab19b43348ae3043e25fc96a8d61111623344369498821711f401c82030cda19a42a38b911bca042c2738fcc8217080c2a380590ae600e40cc84c7099219a43368b9115ca2b8c2f1810b106e36f402394a31a0209542a1888b1bf61e8c2b3814728ca2e2212ac66d0cd2040c12a8b888217011c466853d0a861394273810302161aec0b4871f015511f60cc80390ae6080c02c86670cda19a42a384590986132423e8ae31bca16842cf88cd0a7a150c27386170c1608bca3085e48987116401c85730406016433686690a8e120c2428ae31bca167c46686bb09ca256496a8d0102060da412ac3491bf5066601c85730406016433686690a8e114c0cc82550986120c2438ae31bca16842cf8469005a2334273810725a9130e229866d0cd211f45718de50b42167c23485c9119a260c2a184e709c511f62d1859915b2315a12ac1990ae6126c0e08f5d0cde19b412a8f55096a389479f85911e3509562618f54833306647ae8059040600e412a84530ae607042a38f55096a14f45a9853f11160da411c92f70cda19a44c88dfa86d319b43348a1d1712120c2d18c5683333d7402c8203007209542a381990bae186a12ac5b3279601543258f4f0c16066673585bf1e7d00e62b9820303820164337866d0cd2151c6ea8acb159a066412a897316ea0da401c892086d309542b98b75096a19bc33480590382080c3368dd515962b340cc8369093619ac41d896d0b461aec3998f1b1c4a3cac02f847d129e257426d80c109f63afc3a18f5892db1884119896d0bed) (ReplayFast.packedGroup 6 0xe442c879d0d6e1ad435086a9110221f443f8547022a120c5cf92d509ce070497c93490bf21da40bb88a70c9e2ed43938997033235e40a88d8e833300e40e089971eb211b42868f0882ef00e40e088590cca078c017879d0f3e1e2c33681771da63cfc7848e6b027616f422888d102c504564e58542817b00e42a380bd280e066408a82030f3a1e6423e8ab50906121445b85f8890b00e4350866b0cce19a46f38d930baa1ee487d89970e0a2e3223ec03904061e740cc86670a8e43ec29a8b9084070664a0380390cd2151c23e86df0da611c41018487289e35fa101c547007211f42388203022a0664a0380bd0cd2182c5c884830fa6363223ec5470332080c2429407017a199c334847d15b216645c8848308e5121622c845708aa254223ec8cd00b2315c41d86bb09ca4b5429d8890840704540cc9407017a00e433586670cd2151c5768de715d6172c2ea8b91090612346c9899708e2233435d8203110a1f8c80342038bf208e496a8749112104560cc94070cd619a408a820309061962238c0390dbe11c2101c1990072151c101879d1721080e2a3866b280e19a408a8aed15d6066405e8de708fa23342a18239040600e45c8912b0b9e050c1b48dbe88fb00e433586690a8e1b7c36980c1098e364a101d4070cd219ac08a8aeb15da066401c854708fa080c55a853d0f3a2332101d407022a19ac05e86691bce00e43e09407022a11f4334866b15d62bb4466820288fb19ac33484871b7d080e3348115280e19ac0cc84831b26151c5b941158332501c05e80390cd2151c08a861b130611643ce85990bde120c2468ad91b1a080c26d92d4840700e43b98e11040611c63698996822b0664a0380bd0072199c3348115046a14e429b90fb09b622143f5861d0b322b642c88db2822b13940cc9407007219a42a3811508fa2214443879b1066150c2418485002e1a9455e846f0ece11c2242c457007219a435d81430dbe1b4c23885a088fb151c0cc811508ae501c05e80390cce19a42bc84850906150c62485990c2e2b646d9847d0b4512163338039033215e42a3811509ca115ca0380bd0cd216fc2d786bb0dbe12141b48db28b5f501c05e8669002e1a942d745bf8cce00e40cc85790a8e0454a0380bd0cd21b640a180170b5f2b6423784848af31e7430e82330af243ea242c199280e00e433386690a8e166430e82330af243ec2a18483090a1b6436983690b43265c6bf44858332151c2a18483022a139422b94070cd211cc35d4199a80e02f401c866b0cda19a42a38df915ca2b8c6f285a1033237fc3de88330f9a2334a3d84e50d7612143458542890b19a4336940715ca2b8c05e8de5007206646ff87cd0f7a19ac6fc85470b4220cc466947b09ca1aec33382350a6e18747e186f30b9e131a0ccd4070cda19a46fd88410b4202f46f2866b1bf200e42a38dbd0ace2e2408184850c36173c0cc4485a80e02f4334866d1bca16842d78dfb1b7a12144208ae315ca19ac6fc80390cce139429a8b6b06d21b7c87d86ba8b5f19a43368dfb1b7a159c5c481030eaa21043358df90072151c5a9854309ca221c5b583691ec6173c3238ed118dd1216334866d0a8e1ddc6de855f0ace36445c4848510c5168e41d86bb09ca187a2d0d4070cda19a405e8de50cd637e46de86511bfe00e42ea862315c62b943d2887510de37ec3aa855f0ace212c6c88b8913d6040c4ec819909ca214c66685a1124a1ee43e387e1119a2ed423845a190f221bc38687fd078e4d6a2b9c15d0b41117628a850f1e2505462718f58817b151c34681510fe202f42d980390cd619b43348df908ba15cc2d18c6f0b5a1f5436f86d906d236f22d6c79b0f3a3b422d1c66d0cd237fc2d986450cda19a46ff8dfb1b7a30ec4a6457388ba05443f885b3007215cc61486af16d515ce05e866d0cd236f4334866d017a11746ff8dfb09871d547ac445d8cd619a433680bd1bf216cc01c86670a8e20cc2b984c30caa21746de845d090e168c96a853d02062e7c87d85ad002a327c9e589a08b4719b4334803910ba16cc2b98ae315ca344a22ec0bd0a8e00e42d985730986217422e86df0dc21b4c3e7445d8cd219b405e8547007216cc2b984c31b7a217422e85a1257a19ac334866d1bf213945718ae500721efc68985a30d75117633586690cda02f46fc84e50a8e00e42d98573098636f432a8c6f10ba2b8c572815d17fe1efc68986bb0b464f3422e8dfa8b4719ac334866d1bf2151c23886fd0a8637ec08185671711168601c8e730a2a14347188bb71cc1130e33586690cda37e44198ae315ca16cc33384c309ca36f42d08c6f0c86168c972822b23de110c5ff838f02ba39aa2d1c6690cda3084737815d23de2ffa2d0c83310d61b640eb91dd0f3a308435d88cd042a08bc80785428ae719ac334866d1bf220cc01c854710c2217c2618dbd06d21b7c9e6856d840a2d8c7b144c3a81e1e7430d428387e615b20a8d4070cda02f433484c318de0a0c5ff892500721f141f68dff0c8a05442b6c25908850546336866900721f146ff87a510ea08944378419109e27b44f288e91262108c6b090cd02a22e240458d008987501c05e90a91249117633686690abe159c6c8921917110a0e05e9407124a00e43368669050642a463742838cda19a43d28875044a087c43787c51bfe0956210845c817b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a43378059028a03043d780a501522df466283511bb1030602a866d0cd219bc02c8dd5028a122c0858c63159a2b2c3358dd70072036c060822b028605445fd809f02e221ca0a8c66f0cd2374c6ed866d1baa1e9443c821f044e21bc0ae881f078e06247358d3307064c42060c0bd00b219bc33586691bae2b34565866d1baa01540a2848910760304310817d0026369c69e819902a103060be866f0cd2016406d8dd3017a19ac6eb8acd159619b46ea8055028a12240858c6300721e740e080c11b4e190c1b482051ec5070601c80db0f3a19a43378059028a19ac6eb860b1852369c0e0819980a206620e0c54709a20114658417d8cde19a402c80db1ba602f43358dd7159a2b2c3368dd500aa0514244883b0916042c63180390a8e4f2c0ed879d0b4a1aec01684d11b4e13ac0e0861f17f605f4614857283b700e402c866f0cd619a46eb866d1baa2b2c56680bd00aa0514244883b01b64f2c085861d0cca21740a8c66f0cd201646d381511bb1070602c866f0cd2076c0a240db817a0164337866b0cd2375c5668acb0cda375402a8145091220ec24580390a8e16640e084d101b62fec0edc0a508da2df20e0c5d508d218740a1c1df1141036e33686690cde01646ea81450cd6375c2cc80550916042c6318acd1596087c437854709a2050c0ef81e103b635740168047013601142ef8b7d0c4619446d38ddd04b6036a0a1c66d0cd219bc02c8dd5028a19ac6eb8ddb08ba166c2cc92f91a66062405e8acd15960154244883b0216318c01c861d0c4219440a1937d1b4e37740e083891bb220f427184011ab91176334866f00b219b46ea81450cd6375c2cc92f91a66062405e8acd15960154244883b0916042c63180390f4a21d443785470466065430e86210c46175432884d11b4e4b7c6ee81c1042e096c42589eb124e3ef41aa84170f820e246ae81430803107c77c4217808a10020e0c0591db214342878ee5186e38f20a2c6690cde01646c3845d028a070401c41458cd201643378d87017a19b46ea866b1bae00e42a385990baa15545d892f317fa3594a4181f480ab02f4337866900b201545f28d8680ab19a402c866f021602f45668acb0cda37543358dd70072151c0a28471042e4f2c33686690cde37540c880550096488a10bc66f0cd219ac6eb866d1baa2b2c56684711ba63f246998c630f4a21e410f822710de2fec10b8189103e376a238c46917b9085e334866f0cda37547e48d3317f60624631866b1bae1f8c8108ff3032a374c0ae82171cbe20342bb421780aa05f20c4c3c7079a085c6ed87e302cb22a440c41458cd20164337810b18c602f43368dd50a8e131c2648165028a064405490210e51051605e80590cde19ac3348dd7159a2b2c0858c630a8e131c0b2883b099201f43368dd51f9234cc382803917f6085c0a287e30b6e376a0a2c66f0cd22fec3828c630cda37543358dd70cce17ec7f9822d0472374c0ae81891bb6203440381451cbd085e1e683c909e5059633786690cda37547e48d330e0a19ac6eb87eb27421c6c7f98bfb1bb6374c0ae81648217042c3548472821711c410b866f0cd201643358dd70216369c32a80bd159a2b2c01c883b0d761e746948edf04b61d9c7ac44718cd20164337866b1bae042c32a8653017a00e4357847088e719bc3348059007219ac6eb810b0caa02f43298471a1521f52236c8af1b4d117602c88e7132e44e4609425b8a2a1434720421780b219bc33586691bae042c01c8bb71b4e19543b281988407064412781b8833317347ac410b821602f4337866900b22b34565866d1baa19ac6eb819925e601449e58f0117ba122441d41998072042c95e866f0cd201646d3866b1bae075c05e8acd159619b46ea82131c7609445b2819926fe20ec780856c833316b40eb8acd159603043538198821700e402c866f0cd619a46eb85ad03ae02f45668acb0cda37540858da706d203043538199072a085c951825126fe2d920ccc21910be1d9a085c03900b219bc33586691bae16b40eb810a822b0e04209410b817a19bc3348059159a2b2c3358dd70072369c1b4897501821a9c76f8976818320ec0a1861e817b030405e849b00721b4c36c86e10dbe1a7c02c866f0cd23b7c0858da700721b6436f845c8217395c7298e331c821e0412d40c180b219bc33484871b4d02f601c86d30dbe1a7402c866f0cd2361c0609347091d016602c847100721b4c36c86df017a11b42a3810b033219a46cc81511afd016605e887f08da52ac2a3810b0332080c08a88810cd2016423986bb09ca4b540818ca916d111b6236866d033219a45718ae50406045405e88810a8e36f46fd85670abe2e246c88103117911b60cc866d0cd200e436c86df0c2636f212fc25d087d080e05e866b0cda19a42a394071bf2080c0858d928407501c33586690c1d05de12f8686822b02f4455866902ee19ac2a380bd10fe220401c879d0cda37e408a84831b261abc6df8561171e040c96a894b10fe151c4b485f882ef00e43ce80bd110221f42a3846d02ee080c289847d017a21f401c879d02ee1874119887f0cda19a42fc8dbc88fb02f42a3887d00721e740bb861d04561a1a101c7c1007105de01c87c1017a00e442c81770332080a236c53d173e4b52101c66d0cd237ec6ff86a10d5e36f43af84c2833322ac05e4177817a) (ReplayFast.packedGroup 6 0xc1c89144dba102402c26d90188a07057c3fb824f097612dc2e582250a06173406985b70a16143c83d907f2102402c42e87410dc21d9a2dbc4bb0b6d140e27b850320e51736931850f20d5172e0128023097601bc22a8217018e172c18391888b9713dc2dbc3072319136e37085a082bf093c28c84b7097a126c037845509b609c488a804907020de41bf928d242642dc36585c702be0f342df802d097a0c6c2db45bf82a60d8c2f18d3882bf01049c1815f027207b401685b7a0fa031c18391968b6b029c65044db897a46e412784bd0936136c2da85b70d961e3c85b80410b8e04ec6118465079a4e1a2dbd115251a0e4c90945b5a22a0e4490944db883216d42db84db04be011c037860d015516be08d907c89b710641cd826b0b6a011c28c84bb097a1fc40378455059e09f406885af077a0efc11c81930dfa1fa426d45b78b6a12f41cb91148b4710642d145b58832146425d84bd00de0e741cc826b00921b842d084e90b5f10648a78279874e168a127c4b7097a48f425b8279239906660378455289a22cc0cc824f015516b63da82fd01960cf2193c3270ec109e628c84bb096e01bc3fb924104f243f4135804907020e4c37091b123f616848a083a709d2168e3418441087e4d5c43e822b187e104c68d841f1a9113a622a83bd077e08e40c9888b0dfa1e6426dc4db0d7613a496a45a180920b3c078459b9f8a1aea13cc4b70fee490425d849b04f2166c8d842798fee490491882c7062e0c54182831920b247ec8bc923f072a1d0c3c88b5d215a0fdc13c8f23027623dc34a8e908b370df418a91fa8b330d342a545919e0e3f722c2c2b90aef1b3c2da45738572152a2b3c2cf158515867d38ac327ba4c449d74519897612dc25e85770ae62d3c24d85610dba1fc493a9231173a1c241cb8381072642c48da920b0276159c83981ed0a3249cc42e85850a062ed493145858a3249cc42e804108c6252446b81630af316cc61d4519808214642e1934108c515ce24d84bd096e12ec2bb85610af22d3c3c386dd0ace41f40788c070e860c248cb4567a6f63f2c3b24561969e15cc2b385610b0a1e1c91e854b0d9e010c28584f70bce4a1493688ff0e822ef44a3927d08ca16ec946885d16d516162b98b4f0fe249d49188b9d0e1239ec02188ff128e11942d98c3b10be0c5490545798aee011402485618ae60ae42b04577a3be1e1c8f44573a21a1e1c88a45618ac21e1c83e923d0adb143c2a5456595860f547d3808b261a126c985856719aa15942b04567858e0ae488a45659666159408d90590a96402a2b0d10d062e41ca2aac3d504b24914306454d830a5224410453b82020cf229cc0ad00920b8a29bc7430f2114d621b87db135d14a60c78b2482f71e3c0bd415fa77a057a290c7ed10f506de12c81b6838307049d745138dc203c2279c071067513ae1f7860c850722a4141430385f6041c18144e7a50a1e0c94344e58da21d7a19acc0f01160cd209fd449039227e449b854711d204cc06b813e89c7175436f93ca89b717cc24c44c384a20852248c047232103e607c8c0b17e615345fd40f997da03e2247c3e70881123641c890a89170974397448784ba12161ea843e88fb109c222447387c610fa238c10124d60cec11f8779164911b617d80cb0a5111a61f387c50bfd11761f087e51031105e0a0917a88031004287851b24f51006923851524690fb684387f721150fa64428412829352ac2fc823f029210121c7c6c90d861b2c94b4369a4ea143c83e425b8da208443af42558d861b2c9464227a39a47942de90a0844b4bd428a850d20b1087e10f8e5524c61424839421fa4ee41fc27e926e84231a9c34f872881b7036c91242058d561a8c39441f58d5a1a9439441e18d661a943af41df8d4e1a7c39341dba56e074411f41c1a5f22b0a0ccd44d04210626376871282fb1a5c34a817d0e221e9c3d48f9282fb1a5c4db89b5128e4cc422f87ab0eb905ee37683a7056a1c544d892bb12320a34006835c82cb015c8e540bb84ce02ec4564151822e31c20a2c6710cee16120a1c4f71b3a46fa085c85d10be413206dd2610b764962060c641048e148205ec7c70f721aea02cc2470e61015637a84908073151c986866d0cd219bc02c8dd5007202f4085814500aa122406084b518c6122c89c80db02862fec0c8815107d2369a0a8c66d0cd219bc02c8dd5007202f4085814500aa122406084b518c6122c89c80db02862fec0c8880d1bb2206c5be85671b4d050e33786691ba6318c3d28875044a087c437815104aa1f146ee40db8cde19ac3348dd7159a2b2c41d866d1baa050c5fd87c101b5050e2cc8acd159606440a1861d0bb2488a0a1c1df02d24cfa06dc6690cde2b2c56686bb0cda37543358dd70b324be4699870510761e9443a886f01b6376c5f589d513ae248c4e78fbd06aa05940f081431aba1f440bd8ddd0bbe107c311884e82cb2b34565883b0c4218749be86230ca2105c6ee8d5d083e213a06dc5990cce1f8c0fa8233100e1d1431040c1807203043e580c100721eec337866900b2374c0a2866d1baa03043f180550912042c63180bd159a2b2c01c87a510ea199c112821f10de1aec06d8bfb02ba059473882551bba20bc39e8dd90f0239ca0b2c38f02c9036e337866900b219b46ea80c10fc6036c0be83ed106105f60d9816481b7)) (q (ReplayFast.packedGroup 6 0xac41d483d1251a0e348f443d18b8e42da1d4c38b23d10d761528f8906b90d8e5a8866286bb12f42f5435b867a0c9e03494d484f31d0c2d6424f8d96308a0afc22f067904e608290bc8007093c0018139013e029405484bd23d2057c02d82b1057a44bc2d090e482bf016c24d80f121ca0d742a541398006093c28c84bb097a126c09c809b014e47a402d80f121ca0c9c15e854b02be0d6a09cc003049e146425d84bd093601bc09c804926f202ac15291df23d244bc36186ed0e2626dc4a3827906b613dc603874123b509e6361846308be00f402090a104f20e5c8f641398006093c24d835d06c604e21b4c42d26ad0d8e0018519097612dc25e806f054a050405580450ac90d7625d84bd093601bc22a91df064e13dc6509175042e476a1add1df0a1a47aa193d1df23d2439481d82bd0ad9065608180fd09e1062622a8489032a0622181c0c325a909e62dd85c1214240ec8f28de123cd08a636586c323e506262fc85a70d7505ae78380ea82bf47a436780430bce23e496284550e26477c02d86ed09ee44bc8ed826d158603243a0819308aa09b4380859b1585050608d90c50562439a09cc54b21c9046e15e8fda8217041c28691e1056244b2083d1f1056244ca05fcf0701dd00160b590848007093c25d84b7097a126c00185730b0a16cc00280bf0fe20da4083811b044a1fdc085850f027249ca085d08120fe042c61d41398fe22e7493b8861187502fe002849b049e000c2b982b90a3202fc05480a514de04e205fc04500060ae412780430d9e179c47c92c511f6244c24d8519097612f40a0810f014e049c1a984db017e0cac1828319261a10fc2118e3901120c0c3b2919882830114002849b049e000c2b984bd00de02ac6268139897601bc22a8ca1042e0504798813882831d940a092630a1a49ba0a0c4f70a0249da09cd20b09ee481a08dc50b1f05041e905850f209502fe93a81892291011e9868cd4800b0c54001c5190976057c16387f7017e0d8c13c91192126011c1c183270dda432c00180051f4e136c19580a502350016001827902be0c9c37690cb04da1fdc88c80bf21260e0c02384bb06c61064163851900de1154053811b06562f5c0028bd310fe1102002c27902be1fdc88c80bf21260e0c87083270dda432c3f884bb0a320b1c1b180a70006046c1958bd7074a1a549888c21222605041ae891f128e4ebc068826d049e1b0c24d806f08aa008c281810708c64b5401e82172015000e13c815f064e1bb486586e90d2a1a4c3fb9119017e424c1c190e106c61fe43f9824f0d86244448a8919128e00141ae83a9074a000c5eb400584f2057c19386ed219609b405f9093008e1fdc1b1824f0d86126c0378455000a04e423185030059000e4888979123209b47448e8b0976443425b849b00de11d422a835f07fa0fec1fc89ad135e436c4c3893b065e5064001910901a6124488984510b2e4dbc3044003922a251c48892d31d123a3474584f708c6000c01e84df2016149c461824104510c9e0af87f704f2446405f909307060d8c163824f0d86146425d849b0e2626c44dc8919125e245c1ad8327074a2b0c5eb80a70656046a193d0e1008e12ec1e8819f09b6029c08d832b17ae4c4461084172225046e886835302360c74183900b222e436c29b80c728261b643a1832689b701bc7d380ab0656043c1a9435b82be0b1c28c824f0d86126c38989b7128e26c495d82790fee446405f909307064384023836308aa432c1d38ec30b460a3486d83bd000209bc0c9850308c509e60af87f7017e0d8c20c8519097601bc135804906b60e5c37083810b4213a484f827921310d6e0af87f7017e0d8c163824f0d86146424d90bb06fe46f418e928f0dba16848a986ed074e1c4c4d892bb051a00341ad436386c6136c85d8391242d136e1cb839321490d8e88c90f5072a424a05fc15f0ff21fdc3f982c7049e1b0c28c84bb093601041b184db221a3a2c88c90f506fa438409d80bf222e1434989893f1282250c48c92c526621c4c34986950dd21d741ae835f104a27bc1e689e52706170c42740bf82761fdc88c910d00820b1c36187f110be02fc231893f1282246496287130d2a0d741e68579270502fe27b80bf2211136e3fb84db07020de490b44db849e01043fb82c70d86146425d84bd0936136c8de8b9d0276159c989835b251d159e24d893f1282246496287130d2a1bb41ae9153074a159a1add1bd058e126c36e85a122a61bb41d3871313624aec48c8ec305120d6c8cd832b07ee50e226dc041058e1b0c25d849b07261b848d5920b0b4204ec89d86ed074e1c4c4d889b7257624644a38ec305120d6c989917106560fdca1c921486c7057c163824f0a3212dc24d806f08aa10642db84db06c60114135802d0b6a04e40ab87f70d860e040a992810b7a4e0c1e685be8b6b1154037826b009200b40ab839d0dc216d407844db80de12ec28c824f02be0b1c2db83630b960e0413580490dc2168427487f70636136c13c902c8b971fdc18d908086c7055c1cc910f04e20104361849b00de1154022802d0272054c1b191130b7a11944a4894111ae4b140b1871303c61bb48658ac3014e03a22dbc24f0082055c0af87f7058e1b0c28c849b0a06118c4a092c506361c4c37684db018e16dc18390da8b6f16dc1c08307233516de1ce86e10b42) (q (ReplayFast.packedGroup 6 0x10069fc8099024e29c217bc2f70eea4fe20c4c491002a05540808007038201bc380930f000a053409390a6800f0054014806f000e4e6419e888b16aa1dd4034818882ab124400a805b097601bc9868155008a02ac1ef8ac3020e4e64200834f21a9100600a810727323354a4b8b3282ab00148534015897a12ec5a7805b0802001c00a806f08c602a4052815488c7016c20081070976124402384bb00b610040838491177e11742318ca3078e11d403e84830912333a241c05b0802041c25d849108c601bc0038c930906331c3b88bbf08ba0054055807d09b60f9c66d44db8cd22efc6518183086e0f1c44e87db0352380ca5e88d911ba33744d5899d108619fa248c3e300b512263ee818529125062231c05b07ba016c200800702a6041c1e384bb08ea01f45df8ccf08ba0f6c2a68cda82a714840a992f888bb092c023440185a63e9a181c06f08aa00b410b8302805309b4014800681871edc3e186ba80b7001425d84bd00de030c1718701261e016c2ff81a5115208bc22e881917ae222c3f187df0a820cec3e4937c823f08bc19d405b897a030c05080a900b612ec986800500fa3f2c0018b4f1732303c70789f51c2a092444c8401085a108c63e809d01b219046ef94a501ea047a200c9f51732034421f9357045e31f419d80d9084202d4828831920010ff699a928a87f73c1c47640c380b601bc22a80c3000e005401180290156096495b816703750ea6454845c8187016c002806f018621fc2238259075202aa061c06f1586016c06180130aaa02aa061c05b000a030c1d4c045214d030e0378701261e2b0c7d3826d08aa02ac016819304b24f040dd405b89764c3422a809b014e09749ad887f1102220c45288a900b609b47d38ac302024c6c9fc8f072696033202dc09b000a12ec25e84b708aa041c00380230052508c5a780a70936030c66d8cd519ba328c12587db079a2f8c87285772399001622a826b009200141fd80a707524d6c43f88a901163e9c08380070186336c011942319460f3402d80f087f7001400184bb097a12dc1fd82cf000e008c1fe843f088208bc44088a9067a10021fec393085a108c2ff88ed01a20ff49ac833908032d3c4fa43fd934237341a78b7a87f7012403780ab0c1a096434c8391037627c40688239031e2b0c19e4005809201bc16c815505b200141ea8ac287f3076404e81c0855b05340668132800b0014080838d097a0cf4445888110220342002c2d90092001407842298b3a178a0aac3e50155001616c89f1014a01bc34e930f0d3e0b647d380070046041c1c684bb097a12dc03e930d04ba0e2c1c282ff088a4c5c1b983e707aa21f42088005046a08e4081812102aa12642d284f5134232f45dc8cc11972326c9808cbe800b05340028b4f19aa332c66e8cab018642cc4954225a172171c94740c3814e02945df4007844a12ec003927706324432003c4bd09762d3c11280c30452001c88b831720fe03349f340078d86041c18c850d063e432c8058007065a033486d4225818608a4361810700de11541358049005a0fe43c182250a1a0ab418f83fb000e33ec9c9901887f7029c286878308010ab61fc8229044a14340618783020e32fa112c4bb2292030c1fc878304521b0c083849b0dda1c4c4db8947061612ec25b849b231a0334839822505590fe625d927722a2030c3c3845500de09ac024802d04521b0c083849b0dda1c4c4db8947064641fc10b80c707f22d0c00343f989ee49ba191c50f055b00f42314229845212dc91f4229818612f408384b700de11543c18319063e0c2c18e82290a66408c8b6826b00920e4c1c2802d0bfe4b749c98cdb014e27d2114c4b7019a41620bec3930bfd0336137806f08aa011419140c3897a030c18c928a81970c148cf40c3897612dc25e83f90186033406580c9018e2d3c0be927b246a3f9c932850119f505f606480c7229e4a2c8cb832d055a33ea066c06f08aa0fec135870681972d3c0be83d104522de2061c3fb07f212ec25e84b700de11541358049080a00b406580c3019a26841fe845f99f610061a18b7887fb4c141a78b3e87f311541fc83fb04d601249d643fb897a44521fcc4bd067a4454024806901a24cec07843d184ba04ca1d4c4bd09762d3a1aed4a701a10af618f907c82fb1004843840102fa41d2156c50d07a108a62d7927482fb1004286905c820f12f408385ea8217042c15882bd219d042e88e82a722ad041e1ae84b7097a126c1d4817d0452042c9239157055a041c1c5838d070a0dcc85f9297243a47040208cd8821712f40be810b07f20ff41fd838d063a487a1fec2ad229d0fee18e91c487f30e141c99159055a47ca085c4bd096e12ec1ae83a902fa48f4114849b07f2000c08582ad2296143422f8945137e1ec418e878f227a0de4893410b8216117c4a289bf0f620c743c791c506f246a21fcc385063a3e1a114c2290d921b1c1fc4229a48e455c1c782ad071a041a0bec35d02fa12f41588f87063a45420bec2b1058e0d7425d84b7097a126c1c283930722000c7cf912d212e08a489a9133254a042c0be8b9687a313ec91643a987a20fec1d493a3229e0e2c163912e87f70f441fd914327460e2c7cf43fb856248f21e8c3d107f30fe415682b1239e0e3492443f9a28645141c68f9e87a30ea48a79153058e0e3489743a9855a) (ReplayFast.packedGroup 6 0x2bda1dcca6b15f22bdc51f8ae50e1a41e20b9c17308a611640bc85de861f1d5c18741dd84a610c49b14173a6320ee4114825300421aac0b982a1137a07720b9c253004e1ac40b98447087e2204212848282e7009c0b9823504a61ac452b842d146e220494e848386020ce21dcc22904a64c640d281dd8d6a1a8c3ea80270d62114c00c845708b203ac3b381dd0a2e2aec5648ac70c5e1eb494a831f20e103a6013801901d20ee223ec5590ade2b42234c81d0c31118e43e844488bb0d2ca4f43b98772100635186b10ec50fe622b84591a9d0eee412811a8773114c22b851707722b141a88a5c8773114c22b834f07721a8c3588fcb0ecd0ee628b8ac4860715644fc42cb914a109c95a8834855b1dec22a8457021a1512126c7e32955064622a8459032217da114c1d72901077622984570a2e2aca0edd29d255d06be1f08440835b0f843f283c1045a26f20a9c253085a085201fd48b21e90016002803f02a6022c0594153800a1154787803f035a4e640868bf70ef62b0c9ee815307b232ec82d9094835b001401f806f092a44c471786a703320ce408283e5035e18320a9c19b02a64be20ccd3991c5e0cf20bfc6d9019905a612e89bc82a7095c04b823f029a033c7ee40b1a1ee0ac4863403f93e222fc002803f00de02c402481bf214d05263b08098807f3e9c01f809704ae054c00285eb01e21a741f28bbb04be06441c881ba81ab0f7c9c8403f891605a400281d1007e05242bf81ad0252151c081809704ae3c3c037847508aa227406a81db14de32fc0cc8c250c7e19ec4ce898728a24b2c11f817f199d076e0028f0f00fa11d40ee8345149e30540ccc42503aa06620e8d2a1196d06b666a83451921035601f81490a5a04a42a38103012e095c0028f0f00de115444e81ad14de32ac65f8059184a07440ed92cb01aa2b3c24b4059839218fc20d80df00b106b644e80051e1e01bc03e847508aa1c2c0ee84b112ae267c33d8623035a0d1460a41ada6321d940d68233289a11b41358098835b06b410941dd848e227c3858b5a833306b40cc4149807e040c04b8257000a01bc22a81330292125c35386ad0df20c0c96a818b0efe252a0a4c257007e040c099814910fe222c96a92cb276e08049f74169992a0d1466d4149807e0014787806f08aa0524986856304ae040c0c8813314da4c3404b8c0102d105260c88257007e040c099809702a6122c0028f0f00de11545369349029a00b45378a5b14ea293c38590b4807f00146b4806f092a1bf401f8fd5046a3c3c0c8809704ae05241f281ba8383155c659403f80de001424a86fd1ad238bc7ea8f0f08aa00fc04b825703224d240a6802d14da359a01fc25711564c74344803f10ae224201fc191012e095c44892cb0efe20fc01f852282ff05fc2f64169805a05349a441538916001414b4141a83a198a08dc641048e4f4a083c11b19860502023d0c30562437201fd2cb1122077441f4005800a011c25e8468800b011c01f8005097a22a4083815313e230f41ad8ea70fc6204406e8b6a82a7011c118872e820f122c02340dd8e7a1cfc4484047807e041c00284bb00de11540b481c1008e026c7e8896914de037412e8133131610141148153055908a601f810702d2011c25d81c112d23f4412e898b198e4c6c6498771261a33540528bbf08ba336c03e84db00050376a5e804782d200fc08384bb008e00fc08381691666070425d8229197e03748394229807e041c0b48b330ab2331c9cc89f0838301140e08169007e041c22a8a6f01a227c4650948482d305a40e0c8bf000905a64f8803f000a05a445280d1067a0ce4117847d04f105a61ff803f273212ec986810708ea05a459a94a51992335c3b680f5049a25ac31e8cc082d300fc037816907aa07020b4c2cb007e4e6425d930d020e001425b806f00fa1154068835b0672270408287430ec21b641dc809f290a05a41a78b2f165a2cc43d6855724f105a60b4822887730d3c5968b2716624c04581415f82be111217bc22d0472510c22242cb807e4e64002806f055b30f424c41c1a7323ea45aa8499067a1bf4a364189865e512c3da403f83120ab40e08ac31f4e00fc3808005097a11549bc938907aa000c16587b50ac20df42ff8aa085970f5413682cb087e0e6436c822f06ca0332156cac307aa00fc561836103124e249bc8423073106260c48ac2838301bc561803f002602ac0c4c3d90aaa09640aac87f088d03369a986bb0e860cea02dc3bb275500fe22a806f097609b4380930f0136029c5618fa70202016c01f825d26b64c6c44093ed27f2256415681c080b75134128823f0266038c0c9403f800a029c7d3809d02022b0c0378701261e09b425e8455076e0ee402d8023007e4fe43da81d91785027639e874327f1016e0538ac307723e9c04d806f0e0209b400284bb097a115401682f7007e3c1c98d403f9102034403494d501862042014d0f5062e412a00ac03f1e45001e205843d1121001600284bb0052436469280cd1942001425d802921b234940668491002a016c0808127000e0a0438083b7120608fc0a683f88053124400a805b0052001425d806f08aa055404d8101000e1c041db81890ef6027496a93dd01a600b40ec8649214d062600a81550202001c380805b09220edc04d8029000a12ec0378455031200b420080cd2635)))) (q (q (ReplayFast.packedGroup 6 0x115422984cd040a01842458a21068e28220c8c34b01d308a41a7806113f6115422984cd032208a407487250e0a151c0e581f70af6160482d8a2303b628541e3876d138507de1a28a90839727ec11480e90eb22afc2c0834f142503a611480e900c20d1454140e988aa114c26681910e4a03a4114870513f6151c0e59351133e271444f81f70eb21e220fbc76f0eda2b4c1568a988397188c31e862715fe0fe457840e9845206444fd854708ae03a44ee88c70cfa4ff49a89417048e188c31381cb283e28a45218fb71475072e22b845910fa229430c8af281d308a422a8453099a1c144fd854701d21f5c43b87d92956072c21c8ad4839703a43eb94ab0fb221c4114889f08aa114c266870513f6151c22c824110021e949c085dd02ae188c9a8899912c626243aa8ae90ca2196c5708a4b039624f428481f684831f6c3eb94ab0fb22a7443b822908aa114c266870513f6151c35a86a30d621aac1e38061151a23041a4898503b6514c9ad8755114a2ba2074c229113e115422984cd0e0a27ec2a3845910061fec1e387a501d219f49fe93510482188c31b84470bba229456f40e98452267c4e2875908aa114c26687050452227c4fd85470f121dbc3b68245049203a40308a84849301845044245869e08a622a8453099a0644392870513f6151c24d845708b22b1457d824504922884074858115a2120c57b822915de189c26a867b1fa648ac934924f133a017c4ec828f0ff508a622a8453099a06444fd87050e4a0924510858115ee120c57d8245158a151c22b845912fe2a9417a8a4d1f6e08a457e86530cfa2b6c4ce87ad1ab50bd622a8453099a06444fd8725049228842c08af709060164562428f8d9616ec62242498686018454a42458fae1f6430241db8fae1f64a558a188323115422984cd0d46009c358801925fe29cc3b190a701d60d140458a50830f1bbc5ea417388a6116407ad0b3248242ec2de928081d3115422b857d16a502a61ef811b080e10fa030c08b015203d403080e882b310940ed40f381ce0262030c06102b205cc0308623085a42a40c18249033e10dc1d282ad00421aac22a845708b24c749ab92af09060f1c1f1887f10fa22041508d2905ee0cf42fe80f3077219a423e85931332259c45d818714e651fc57d418786a2297c5308a6314ee500c301818682b301840b9842d02b229049ab83e306a228ba0b9c34f149903a607a80a900c203a4156845508b205cc63f828f07aa06445268a7315ce42a4216934f00fe061457d932311260f3c57b847d285d06461a88369148905ce524842d26ae0f8c52c8351154503a607a80e9149228cc0acc42d07ca4d5a074c28f01ea02a403080e9148a0d44526415584a6069207ac0a902e603d208dc25907be063c0aa83c081eb01840f180270032039c31182ad03220a3c1a786a30d621d8406c845708b22b4457e8aa307ee108407a8aef12fe05645528af7104a046c18589f881eb10dc07a866f048a072c0fd88e120d222ec4cd818305ea2904a188af68323078c013801901ce06421fbc54f158906469d486a30d621d84013845708b20264180897f138e078c3314173815201847e5845c80c3018450f88ab02e6295c5004173a63a05cc2178a2682e7009c00c81e301ce4c7435186b110821d842118159804e1ac48ce830127520262030ca2102e6280412382ad142a188c44f85570b26266c8348061144622a40ac8a0d03221064247419188b2115c4bf8a1b0396188c0c841598c460562126c75712c901860308a0d113e188c0b98a01048e0ab450a85570b26266c834815982b24fc2030c89f0c4605cc5008247055a28542ab8593118e1db43378061069a281414785351415018622c845712fe286c1fb8623104620a44138a27114a109c0308fd707aa074e1158442832316540acc0df14250186505889f048e164c4ce89d9124e11248f789ff23ea350c9ff935f1f7a0564376870900c105ce1568a150cde188c013801908ae116412980e9141610dc8548a23113a1f6c510876d0aae06444cc89ab103a05cc6948a0d143610944118a2703ba03ac5b64191913a19ea0b9c45708b220744158d29143503a6129842d090902a60748a2101520d3450240a9815222a40b98a21055a28540d283f10e4a1a6413082410456094c22089ff143e52045008419113e155c50d81cb0c564e5c0ae85db142d02a60b982ad142a2884229845514460644102828f14161e4c50f80a9170d0646511817314420ab450a81910e1a28141478a0b0f262f6c50f80a980fa02a42344191944628841568a150322074c3c98a1e83a7285c511889b0d6a1a8c22984590aae074c33d9283248626742dd89d9252620043ea83c7085e1a0a0c8ca21113605cc1568a150eda19bc229845508b21e4c50f85dd17b61e9403e824d143231fc0c88a0b08d34c044ff424d88ae11643ec8ee91ea6263c2348a1a82e70ab40b98a231cf21e4c5108a0f0e1628542a9858b24e905ce15681730f26285c5108a15141e154c50f858b24e6074e31d8625140208a450d417394420ab450a8a0f0aa6115422b8459049a286423b81731402074c1949255249a494450f86010c82286c6a78a2683a71e4c2c54173855a008435184530d56006422a825303a606942c580af0e5628e2074c17301d1120e2418af9113e2bea241c89b113a) (ReplayFast.packedGroup 6 0x29e40c19317149e28c41448a7b003e005c50380ab00fe387c08841fb949e2a5c1358a9303ea1c3487b41f9839647bc54d41cb851229ec0fc824d1462090c1478157034e072c47489ed03f62a4a147c7a507ce0a36138826b073d093634c81f883f7225c12641f98f4a09c41358a970f5a2a1c0418a3102ea0f941cf40838106069e3238a808107090c54b8895051229ec41281c904e209ac0418a4f07c60e7c0ab81f90eb62a02041c243152e22541448a7b04e209ac13683cf03f6020c53c852107aa2a2c1cf81851745020e1448a7b152e225412181a703f60f3c0c18083288d07ee41281c911b2236c4989069139e51240fd831310a1068e12181a30395020e152826b0d4a09b4356807d00fe020c5038a7d051a1ca4159428d84ba0a2453d843d27ca238c54741a7879e090c44a828914f609c4135839b07420f540ab8a790396069c472428984e209bc211840f0456118c20841d3910a21fc21181d3082509ce1f983f10165069e3ed818311ba249c4ec81a71f7a1ffc0ab8bde84ab10c4990424b8dee0b5c9b5424980821b2c53242458826103c3a58f1484830f8c1b442298dda1b14155871480c3012c05740278d96119200cc40100c2006401386b105fe4f9a113c3c7088d0816125937683b71b0c07086eb2775072e20f939a81f71dc407d417385420cf20b1c305062e4092033c6cf1f41006600c93a913a60b6411385ff0396076c03381730fee058c1c88205048209120b9c06703b6072c113801927520b3c22c92810482454a033c1db0396019c00c89d3044e09549d482cf08aa116493e925d229e1bbc0b941db839600644e993a905b2089c2ff81db07220de40b191bd0fee46e20edc1db039600644e993a905b2089c2ff9213242e46ac3fb837f02c5076e00c93a905b21a8c01386b1063a0c1c03082ff0d061d848cc41cb80ce00649d482d908b2479411391ed0b76274c22a84531702076c8e1839103964e040538a170686018454441db80324ea416c8027063a0c1c8f581db22cd089e033801927520b3c16c89d3004e1124229845508b20e041cb8393045247a48f291d52386089c85091a7225e1b0c376830701c204f43cb8d6322cd08a61c993a9054a00644e98455040a08a412283a70482105c92e891b2582061a122c01927520b3c013913b063a0c1c8a881db2245090603386c30dda05ca114c3930702009c8d5831d060e46ec0ed915c82e70e9c0b94205804e1164908831d060e49fc8c981db80c251da0b9c26527520a9401386b1089211543cb841712362474960869b030e0a24177832b05fe460a033c01927520b3c16c82a513a6114c22a8459244a48e491e91cd22821bac0338173070246c41d38417120a0a320b9c0192752114c16c91cd13a648f435186b1248217fc3fb8163072247ec18e8763247d058e0b9938115b903a624e852506464c1c68c40db91524c52010d03d004248ac28490588057226445140218a02058a00cc02101d21a8c355872708a6006422a80e90055008600c845301d21154010802b9fbe2aa2010c0db00421a8c22981db21fa0fac01591fb06320c1418b923f22f2416429b81f78856243a0edc0db08a6008416d802b23f6114c01091cd1f8e11641c88393215a06f44f485e303ed036e22980211f8e03a435186ab03b60aec16482c5055e43f491e91cd2282036c1ed872c83b7297400cc0e908aa114c0ed8fdf1cf21a8c355872b0042115c91580270d6200643b1929b0a1241640d580ea83b7008407486a30d62114c5588763075d0086074802100c229fc1a28ab08323226441641638a3641aa010c45908aa0084250925902c6114c7ef80e90d461aac3958e7905b647540159203032206f485781a10b7a28d41c985e283230084250845501d2114c7ef8e7902c61a8c355872b05b600ac1c892028057106445484408043058c01082a52751008622a8fcf02c6114c7ef845900420b4406d93a718fe0ab4530847714bd00860b1802108aa3f3c7ce8187121211542298fdf0d4603a4355872b05b63ec40158e7882c7058c229845503b64efa0b1c45308aa3f7c07486a30d56058c16a872a82c7114c22a93bf0d9e06440108fdf01d21a8c35581631f620ae42f388fd125a0f4c3f8872682c7114c22a93bf0d9e06440108fdf01d2128415d91d50bce39e447e802b8fe224b41e94021874a115422980210d56081401583a508aa114c7ef80db02c60b6c9d4416388aa058c25091b323aa0e9c8a341639f5a3ec41d38f9c81b7008435582d1054100ae1d286b50056114c22a845708b20dbc4bf80db09423f647e98163277e0de41c0837306fe4e046fb8ad70c02416c1b486830cc22d120b1c0db0942058c1b883151f75058e02186cf08b2036c2508fd908aa114c7ef86b11f620ae42f388fd137e058c1c1837b1fc63eec2dd878d1ba2277c42084e52535058e02186cf01b612847d882b90bce23fc4a388d504e6115c7e984591fb20e9401586b506de25fc22984551f0a4d9409e846702c613fc28081e3168a4a6c82d8fa50cc5036e1d2845508a6008435580db040b4efc0ed80610545036e22a8fcf08a611641c0837306fe4e0406d91d5037a42bc0fbc1a11469076e22a84531fbe03a435186ab04e61cac73c83eb05c1072e229845907260e442f181731555064601b80431f2903a60c880e9054a)) (q (ReplayFast.packedGroup 6 0x31643128c5483d31abc350876283a71d943a886730cee4acc0428623111e222411e8675046208dc36c885f0ec6085435386af0e863264a5c84150b624c3c0e98e6d016e0a0419f81e91dda3aec0f882ec83d307a44448237082a021414586010c563af4176cc4305da30ba0f4c889046e1054042867318b2354c67b81f105da3ad20e9c623046208dc10a86730cee4acc04281d303d239947758f1903e22fe20f4c623046208dc10a82b70a4a07a215bc0850ce219cc33b8da51b4e18ac62941e99cda188c1188237042a07a4145c0850ce219cc6df8c5b0c0207c477741e98e0a3d0404286730cee18046e08c591b4a1db40f4920e83a73bb41838eba810b02140e98f2c810b074c338867709f2141c27f80850b060e5c7818efb1c8d021627f8f0b010a12fc1cc408583a63cb427f8f0b03a63cb427c80851e7619c433b858309663c72042c1d31e5a19c433b80850732160c2608e26810b11d41d781d31e5a141c27c8f5700fa129c04280b706423f941458e47099e3bea145c033056e0994253805f089e19c433b8589021e021c46292d12576347c14584d7065622b46f1813d29420cb475e4085875e1b6c0428eb91a7e0e6a042cf57094e017c1d781d31e5a141c27c86230066055c2278e0b0ce219dc79d8e4f1ebe1624a3186c1021e178460682c91daa021c134878f0276231404289a909b222b21d7c1d31e5a14147ad41d39ade074a1d3c05d00be257a1cfcf1d09663c2a1cdcec1060a3a321ccc4f91e750e5e1cb85110a0a3c921cbcf3709f23cf20e9c6730cee4acc7ad851d1c9d068e33886730346319c62d862d18e5068e338867309c2068c6d9411187aa074c46f83c110fa04421cac04528b504561c9811487131f243dd828e870714e4059437f808a2e54016812714d9078609e85bd08a1035600b80d503c210bc51241e18686007a06ac017085a21040f080d480ef01dc5bb41d7914a1f44217886881a7034c3a682fe82c3075c32984c30ba23b42000c001001a05820ffc883110208fc7bf818f05663c1c15140c5818a07fa1b8c6cb0f622e5c4e8855f194d0dbe38c868f0e2d033637c900e80330064066417f803205fa061c01901850da600c9484817b006405e42178032085a1acc01910750d5e00c8bdc86a300647ee43498032499a1a3c01928990c4600c87e0861f006464342f780322d8217ac01908050bce00c840485e300645e942ef8032230a15fc01926a50ae600c882e832700640c942b380324ada157c0190ed10ab600c92aa805b0064016428f80321aea146cb4b13e90a2618c8f5a8507006404d8591026509de4df880b14d109d696b938501c109362258323007a4fa20fac24703e90646123819083bb22740ee40e98d9203a2054c259015106be45481ae836f0f7c0db41fb818e102a02bc0571ff907e600c832b003e4eb2007c66b001d07d644c8b7e83bb0f349e441cb913225820d3c4211aad068e321863282930b0c7b340f384862eaa012c10325a9005e00b801f262e3f2c5014017804a005c00f8083868229ba00bc01700ff09742394025868a007a00bc08304d609c41cd839901e611ac0bc86a5004a1acc137801700fd020e1f18082822308b422140839406007e00f826d04de49ac04140f3a15209c413583e705060e641cd87cb08f50356135802504de005c0794083803e09b413789c1066e2204117844504d61a9401286b304de005c52b842f00ff039c0a4401f81aa28c40418a4f03462a5c08883e3085e10b454d8a470486007c4cd8bab20b62a3a00fc1a3152e04442178a9b112a0a2453d8825085a291c03f801f1266273ca24830b109904460fa8a7901aa28c40d18a97079a020c527807f04e209ac35286b304de0f8c1cd839921c6458408883110ec2471a0d1c083149e07d453c807f04e20094136801711520fc40d58a0703461a4452380e701b2405c81a83a72055068e0418a4f0356281c1368a9303ea29e413886a5004a1acc00b81a3085e42a454d8761148e039c3ab80d920360e9c81841a384d6020c5278a9303560fc435280250d6609bc00b842f21522a6c3b080e7061d020e06a8a3103ea29e40c1807f003e0a2453d89fd04da0f2404181dd039610bc8548a9b148e07e40fd828d057e055c0d381a283f707d453c80d514620f240fc90a9148e10bc54d8183051229ec13683950f962a1c0ae8645212e0aa40d141f9a152291c06a8a31003e09ac87583950f96423c0ae8a8683bb0f9c041c2a500fe020c0fd808300fe09b41378305054e44820e5c27104d609b413790e3234a45840e591288107020c1c481dc81070354518807f085e10b454d8083148d07d61ea827104da05b61df83bd10fe4b3206ac27104da05b406a8a7882db1a641f2816d148e0a2453d91ef1536209454b8a93113601fc00f826b0d4a1acc13687610eae21344f28931076607d486783a721d107d603f8a9707ca2a4c44d801f051229ec8f78a9b104a1d5c42689e5126207d40b6c27104d605b4216839883eb0a2453d8a47060a51220eec26b04da0a940fa810683970bcc178835906ae09dc13a8cac82231f440ee91ef08f5007e00f807f851229ec20e841b15364c64523401f803e291c3d2827104d642a42168a97074205e454387ad26322a6a00fc7a504e209ac0e58a9b03f228c4217839b07420f1c1f183d502ae) (q (ReplayFast.packedGroup 6 0x6a67c48034830f3d5c02a8547002a0104037865d12824b1470580e11de905d600a80550a1e14346b78db71cb105be33986771ed635b479c406780ce038400a804100de11840c085bd029302147a88f5f13c23d020a2c055002a13dc28686730cee3a5c6b68e8280df005402a850f0291019e441823100de019c7068f5e80df00d403789d300cd04ce7528e091d35019e0338e8c80df03844a092c500de3c7400a86cb00aa31ac7ab406f802a1b2c02a8035205201bc11386e718ca3d5a070c01500aa00d433a867701c1019e02a8015006a19d433b806701c3126c24e8d691e39019e00a806711fe251c367804100aa4c4c191854b01c2396427b8db71e6d038633b8673010a3d446b6801500aa15dc2a585b30b8e13dc6e78f3881270b749bd40558cee19d401a8093093635a400a845b1e763c7402a8ec51eae021e01a89d3010d024e00a8035047a08ec118823702663cec25d84c51e3a3d5c70586c301263d040b78e010b7a038449f894125764b140a280b702323a341c68ee3056a4d541e68186828b05147af416f806a02147a88e6d0076393c094820b01d9051600a85bb0d8603844a4894511ae26fc0ab4093826600d479d84c51eae12ec78e8e19002a01f40428f510ce219d4339858f13c207ac6068f5f1cda3b5402085c701c205143c7893f129225145cb891911ae26fc3fb800f25ae1a041108183048637e404981a882af00542e3804102ae116c0428f510ce219cc2c792fb1ba2178c6e14145802a02147a889e1181a3d7c1278ed4826719c433b8dc882330054155857680ab051401a404b80da0b5ca0540159e16046479d888300aa2234785803502de28b44088f570cee19cc6b684931e3a3cb42928133002a3a349bd82d90f0e37ac6ef4015810a3d447858035009605bc5168f571c161b6c237849b1f1a005473641339e1600d40b784931e3a19dc3398d6d1e5a149472781751e1619c433b8da7023208f41188133246e36a20b7cf0b006a28b47ab8119092619dc78e8f5b1e761e042ad8f2d1c1236dc0a9cec10626393a08cc0350ce219dc260858280ab09547854035847a08c401a813500aa00d40a98f0b1e76081471382d31d1a084c72781191e5a38246b780988233046415480851ea219dc0b78b6f1ebe14943668d2712bd084e02a803502a63c2c1698e8d00a202141098f50855302147a881751c9e0144109d2db18363bcc1868ec082eb19cc33b851509fa3d6c6b68f2c82a73cec1028e2705a63a3422d86cf099211d44af82a91a4e152c08c81498426393a01ac035136504be9628c5e806b015471382d31d1a043c01a8f0b073e12fc0a48f56806b043c1028e2705a63a343678d2712be017c01a4055840a389c1698e8d02ea3d5c02a8f1d00be04bc1908f0b0d9e3ecc0878035857600d2097c6710cee3cec7f58f3b05a63a34713820502ea3d5c02a8f1d047a08c40978fc11e16084c33986772566054c6bb42138ce619dc27b8e2282eb19c433b83a705861b1401a810f02e9081671386750cee126c1028df11ead081624d821300aa0c841028f1c865b3bbc6068ec6864308f433882310cee4afc30342d385a63aba176c48d051d0b4e1c2823111061112109c49b00aa084c78e42b7981a3aca145c08509de3d4212ac08502de3d420bdc7f702f5056e0c0893f123204ec3c792d70d9606040ad8945079a309a113c6750cee1bd424c42139c4e128478542059c4e129479d41f19aea3c620ebcf070059015633a867700a9074e0209154830b1e343c781851d0d073633a86731d9a35d479441a38cea19cc76b8d751e9506166068e7682f3128c76441759fd6162c79d415b8302010468a41538a4a3cb2089cecd1d9e149476540879c9e0c5c7464085810a078c08981d703450216043815302ea05e404286710ce6056c6df8dcb0c5e36ca0bac153010e188c44488830ce619dc219817910d6366c6b686311e163d046a28f2c82b7056c31c86251b89056e6dc86291b61054e0438157010a19c433982b70346316c62e81f102a605d45d34153810a19c462d889f02b606140e68204810f0214311888f047a220c1188237010e084c0a98c5d069e0d341a2844716363074617812d05a614ea0e6c8830462089a0a9c0871cda07bc7274113810a19c433980f71b9636fc31a8c5a81ef044c630862918b1021e73681d30ce602143118671046e021c07b81cd1b9636fc31a815318b5073631181d3010e03dc33980850226188c11b81cd0c52054c62c41cd846e054c63041138c5619046e240f79112220c33a86730b522192043c0870ce619dc711408783a609547a0813d010a188c11d86710cea08c411b86730cee113c3008dbb1b8236fc6d28ab7113e155c1458dc50c821d5c62c8e1b1e7a08542c485830252043c24d8eb11c5a2fc45fa8033069a021c462842501ee22b46a981cd02250a2e311888911061f4443241d79112188c0eb425583a602143118231046e19cc0d1821504aa0bb47a5828b1e9602143118889110621947a688470b8a36e2145c673010a0bb41c983191d0d09560d186730cee4acc0428623111219c479485b91b6236cc31482551b71074e311888911061d940e9886908660a2a176c6010b7236c2145c1e903a6188c33a8673193216c42f081a283e3155c62e862b1b81068e0428673034607c431d8ce883e3) (ReplayFast.packedGroup 6 0x95c0808030829b0d145e34111822205345958cb510c607020a6c5690aa62cc44318cc4822332dc66a8b330aa2218c66340bb86c2108c08840198db60062031c07500e200c201ec6cb007a1e3c226813b0b8e06041278027127e251412192fd03ca24644df92d706be1ecc0c18825112a214446989cf0176018c47741498092144a0a3c2c90dda205a013c5c70d024cbc01341458fca5242060c825083e03020a1c253296504f695c90c8826704ac0334119831e046c12e810127f200c4067814f05e9044e0d88f9480030004a2d40f780020e52074c00106fd033600080cc81c300040c440dd80020372003c001000d016e000805a8173000423640b7800211c2049c001200d021e0008a6c810b00047b6407780024f7a037c0011f8501ae00094ae80cf000417740658002053202ac00100d5012e000936680870004984403b80020ae201ac001112100c6000823e80570c4440a4015894a149402f88cb0ae9003e00080770929003603c804f018e09bc60d80ef0256048c2be8349275d002e63b80f680030004005803b01ae021a005c00b1c9e16cc00080851ea219c4339865f1cd9002e02a8547002a00d40428f511c9e002c3678043001a07ac0078f5703e604642bb89a5016e0b044a289bf005606cc76e8ee71bd623c2015c00f1eae002c00a80550a8e07cc08c895f08ea15dc1528ead006a011422d84c711e9003e02a8015006a19dc89c800f093a3c72007c677006a44e40428f51001600340f58015008601144478577134a24fc48c800f1e320a9c751826d00da092c02583a5082e00ac765400f9b6e003c796402b828e075a007c00b002a010c4d2893f25a64b440428f51001a082c01a804500aa13dc29287951832003c10e8e9a801f015400a84f70016010c4d28525128225bc0068035111e08f4025833b006a02147a8820b008a015400a80b5021e16642ba400d800239b2005c0011d723a32000c00f1c1235bc6db8001041a300c72c40019d1a005400685bd01c2003c0ba813d03a636dc00081ed1c9d000600083931de500060078db709a6002c000803502de396c19289d31d31003e0058f5f001a04f400a85bd000203840208055006a02147a8800f0a1a143c27b8f371c8a024c49c814503c64d044d2400f9e5a005400685bd00820384230893f12324b4400086d30cee00d489c8055047a3c743ca8ead04da092c37b804b074a105c76a879f070200641448e8c801b0524005c055002a0034005850d09ee05d400781cc801b005436580e10082171c2328945137e252446b87a502ad002e00580150d96038402085c708ca24fc96992d10cee00d4000913900ce0a9402a86730056003c0d18ecb1ada1b440e6806f0f2a003474e826f0e861bdc147878b172e1fc49c5400f802a1b2c07080410b8e11944a289bf1292235c49f891900021c14033803500fa19c433a86730f1e093c09d824904c61a041af8b970f6610dc6578243112a003c97881f51bf100ae96992d10cee00d4000913901c2015433a867304e20d546ba81a31e3235b436881cd00de1e540068ea90e86092c37b8365051d002e00a86cb01c201042e38465127e4b4c33b8035000244e433a8673005600c400582670e6e01940378db71b2d01be02a85470cea19cc0e68c19022614940f84065802a1b2c07080410b8e11944a289bf127e2464000870500ce112c3c7824f0276098c5cb87b3134e225414389da801700ac00a86cb01c201042e38465128a26fc4a488d7127e2464042800b0f1e093c09d868106be1ecc12181fc801700c400a86cb01c201042e38465128a26fc49f92d325a219dc01a8001227201540068e09039a1cd403287b30d2a3c7429284df001611fa032c0310056005407085c7010a3d44424832d0516078c1078de303a500c600a86cb01c201042e38465128a26fc4a488d7127e25e4000870500ce00d403e813d0f1a4bec6e88e0104ee07845cb8243108a4bc2015c001064a0c4c015806501722114018806e8173005436580e10082171c2328945137e000401a87b313a60612037c677006a44e402a801510920cb40378e09039a03a44e98e7e80df39d41bc8eb280cb099400a86cb01c201042e38465128a26fc4a488d7127e246403380550cce1e3c127813b04c61a041d5835f0f66090c21b828503ca512412680b9126d00c600a86cb01c201042e384651292235c49f8979128a00043828067006a01f409e878d25f638040f08b9704ee079c978402b8626005436580e10082171c2328945137e252446b893f12321e9433b8035000244e402a81571e3a03a4099824b074a4b5c0e68e09001b0adc75e4001800236dc6b78e0902a63d6a000cf2d1eae019c00082b112bd00060068001005601540378677090100ae02a8547002a01047ab806f0cba2504962893f25a2382c03380e10f021c3474b822912be02dc01885251ed611fc1b8800b0d2e050a000c0550a8e00540208f5700de19744a0896f1292235c49f92d11c16019c07080350f0e0ac44af8ead0062149423f85750002043c0cf9378801b019c152803503523e240c38f5700ce0ac470b80550a8e00540208f5700de19744a0896f128a26fc49f92d325a21b0c705806701c2257c05b80310a4a3a6423f8185001600340328063172e1ecc26e81d30e1a00ac2b841a980ce0a940d481871d05))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4425790fe815b12a42558f96805f03ac89b80ee80130024017401982560062004c009031207340568009031243d202dc52500b50276445888100d2034439e94d50186204a02dc79512aa253c48689710daa0d2c1a6857480771b0c08b82c90f0e0c8c4a4891706a500be00490f48053074c1a789e68033013409980c500c5002618c8315242a06c43a18009002e02b40808019028e00a4368803b0ec100a600c80291df606c429b8009015a04043a18315005e04a43b2812b0ec61a7436c805b052204cc8fd8315013a3eec2569212813b0c5404e402f803200a477d81b1018e14dc00480ad02021d0c18a801702c20a941498765108203844f1813505d234d441a825103d21d8c077817f06ea1af401785e711fa26fca2e857723f247f49008f230d2a1eca070c0c70a6e005c09382f7055a03840a5883482c30cc4063801704fe0114093806d037e0d4415980e080770cc437b803a80330024056810103621d0c00c8147983e0cf200cc1b10e86311c0d88009093602b40808743062a00a40a3829100321d8c09986d90db647ec04ec2a50139006614980a70202005c0f4801909a1051e0d880290a6e002405681010e86051c3b2812b0ec61a7436c805b82c208cc592805b10690586063806b006203bc206804d0741051e063853702021d0c0a389e3026a09443b288350ec603bca5c869d0db2013468e83a2828f031c29b83310202005c022812705060764070819302962c9441a8c3c80771c9c188803a81631bc4452815e815b0784014409da8ba15da01fc43f0d0608bc1ad4015813a1d8a004c03f002a00240d98181263e02c4183831d015a437a058c1b3263e0054004818121f20c2c86980ada9a23c54353869f0e96010c393401583ca00240d9818104ba1114407803f263e0054183831d21be3c541f18210802b06cc01f931f030200240f2825d088a203c08780ad09363e3c87c830b21a6034c78a80c705f643c410882a505aa431c02e8015097e2c5487640159f1e043c24d89e321e609143c284fb06ea2c4484890ed006612d400a90ee815b00240d9818105be079c183831d03e6097498b8445101e084412d921a801306cc0c0803f263e002405680b1060e0c7486f8f99223a3c5406382fb05921a9c34f814725e6102437f812b038207420a3c1b3007e4c7c0588307063a437c78a86a7223a02b47cc82c9018e0bec0048181278a061c88889e3095e091465b81a905c902c60568009036600fc98f818121ee3e3c87c86bf0f060b2418590d301a63c54878869f0dfe043c97990ed0a0200dc6a581eb18e2051c65b90ef0346431a056c009036600fc98f80b1060e0c7486f911d01a6534478a80c705f6442c35380ad025200949e29111268e05e488340b1801206cc01f931f21ee43e43c1830b21a6034ca688f15018e0bec35380ad02520094879934721de07c42518d88815b01144f888ed09d6094c0ea8055015900260d9803f263e060424d80b10012079c183831d21be3e6488e8f15018e0bec353931d0dfe048c095857d262e0704087830703660c7486f931f1e2a1d2c34f86a701a6442c16480c705f606040eb90cf02c20d144f38c8b1912325c648910109aa108431e80512796323c60a865322350586164831d263e331c65f8cdd03a61354210910119a6309402881612795070617283dd054602140ea94b8801302c40d9803f263e06040c389e300120c1c18e90df1f32447488880d329a23c5406382fb05920094353824503520b9498e808883530ed404282a304a2073a004c0b1030e278c0d9803f278a4c7c0c090f71f1e43e4879800905920c2c86980d3018e0bec878824509f606a41728cbe830f06cc01f93c5030227c417283f107ba03445eb8009060e0c7486f8f992222441c069811d221614f46274009807e06cc87b8f8f21f243cc877811d061631c4869800903d902c60d9803f263e060405881290dfd02c60d9803f263e4f140f980a7024e0014222888110c602c4183831d21be444488380d3030e442c08581c0816300140d9803f278a4c7c87c90f30616434c069818703e202c466341f3836600fc98f804503e60c1c18e8c1b21bd07ce0d9803f263e43e41858c1b21a507c6878852521dd07b606990f083d743dc2568f8e83a7017437682c9006e1b0c0e9403f83ce0c1c0d9803f2942436a01fc1b3007d079e0d990f483cb1bfc0c041e1a92603b20ebc3b7053e01aca5c41d3a59e1c4c1a1935c839b4c5c3b241c18a4a331a0d9c0290362528418c8315242906c6182831522e106a61da8bd683470f5c5eb418184be06020c7c6d11a7d06060c78181034627c417482e121ea0c6490a86f7002e51dc3a186d10036033c17e828f06da20e420941a3831e00a40228c1a830f01140368186833f1fdc82941879e2a031c353818705f5063e0c7818121e9063e0c0830522e1061602582a283030c1c18a90db04be06143a194a106360c540c084410d0622a43b0828d0da21b6480687f72021062618e9116830f005c01682a303b20dac1224185863a0c5488b418183020c54183831d0636434487494a11ffd00a6a4580288303438c1828319062e45848e394a1206902f606a80e705664d0a037c85500dd00ae05e802a82eb154467f41718fee31d416389cd258a0dba0b7c22f284d059e0c7803082af059c0b881f882a7) (ReplayFast.packedGroup 6 0x10fc220822f288500de97f801306e60f9c0688211067a057c180823500790006004800d0032009c01b9327007e05fc02480f100d20cf411a822f087e0f94000403f807e0dcc1f380d1067a0ce40af8235007a09e203acf73202a40fc0149036806f005c080833d00d20afc0788013009250b41bb848c804f00640068009009e4b1c01b89f100320024993937b009e4bfc963869f001a00dc78a81cd000a01a4289849b0252049c431916f263a111412f887d07160dcc20880270286022415881c080bb0c2c8b940419956324c6128cd503963372013c307063a468c892909d22fa457c8cf8041004e0ac43c3841b195500de034869f002e4e4c19e836906720c04080836702b202d200cc01907c64d5a017d47700e9006604a872500120b6c12f800d01a210fc117833d051a1a0c017822d088221fc1e1887d0456274c275931d01da0064402814b006e10543a881d306860d3c08e8d0f186633b41dd8d0680334c742758009012a274c16d825f0d0610fc115844110fa003439280d1045e0cf4116887f07860a34076802f0e3e062400c81150346017403d82fb03a6006c08b811d03aa12e4824407b8e4a034419e80d30e3e274c152849b01d6074403d84b9096a26845d491fb1622485203ac19300ea00dc0cd830922e600a48b6417f801a126c0bf81a3022a066c18f921d005247fa04ac1cf00fe13ac98e800d07c63f2c21d82e7087e21fc43e888111520254115822d045e0f0c19e802f051a000c38181d5100a052c20a875103a60d0c1a781d79a1e30cc67681f51a0d075600482eb01a606242a2801903a203ac0e98343069e343c6198cff19da0c0c68341d383660d1458283cd167103ae17c80ea83a30c3c5d782fa839f01fc07641cd801a126c0d88143035e06a401481c1a2e60c2c90e4191839206420d9cb2116be2e4c5cd81cb169100be01781b30686343c2108c3283672c842108b9a83630c1c18e9125233e3eac014917c835f3efc1858fa2835345b418591fe834f3f8406291ea83473efc18f8f74833f013c973419ba09e00a48224193860e0c6c80990271ee200a4811417f863a0c6c7bd90872036417c014c029068a074a0a1d121061644fa08ad017063e44fa05fc31b204902766b5837680eb4484184901680771de404e40379f460c247ba400d8012003436b82d1273a06bc9c5400d801a02fc4f8803b26ae01d408a880506620cbc00480bf264e00ec0f1800d09360e2c1c68373043205fc01b90a92632050c1ea8aa107fe4d6456181930996151418f8657215647fc91085c7165d05fe9bc83d9273d00de18e831b1ef6417c8458ff7006e40c208ac009017e00ec0c09356807b21f4209403b801a02fc4f880bf00ea003424d931d06560024391803d0d06183421f844107fe4de4115822f10fa2204454842106762a840c48019022a10840049327063e03647df91ff243a0b1401d87f71666069c5984115a09e41440bf8783058e1fdc08a8cd5018232aa0c4c6dd121d00f60048181100a00f41ff88a5088a08ac452838d06e60f545ec88670e960c04009801b01e21a74150403d831200241c59327071a0dcc1f383d515422b0c0c9831f01be42ac8ff8ef71df248848d7920503de00f20c9d04f20a241147f790532056411c3a9844b0b8e1e9c13481da831300241c59327063a0c6c210908720be3fdc1ff86c3008250fc1c683d526f2422c5618f7b0b8e41941648d73134506069b0801100260dcc1f383d501a20a8461e88a5059611143da811e822f0c7c08b8fbe817f01d40c08189017e01d40c0904b03130c740c3c31b20fd060600482cd0d061d920b8c78f02e1006600c831d063641020bfc19f209d052e0a583070636407a03ac00d001201d4963869d0d3e01a4076935706e627c41ea815905421e4427940c5834242e203ac00d00d70904076402f869e0d1458b84211699003600480c50019006681a831f238d003600c800d00ea01ac12f825d262e00bc096876501fa03fc697880482c345c4184904a829740d4184916080eb003403a41478fda066c04382f0802b2f5c266400d80320024006801501c3412c05fc31f242900be004939f074a0b3c0249361264e00140a4838b06e6485418f904f20a6411c8228fef2056171c13a400d8202005c027802f0252003201bc037004d00be01780bf009e040400b9327296e1a7c0348f0727f21e44070939f024e0d440c9814681c3005c4f184cb00f22b0c178836107d102fe0278017014e05e489b80be805f013c08082cd296e1a7434f8069076e3c1c9fc8791005e08ac4f181d9050500be0808031024e00ba00cc0090032031636b82d10dee03c4008808b053d00660048019018a097c12e80e101220ddc03140e1859a0f5414d40c5803201d6004806b258e097c34e83d5053901ae0708008805b00c40c980848033058418d831d001200549b88009063a058400c831b002a41fa00cc101002e013c006c12b00d60b3414881791e0e4fe4077802d00320d1c018814b042a0034271839c80d7013c08092c70d3a1a7c0348f0727f203bc18080c500ea01aa006c01702f24fe400684cc82f301a409940158dba00520b0c00902c2121c9cf4161801213440709326828f0764018413381a2462c15f40eb802e09f417640e1859a097a062c2a1068e064c01840c3803a0d42056d3d5015a)) (q (ReplayFast.packedGroup 6 0x4c9c1c2800d021a0334075410d86960d349fb40819a2e3dbc387870b016a020459940c581c2086c00c8003018a151c086811500020f9c0be411581c201a2086c2eb00022a84853838520b60334075834b069a4fd45ab81dd161d03ae000838520b62a84217805e818b038410d80190006031499384d080bf02d402f83ff0002106439180f3133224c4211944921060d3c59440c59a2e3dbc69282c90189038604580d381da03362168000818b1e1c08e8b32805311e418f83190051030e0ab838502dd02d6581834f177d012e02582a080bf2cc41a78cd4805300a4801403b88460002019c011018500a6802849f201900861c380008027033400990430b8e00ca009c0cd0042410c019831f0d9600ea001c0130006017c120802880bf0cac00f82cf02f20ce202dd3f911024d6a014c0030032004c195801f00020e4413e827b02660e141c993f9067604140b780e71a56038418f830b2049000e000842d0005008e0628029063e008c94b4029a0c242240148f7c807747648e88fb500be47c2011d15b249600a47f4400380260cac00f8001072209f413d83e30266000c12c802306d2062c0dd4023800600041f1801307220b3c0de4021819a410c81b85c701a5000e000842326b20f8c82d808b002609ec05a83930656007c13e8133085e0de41c8801900420b9c1b48679067a008c1c1822f0816126c0d28003098212dc10f803b063e4544937925f00b649da01dd01920d6418c02d907280074e6401d831f0b120d8c5a889a1098e179400180eb294a23ac11292328077126c82c903b20324204816907d071e05ea010c00108464d641f1905b0116004c13d80b5072610bc13e837907220064195801f059e0a4c1488d2b007616cc070831f0142008409b8d5920f6172433183591a9903862ff83fd007a0cd2010c5ff1a56028419a8021021a0384819813b1ff100ee009827b04fa4f2c01d40a1a0da3de201dc3e30002004c1c9842326b2416c045827b016a10bc1c880190cca145c05080eb063e00ea050c51701d642040508ff080673ebc8e491d1239e40dc019815081c3043408a831f01c23fa48608ca5252d04567fc90611efa3294844400d801a0c7c103410d8fee043408a831f01c2056c8e04115a0ba056c817410d9fea0c7c85f40eb96e20d3c6da40e1a4961fdc92340dba66e41b47b940d3a06e40fc7b99039071e017a066cfed063e428a062d15b063e407205fd0370612458a058d169061240fa050c5c70b8a48ea04ad09b06123fc2044d167061240ea035c0cd0929004e195801f0002006404583e305c60ba482d82930522004c035808920b601e40008423212902260228b951ff6507c12c81fe8027006485383e305d20284045801302aa0d741fd407f96120d3c5f440798b163fac692405f80be268c6228941069e04ba039c6b90a5501ae086832f0b163fac86c40698032429a02ec1770ab900fe24d93dd2262435a01dc225247d00de6f98c691bda16ac6f4402fa29a0c5c88a90fd093e4412013c279067100666c58000802f058c805830921b5004e068816a80132d5c58794011725000600480010032009c00b802f0dae4bfc9638013100a0bfc353872a805f005c013800900324c9c00080d313e2097c017804901e20f9434f943305fe01fc402402f802e034c013800900324c9c017805d006e02fa017c02f002e034c013800900324c9c0358095006f3c5434f92c6805f006400b89f104be034c0048fa7005e0f549cf402f8012006400ed3271fbd005e01380190012005c36b92c7100a000439586f7006d005e00b80090002006401f801d005e009c993803b03460224062403b802e00240008019007e00749cc9327258e1a7403480c500760cf201fc0090032000401f804909da4e7c47a80f102020a6429481530d3e01a419d80cf060207641a8403f805e009c0048019264e000400b80c500ba3f7c03c8ac317ee1fb405f804f018e0f54178402f801200640008017005e00fc00ec04901e201a41b4833d003a4f6a01fc02f2732009c0048019264e000406280951fbe4b1c34e806900e60cf2017c001001200bc04584ec805f0314013800900324c9c00080951fbe4b1c56191310d3e02ec3c893dc804f00fc0138019005d00fe013801900121b74000872b0dee02c461e402781b6002400c8f8926f64c9c000802713e22c741bb825d262e04b44c58c3d007701cc7ef40278012005c01f803b004d00fe0048019030200fa06dc0c501a700640008cf2818b0064000808b13ed02fe04481a2812b0c7418d905f1ef612b484340278d06009a03fc07f038206a402e84a9025245ba03fc307063a467c8be84a9095a45bc0948faa80d70c1c18e877d0361006600c806b01c2006418e806b030d01ee11982f701710066035801902c201ac1838019017d01760d781a900f612b402e406b80fe01aa044c07b063e413c256904480f7487425691fe807b03147f04027887e062408f4019801209f469f400d9c9640fa000c0190012009c000800d25fe004c01e880505fe27c406d8210807b0064000800d005f27c412f931707ce096a006c001004e002400c9327001a20140bf804901e21a7c17e82ff019e27c412f825d06e600f4222400d8002009c0048019264e003424d93611f12004c0174001804e00640068009000200fc4028037806e) (q (ReplayFast.packedGroup 6 0x1d94211800f000609740988b1d06ee04b4397898b017203fc04c805107260e1482d85830936002c14d9327004601d416387f7008202061a28c9480eb01d4184831f22d5002e007813106ee097458e898b000210bc3b28003084602e404c838520b6160c24d935b10fa0e4c1bc812d01fa03fc18782e717ae0214353819506c62d4404080530b66002a040c00f02620ddc12e8b1d1316000421787650006108c05c8099070a416c266858280d751ac1a783451609017e5ab834319cd0026004828c8063000c4f883e30061016e000841900b606cc1a181d680b7000420c834f068a2c5c5a68b3b03ea2d1a028c051078a421a028c309063e467a007c001290e003c0b480d104ba000421683d520b64d6c43f94d329723264028804f06f20bc40a382f3077e032409a805b17ee4c9202dc003001e0f549ad887f02d20144000837900be0974a69842d1932013c17981352972051c43e857d00b5017e963869d032d016e00783d5000201441bc83bf275e126ca69842d2972013c17880c9085e1d9406880c70e9e0e4c82d827d052a0a3c3d184cd00a63ddc2d9859f0015014600783d501ae01aa00acc85192e30540fa8c90801f0004a43801500be0594000842d002a017c77d825d00a2000c4a98cf325e64f8461c8c9901de1a7417980c7026a435c2a3800f0afe016a03cc3ef037901c686c93c50f0a1e1c065405f802a014406b805f07ca01ac99386e311924f2a035d05b000210b4211842f000610644a9851f00820d146428c151922064464b405f84ba0004216842f093600540288c392972326407782f3010e04d40ce85470b0212cc02d83930dc60de41c280530b660d5c331800b80be01ac0058c7880d746dc944928502e2479a02fc6630eca000c1a284e7001630c467c86471a15016e000842d084610bc4a9805e8077341c6198d050b56343200ac001002a521a004c03b00120d0c6838ce728022f3a01dc34f068a2d1c582940116710056000842f000200ec02793e10eca005412e839304d6035c0018419085a1cbc1c883852972326407780d120b64d6c17980c9010e21f409a85830a8a2f5c17392c70d3a415424b86210bc603d4418805b006d01a667883451b31016e0018345069a24a4a5f8c1502ba323200ac0010076013c9f084d1001a160412e839301ae10b43978391070a52e464c80ef26b6032443e8015037a00041c8842d00060674a0e8663099a000420c85f10bca03d40468036802b00041c28003002900ee001803b12a627c201dc001085e000c3b2803b00d200ec001895300e233cc7ef825d00b6151c3b280012972017c455857f00d607ec9f340718eca254c00184d10a8e160401d805f00d3038c17d93e680c324a45df405f8006000420c94b90536384c0208345190a30546488c9719122094123940c80b73f7c00180ad1abe0c143538f15120d012e616834518a100fe05081a1063e3f82019c6a70059005600a82e680630b9c5eb84ce803b4cb48b3401b8ed60c647c540118eca4f9a006c12b024600c2001c013001a006c00680030022000419c8765003a4e7c9bc83790235007619d8105002214bc04c4011a7f249ac12e805b01a21de44de8e348007004c008800d0006022c4fb8765003a0ce400dc01b01a10076008800d27ba000c898801d007d00460088013885e0002008c01107521d9400680d1067608e411793f90022000421683d5088e21fc1e08379119d004600080030026003434c80d10676030c082823904b2004401480991eca06e2014c0010052229442a803280230404935825700225052009c00d0036004a019c339067601c40254029987a0c9c084401b8656007c397822f066e0cec37d877507124a62009c0010006003400d849b01a20ce419d8281158601c421782a1154230f40198099264e0e141c883930996416c2168547005200041c29327154203ac009830b06120fb2019c001085a003400080d106760414001801b06722b0c04080e680530d2c1a6800880370404935825d043600464f980b70022080404e400d80060cac00f8019001a0014019869904b2034400d80a907be046c08c935920b6111c43f81c7065e059c96180cf029e0d4404f8045009201e200dc00d00661a64068801b0032000c002805f011602bc4fb8061008a0124014405f801a00cc34c80d10006000404f8069085a017a034d39f01e2108c09c833c80bf003401980a50d3203441fd80688067000c0068019000200cc05d80d10036022c1758001154202ac02280491a2e10b4000842f07aa017a01ac0b506960d345874033800210b401a401b803600ca01ac0010006003401a939f0092022c21186790155017e82d8739058e017a01ac019018a429a006c001001a00d408d837b036d00d600686990006034400080350722030c2119223067a0634150869d0d4e302407840358032429c00080c701163d940fd800d0d32034412c8003018a109410087910d4e1abc10187ef006a001c0e1816f02e5031604580ec81030144266400d8002003404080bb915206b41be814481030034070821b05d6000c0008aa1085e10b41ff872301020d2c1a68b0f0176088c9fa40bb81e6266449880bb28922d7a040c22300bd0036070821b0032000c00080c5001a27dc03493271fbe2b0c21186790e5e08bc0cc400d85d6000455089f70102) (ReplayFast.packedGroup 6 0x5e1c881bc802b1b446408c3d10b62154049401382260c640d3400b801634aa007c01b008e0684039400b87220026050803f063e42e2002cb43063e2e12001c0010012002c0078013008a000c0598ffb04b201da001c013001204a4986800f000600240098019002a005c094800502421a640688543001633cc000842314a6152486c4015801e000c0048013002e1a640058cf3025200140008385264e4d6c71c8c8306f2108c216887f274a00541a6834100ba0f2c6734017801e00240098127008a002c0008017037d0066004801302524c3400480130252003c00281210032000c34c80d10a8652840058efb1f1233cc636810f0045006600780091f12004c0058efb000652840908129024e043c0228005000250cc0df85e919e60ca4636805504024fb429f801901a2008e088834d068205d468340198012004c093872e802f4f8402a4013801e000c4f88013002e429a009c0090032025c00b800f000a002c0018001070a052499380f10d3e33cc34c84231c72416c21682fd00a2004c02c805d058e020200cc017001e002c0048003000250cc02580090016003ca198017000a000c000838500924c9c078869f05fe01446798e3920b610b42118059058e005200bc00f0016000c679800f00123e24002800b005d004e02c87f700c1003e0078699001e002c00480030002004c13988a90bfe0ea49a6839305c601b40c240138046003c00480030002023c00985ff07260b8c85380170032216c42f93b310261f941514023801e06ac019401387d6003e00480030082004c01880a3051a0fbca0f9431114a429c0018023004a000420c842d08460e4c0078d2b07fa0c7c3ab81b3068630cc683856b0c82161a018c031006e416a018c00300720a34035800900161fd40098041000200dc03282cf00b60f34018837902d9016e001805a804b002c0018b3d0049016e000842f085a108c17d88b500b50196000804b8132108c17d40398012004c0208003000200dc217842d0846416c85382cf07260de40b680390076017469583fd00960af201cd05b0002108c216842f04ba00245a78547024a00e4695405d9c1e31f46b88e1503963432025c7f7079a35046a48c3f0182346a01cc003000210641a2803900a20bac025805d079a2f145d08bd1027e2f3202ecce519d63384615875703e9012e6848c351a2227e4677403b975a2f845e78c0b0396304201cc003000210641a280390e161e0c6848c351a2207d46774039868a002c001807d029900de009804100710096005800328a9004e00480130146034a009c03300260092019c009008a002c0008ffb0fea2e544588054804b002401982d926b621f443f807100020e4c167826b024204a4093808f00820344005837904fa10b40b6803727de00943a78d690e060a3c3d18065033a03a201bc009011e00cc13582d90002416c9ad887f10fa10b40908129024e0344005803b004a00dc025806501d208cc0a0404b8bf208cc64e403b808a032410b82af00ca17e201bc0410012023c019826b05b200041c9905b26b621fc43e827d072210b42118083024204a409380d70016000c20c803700ca03a411985f10c3e059402e804b007500de2fa85e10c322f0401b404b8016000c034804b1b3e072c6a84083801204a45a7407d8016002403e800300d2338c1108cf480f70f346724071801200cc04780030002031c17d8071061d00ce02083e30006002462682e327ce0484093804500f63c54063803280e310a464c4041800210bc00180410ea200041f1905b085a108c02d406180c201c424f908906124682038d17f06124182030d0670612461a02cc0bf0162127c81c830922c900be7a2802e80830f8c9ad88a50ec900de07a80368017002c00189f100260102023c04722d60c14874404786324022020c3e3000210b4211800320b6002c02f401f808a3fec07b40198db2243a005c001085e097439780090032026c05280a70016007c2a3858100724d6c43f8003000210b421190a701e20de434e869f032e0bf40288041069a0d041588ce7179e3434a008d068083000c00a40398a62000200fc0090006029c00583d101fa001400c800108460bec04180988017002405380a50122006401c935b1126416c0008005025210b4211801f018e020c0018071001601041a08c3319da0164683403980120344002812910c600041c28003085a108c1ea80470536031c01c401f8012000c9ad887f20b604a4053801f0032001404d80910002108c17882fb05360184041d327098d00560208015068a1d5c64b4061800601c40838040808f00041c2800308460f5417d829b007301c486c803900c2042c18c830b008d01860308cdb19ba32ac6498ca3184a331c44a8435039220940c187db048603ea03ac08701dd007e00f834501050056000841900820d1400a40539e2a4f9a004c001085a0022007c00f16be0d0c676400f869e0d1459d40098012003c0018001085e108c1ea876520b6014c02fc02300b61d6c3ab845e80a70f54000842304ba2c749ad80b910fe4ed404c4031a30a017a011c1b5069e0d145a6400b997e0d0467d4009800600042178423001627c41f1895305ce416c5eb80090b1a059451c813d00b50026001800b13e20f8c1738bd70502416c4a98031099a151c02985db11920022005c001085e)))) (q (q (ReplayFast.packedGroup 5 0x467400e400b800600041c289d3001500761f1801d0042429a011c42501d900860008005290d007600080050032000c4e982d10036034419e822f088e229419c82eb072205bc9cc842d084600240028001083200741a78bad181630445f080d9032100765898b01161a2c2c5838b0f0aae27e200dc42d033d00668ce8011800210b40028001084610bc02f40098012036a003c0ed000b000c0008005000e003c82b88a91012006a007c25b10b60062003c0070006003c0114007801e086c00780110006000412e9057025a0e1440480fd01321d1c0034011801e001400182970422004412b80a5025a040401040118006003c011800f0436000c002800f042200041d8825d025a460404c838500220224001809913a600041c2801c8047274c853402184ae003c000812d230202641c2839102dd006600c825a801f022c007401b81ba311a00cc06f2689003e002800f00064b6400083e7084610bc529825b27cd003e045800320ae001471c825b04223c54006c00325b24f9a002c00d00420012006ce3904ba000c0d580d1001a003c0028019014e2c743b280010722108c05c80988033000c00081df002a00460008391005900360008005070e001402680010412022c1bd8003072209749ad8e3910fe0034053809d05c2018c00c83c10472019c008400d800606ac000801503be001404580010722014a002c00d000a0fbca144005801a06ac0018001000a416c16f81310b02077c00a8022800b0f8c00181ab01a20034007825d26b638e4449887f0eca00940538b1d214e000c16883c300060b443b28001084610b405c802f012a1d940448005007e2f2406f801a804b38e43b2800303560344006800f0002077c01289d3005b0eb404c402584ba2cda011c00303560344007825d05b60b7c99e8098803b00fc04a400f84360b5c29d400d801a028c03c400d87c6022c00181ab001a029c0ef8f1513a6000400a93e6801b416c71c825d00060004a6c800d05c21bdc00e80e304021094072876514a600b40078123020603e486c401d801a4d6c449905b1c72035c00087650026108c00dc03b00460d145e68bd1178a091c32087570389003600080030846294c168837902da10b4027839326b621f4449905b1c72035c0d58031257e1d94017809d001a52e464c80ef033a0324a0e86630bca006c012801c8037198c475801a805f008c017801d079a00f46208757187d00c6000842d009e097458c8074804b00c40128345168224d47024031800210642d58031174a0d145e5403191e60f3469b402f986a0d1402e402580f62f32011c03b068a2e8200dd19506164a1a00cc6f70109) (ReplayFast.packedGroup 3 0x6f2005c009000600041c28016801300340038009000a002c01a400da14e0026003800325b20074004800d27ce00040028003018e07ec021833106662952006c013000e031c0064013800e00140008003006a4b647b2801b00250076001800725b24f9c0018211000a00040118790803722c400f4009800e00144f84007800e429c00e800907ea000c00b8000801300741f580070012429a003c01d02aa001a004c00501aa0064001801d0e420b440d2822f067a0afc3ba888b27321c9482d858b1152006c000839113a61c740048815005601fc3ce8057163e2c8a00dc0190002000c16880050035005e4e98016803b)) (q (ReplayFast.packedGroup 2 0x1c940688009067608bc22388a50eca001a005c003000e00040048015034a08bc005833b085e0c9a005c003000e000400a826100210026003818f0005001e003800b214d001e00180070012001434c821101a227c40008f071eca096400683df002606e4022824b1f360ce2009c23925c20cf2006c0bd008a) (q (ReplayFast.packedGroup 1 0x140008003000e003c4f888a9088e08bc19d888b064e217c40a400b8006001c368800100161c940688019001a0b5419c81f7004d003600c80030016) (ReplayFast.packedGroup 0 0x40018005000e1b4400589f1001e002400683e1299600a2006c0090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35243 : (runProg 6 (evenMask 217) (s35243,get4 s35243 0) p35243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h96 h102 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3095 u44 44),Z6906,(R u1 Z3 1)⟩,⟨Z705,Z3980,Z7696,Z705⟩,⟨Z1468,(R Z5044 u120 120),Z1468,Z1468⟩,⟨Z2300,(R Z5860 u120 120),Z2300,Z2300⟩⟩,⟨⟨Z159,(R u127 Z3250 127),(R (R Z7030 u44 44) u108 108),Z159⟩,⟨Z917,(R Z4334 u102 102),(R (R Z7836 u44 44) u108 108),Z917⟩,⟨Z1789,Z5192,Z1789,Z1789⟩,⟨Z2478,Z6203,Z2478,Z2478⟩⟩,⟨⟨(R u79 Z334 79),Z3496,Z7255,(R u79 Z334 79)⟩,⟨(R Z1074 u86 86),Z4733,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1930,Z5495,Z1930,Z1930⟩,⟨(R u113 Z2636 113),Z6540,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3704,Z7454,(R u15 Z517 15)⟩,⟨(R u90 Z1323 90),Z4881,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2074,(R (R Z5758 u102 102) u120 120),Z2074,Z2074⟩,⟨Z2871,Z6738,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3126 63),Z6935,(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R Z4040 u120 120),Z7732,(R u15 Z731 15)⟩,⟨(R u22 Z1520 22),Z5068,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2347,Z5991,Z2347,Z2347⟩⟩,⟨⟨Z183,(R u127 Z3291 127),(R (R Z7113 u44 44) u108 108),Z183⟩,⟨Z967,(R Z4458 u120 120),Z967,Z967⟩,⟨Z1822,Z5243,Z1822,Z1822⟩,⟨(R u113 Z2527 113),Z6255,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z380,Z3561,Z7296,Z380⟩,⟨(R u22 Z1093 22),(R Z4765 u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1950,(R Z5608 u102 102),Z1950,Z1950⟩,⟨Z2688,Z6595,Z2688,Z2688⟩⟩,⟨⟨Z579,Z3762,Z7487,Z579⟩,⟨(R u90 Z1339 90),Z4906,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2116,(R Z5789 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2958 113),Z6777,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3177,Z6980,(R u1 Z44 1)⟩,⟨Z758,(R Z4112 u120 120),(R (R Z7762 u44 44) u108 108),Z758⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5126,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2364,Z6063,Z2364,Z2364⟩⟩,⟨⟨(R u1 Z213 1),Z3333,Z7172,(R u1 Z213 1)⟩,⟨Z985,(R (R Z4610 u102 102) u120 120),Z985,Z985⟩,⟨Z1857,(R Z5283 u102 102),Z1857,Z1857⟩,⟨(R u49 Z2543 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3633,(R (R Z7357 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4805,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2027,(R Z5647 u120 120),Z2027,Z2027⟩,⟨(R u113 Z2732 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z617 u108 108),Z3827,Z7630,(R Z617 u108 108)⟩,⟨(R Z1390 u95 95),Z4935,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2153,(R (R Z5808 u102 102) u120 120),Z2153,Z2153⟩,⟨(R u90 Z3001 90),Z6839,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3222,Z7000,(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4232,(R (R Z7790 u44 44) u108 108),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1734,(R Z5164 u102 102),Z1734,Z1734⟩,⟨Z2397,Z6131,Z2397,Z2397⟩⟩,⟨⟨Z269,Z3451,(R (R Z7222 u44 44) u108 108),Z269⟩,⟨(R Z1017 u88 88),Z4676,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1896,Z5431,Z1896,Z1896⟩,⟨(R u113 Z2576 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3668,Z7423,(R Z483 u26 26)⟩,⟨(R u90 Z1262 90),Z4847,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2043,Z5694,Z2043,Z2043⟩,⟨(R (R Z2801 u86 86) u120 120),Z6691,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z660 79),Z3868,Z7670,(R u79 Z660 79)⟩,⟨(R u96 Z1427 96),(R Z4999 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2185 u108 108),(R Z5836 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3106,Z6910,(R u1 Z7 1)⟩,⟨Z714,Z3992,Z7709,Z714⟩,⟨Z1481,Z5050,Z1481,Z1481⟩,⟨Z2319,Z5865,Z2319,Z2319⟩⟩,⟨⟨Z165,(R u127 Z3255 127),Z7035,Z165⟩,⟨Z939,Z4344,(R (R Z7845 u44 44) u108 108),Z939⟩,⟨Z1799,(R Z5213 u102 102),Z1799,Z1799⟩,⟨(R Z2503 u108 108),(R (R Z6213 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z3503,(R (R Z7267 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4741,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z1934,Z5504,Z1934,Z1934⟩,⟨Z2658,(R (R Z6551 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u15 Z531 15),Z3733,(R (R Z7463 u44 44) u108 108),(R u15 Z531 15)⟩,⟨(R u90 Z1327 90),Z4890,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5765 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2880,Z6748,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3138 63),Z6944,(R u65 Z31 65)⟩,⟨(R u15 Z741 15),Z4052,Z7741,(R u15 Z741 15)⟩,⟨(R u90 Z1532 90),Z5072,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2351,Z6019,Z2351,Z2351⟩⟩,⟨⟨Z187,(R u127 (R u96 Z3297 96) 127),Z7125,Z187⟩,⟨Z973,(R Z4556 u102 102),Z973,Z973⟩,⟨Z1830,Z5254,Z1830,Z1830⟩,⟨(R u113 Z2531 113),Z6272,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z392,Z3578,Z7332,Z392⟩,⟨(R u22 Z1101 22),Z4772,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2001,Z5616,Z2001,Z2001⟩,⟨(R Z2695 u120 120),Z6608,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z590 u44 44),Z3767,Z7575,(R Z590 u44 44)⟩,⟨Z1344,Z4916,Z1344,Z1344⟩,⟨Z2130,(R (R Z5793 u102 102) u120 120),Z2130,Z2130⟩,⟨Z2968,Z6790,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3195,Z6985,(R u65 Z64 65)⟩,⟨(R u15 Z763 15),Z4140,Z7767,(R u15 Z763 15)⟩,⟨Z1659,Z5137,Z1659,Z1659⟩,⟨Z2369,Z6079,Z2369,Z2369⟩⟩,⟨⟨(R u65 Z227 65),Z3357,Z7181,(R u65 Z227 65)⟩,⟨(R u24 Z989 24),(R Z4620 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1866 u108 108),Z5290,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3641,(R (R Z7378 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),(R Z4810 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2031,(R Z5651 u120 120),Z2031,Z2031⟩,⟨(R u113 Z2743 113),Z6667,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3831,Z7643,(R u15 Z621 15)⟩,⟨Z1402,(R Z4957 u102 102),Z1402,Z1402⟩,⟨Z2167,(R Z5812 u102 102),Z2167,Z2167⟩,⟨(R u90 Z3006 90),Z6845,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3226,Z7009,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4239,(R (R Z7803 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1753,(R Z5175 u120 120),Z1753,Z1753⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6147,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3456,Z7236,(R Z295 u102 102)⟩,⟨(R Z1022 u88 88),Z4692,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1913,Z5441,Z1913,Z1913⟩,⟨(R u49 Z2595 49),Z6496,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z489,Z3683,Z7431,Z489⟩,⟨(R u90 Z1268 90),Z4864,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2047,Z5700,Z2047,Z2047⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6703,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z684,Z3875,(R (R Z7679 u44 44) u108 108),Z684⟩,⟨(R u90 Z1434 90),(R Z5018 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2211 u44 44),(R Z5844 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3057 127),Z6883,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3118 u108 108),Z6916,(R u65 Z19 65)⟩,⟨Z718,(R Z4014 u102 102),(R (R Z7718 u44 44) u108 108),Z718⟩,⟨(R Z1495 u95 95),(R Z5055 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2329,(R Z5870 u120 120),Z2329,Z2329⟩⟩,⟨⟨Z174,(R u127 (R Z3263 u95 95) 127),Z7042,Z174⟩,⟨Z949,Z4356,Z7849,Z949⟩,⟨Z1812,Z5218,Z1812,Z1812⟩,⟨(R u49 Z2511 49),Z6220,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3545,Z7276,(R u24 Z356 24)⟩,⟨(R u22 Z1083 22),Z4749,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1938,Z5508,Z1938,Z1938⟩,⟨Z2668,Z6559,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z545 79),Z3743,Z7472,(R u79 Z545 79)⟩,⟨(R u90 Z1331 90),(R Z4895 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2104,Z5775,Z2104,Z2104⟩,⟨(R u49 Z2926 49),Z6754,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3152 127),Z6969,(R u1 Z36 1)⟩,⟨(R u79 Z746 79),Z4062,(R (R Z7749 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u96 Z1542 96),Z5098,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2355,Z6031,Z2355,Z2355⟩⟩,⟨⟨Z191,Z3320,(R (R Z7153 u44 44) u108 108),Z191⟩,⟨(R u24 Z977 24),(R Z4580 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1843 u44 44),(R Z5268 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3589,Z7340,(R Z402 u88 88)⟩,⟨Z1168,Z4780,Z1168,Z1168⟩,⟨Z2009,(R Z5624 u102 102),Z2009,Z2009⟩,⟨(R Z2699 u120 120),Z6616,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z602,Z3793,(R (R Z7592 u44 44) u108 108),Z602⟩,⟨Z1366,Z4920,Z1366,Z1366⟩,⟨Z2135,(R Z5797 u102 102),Z2135,Z2135⟩,⟨(R Z2989 u26 26),(R (R Z6824 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3201,Z6990,(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4196,Z7776,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5154 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2380,Z6087,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z238 65),Z3412,Z7190,(R u65 Z238 65)⟩,⟨Z1000,(R Z4640 u120 120),Z1000,Z1000⟩,⟨(R Z1870 u108 108),Z5303,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2568 113),Z6428,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3647,(R (R Z7390 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R u24 Z1201 24),Z4828,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2035,(R Z5669 u120 120),Z2035,Z2035⟩,⟨Z2753,(R (R Z6676 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z645 79),Z3848,Z7650,(R u79 Z645 79)⟩,⟨(R (R Z1415 u26 26) u32 32),Z4965,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2171,(R Z5816 u102 102),Z2171,Z2171⟩,⟨(R u90 Z3010 90),Z6853,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3237 63),Z7015,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4243 u120 120),Z7813,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1762,Z5182,Z1762,Z1762⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6159,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3463,Z7240,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1031 22),Z4704,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1920 u102 102),Z5469,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3691,(R (R Z7439 u44 44) u108 108),(R u90 Z499 90)⟩,⟨(R u90 Z1315 90),(R Z4869 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2051,(R Z5705 u120 120),Z2051,Z2051⟩,⟨(R u63 Z2826 63),Z6716,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z690,Z3880,Z7685,Z690⟩,⟨(R u96 Z1438 96),(R Z5024 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2230,Z5849,Z2230,Z2230⟩,⟨Z3071,(R (R Z6896 u44 44) u108 108),Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3122 u108 108),(R (R Z6927 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z722,Z4028,Z7727,Z722⟩,⟨Z1500,Z5061,Z1500,Z1500⟩,⟨Z2342,(R (R Z5934 u44 44) u108 108),Z2342,Z2342⟩⟩,⟨⟨Z179,(R u63 Z3267 63),(R (R Z7063 u44 44) u108 108),Z179⟩,⟨Z961,Z4364,Z961,Z961⟩,⟨Z1817,Z5235,Z1817,Z1817⟩,⟨(R u49 Z2522 49),Z6232,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z366,Z3553,(R (R Z7286 u44 44) u108 108),Z366⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4755,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z1942,Z5594,Z1942,Z1942⟩,⟨Z2673,Z6580,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z556 79),Z3758,(R (R Z7481 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1335 90),(R Z4901 u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2110,(R Z5783 u120 120),Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z6762,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3163 127),Z6973,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4100,(R (R Z7754 u44 44) u108 108),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5118 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2360,Z6044,Z2360,Z2360⟩⟩,⟨⟨(R u1 Z195 1),Z3326,(R (R Z7165 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u24 Z981 24),(R Z4602 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1850,(R Z5277 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2539 113),Z6312,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z406,Z3596,Z7346,Z406⟩,⟨(R (R Z1177 u88 88) u95 95),Z4800,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2019,(R Z5635 u120 120),Z2019,Z2019⟩,⟨(R u49 Z2717 49),Z6628,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z613 u108 108),Z3800,(R (R Z7624 u44 44) u108 108),(R Z613 u108 108)⟩,⟨Z1376,(R Z4928 u102 102),Z1376,Z1376⟩,⟨Z2143,(R Z5801 u102 102),Z2143,Z2143⟩,⟨Z2994,Z6832,Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z88,Z3215,(R (R Z6996 u44 44) u108 108),Z88⟩,⟨(R u96 (R u79 Z790 79) 96),Z4204,(R (R Z7782 u44 44) u108 108),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2390,Z6096,Z2390,Z2390⟩⟩,⟨⟨(R u22 Z261 22),Z3432,Z7195,(R u22 Z261 22)⟩,⟨Z1010,Z4658,Z1010,Z1010⟩,⟨Z1881,Z5309,Z1881,Z1881⟩,⟨(R u113 Z2572 113),Z6455,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z460,Z3661,Z7396,Z460⟩,⟨Z1248,Z4836,Z1248,Z1248⟩,⟨Z2039,(R Z5678 u102 102),Z2039,Z2039⟩,⟨(R u22 Z2769 22),(R (R Z6683 u44 44) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z656 79),Z3860,Z7658,(R u79 Z656 79)⟩,⟨(R u90 Z1423 90),Z4992,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2181,(R Z5832 u120 120),Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z3242 63),Z7026,(R u65 Z130 65)⟩,⟨(R Z888 u26 26),Z4318,(R (R Z7826 u44 44) u108 108),(R Z888 u26 26)⟩,⟨Z1784,(R Z5187 u120 120),Z1784,Z1784⟩,⟨Z2454,Z6192,Z2454,Z2454⟩⟩,⟨⟨(R u15 Z318 15),Z3489,Z7246,(R u15 Z318 15)⟩,⟨Z1069,Z4716,Z1069,Z1069⟩,⟨Z1926,(R Z5477 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2632 113),Z6527,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3697,(R (R Z7448 u44 44) u108 108),(R u90 Z504 90)⟩,⟨(R u90 Z1319 90),(R (R Z4873 u102 102) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2055,(R Z5754 u102 102),Z2055,Z2055⟩,⟨(R u127 Z2850 127),(R (R Z6726 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z694,Z3885,Z7690,Z694⟩,⟨Z1452,(R Z5028 u102 102),Z1452,Z1452⟩,⟨(R Z2238 u108 108),Z5853,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3089,Z6900,Z3089,Z3089⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3096 u44 44),Z6907,(R u1 Z4 1)⟩,⟨Z706,Z3982,(R (R Z7700 u44 44) u108 108),Z706⟩,⟨Z1470,Z5046,Z1470,Z1470⟩,⟨Z2313,(R Z5861 u120 120),Z2313,Z2313⟩⟩,⟨⟨Z161,(R u127 Z3251 127),Z7032,Z161⟩,⟨Z922,(R Z4336 u102 102),Z7837,Z922⟩,⟨Z1796,Z5209,Z1796,Z1796⟩,⟨(R Z2479 u44 44),Z6204,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z3498,Z7258,(R u79 Z335 79)⟩,⟨Z1075,Z4734,Z1075,Z1075⟩,⟨Z1931,Z5499,Z1931,Z1931⟩,⟨Z2645,Z6544,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z518 15),Z3706,(R (R Z7456 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1324 90),Z4882,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5759 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u24 Z2872 24),Z6742,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3127 63),Z6936,(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z4044,Z7734,(R u15 Z732 15)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5069,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩⟩,⟨⟨Z184,(R u127 Z3293 127),Z7116,Z184⟩,⟨Z969,(R Z4460 u120 120),Z969,Z969⟩,⟨Z1824,(R Z5244 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2528 113),Z6260,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z383,Z3572,(R (R Z7302 u44 44) u108 108),Z383⟩,⟨(R u22 Z1094 22),Z4766,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1977,Z5609,Z1977,Z1977⟩,⟨Z2689,Z6596,Z2689,Z2689⟩⟩,⟨⟨Z586,Z3763,Z7488,Z586⟩,⟨(R u90 Z1340 90),Z4909,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2121,(R Z5790 u102 102),Z2121,Z2121⟩,⟨Z2961,Z6782,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3183,Z6981,(R u1 Z45 1)⟩,⟨(R u15 Z759 15),Z4120,Z7763,(R u15 Z759 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5129 u102 102),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2366,Z6071,Z2366,Z2366⟩⟩,⟨⟨(R u65 Z221 65),Z3341,Z7173,(R u65 Z221 65)⟩,⟨Z986,(R (R Z4611 u102 102) u120 120),Z986,Z986⟩,⟨Z1860,(R Z5284 u102 102),Z1860,Z1860⟩,⟨(R u49 Z2544 49),Z6336,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3635,Z7359,(R u65 Z434 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4806,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2028,Z5648,Z2028,Z2028⟩,⟨(R u113 Z2733 113),Z6659,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z618,Z3828,(R (R Z7638 u44 44) u108 108),Z618⟩,⟨(R Z1392 u95 95),Z4936,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2154,(R Z5809 u102 102),Z2154,Z2154⟩,⟨Z3002,Z6841,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3223,(R (R Z7004 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4236,(R (R Z7798 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1735,Z5168,Z1735,Z1735⟩,⟨(R Z2398 u102 102),Z6135,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z275,Z3452,Z7227,Z275⟩,⟨(R Z1018 u88 88),Z4678,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1897,Z5433,Z1897,Z1897⟩,⟨(R u113 Z2577 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3672,Z7424,(R Z484 u26 26)⟩,⟨(R u90 Z1264 90),(R Z4859 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2044,Z5697,Z2044,Z2044⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6695,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z671,Z3869,Z7671,Z671⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5000,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2186 u108 108),Z5837,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3108,(R (R Z6912 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z715,Z4000,(R (R Z7713 u44 44) u108 108),Z715⟩,⟨Z1482,(R Z5051 u120 120),Z1482,Z1482⟩,⟨Z2326,(R Z5867 u120 120),Z2326,Z2326⟩⟩,⟨⟨Z167,(R u127 Z3257 127),Z7036,Z167⟩,⟨Z940,Z4346,(R (R Z7846 u44 44) u108 108),Z940⟩,⟨Z1800,Z5214,Z1800,Z1800⟩,⟨Z2504,(R (R Z6215 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u79 Z344 79),Z3505,Z7270,(R u79 Z344 79)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4743,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z1935,Z5505,Z1935,Z1935⟩,⟨Z2664,(R (R Z6552 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z539 79),Z3737,Z7466,(R u79 Z539 79)⟩,⟨(R u90 Z1328 90),(R Z4891 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2081 u120 120),Z5766,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2912,Z6749,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3140 63),Z6960,(R u65 Z32 65)⟩,⟨(R u79 Z742 79),Z4053,(R (R Z7743 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u90 Z1533 90),Z5089,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2352,Z6023,Z2352,Z2352⟩⟩,⟨⟨Z188,(R u127 (R u96 Z3300 96) 127),Z7126,Z188⟩,⟨Z974,Z4564,Z974,Z974⟩,⟨Z1831,(R Z5255 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2532 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z394,Z3579,Z7333,Z394⟩,⟨Z1129,Z4774,Z1129,Z1129⟩,⟨Z2002,(R Z5619 u102 102),Z2002,Z2002⟩,⟨(R Z2696 u120 120),(R (R Z6611 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z591 u44 44),Z3771,(R (R Z7583 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1355,Z4917,Z1355,Z1355⟩,⟨Z2131,(R Z5794 u102 102),Z2131,Z2131⟩,⟨Z2971,Z6791,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3198,(R (R Z6987 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u15 Z765 15),Z4168,Z7768,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5148 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2375,Z6080,Z2375,Z2375⟩⟩,⟨⟨(R u65 Z232 65),Z3359,(R (R Z7183 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z990,Z4634,Z990,Z990⟩,⟨Z1867,(R Z5295 u120 120),Z1867,Z1867⟩,⟨(R u49 Z2549 49),Z6416,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3642,Z7380,(R u65 Z446 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4811,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2032,Z5652,Z2032,Z2032⟩,⟨(R u113 Z2744 113),Z6668,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3842,Z7645,(R u15 Z622 15)⟩,⟨Z1403,Z4961,Z1403,Z1403⟩,⟨Z2168,(R Z5813 u102 102),Z2168,Z2168⟩,⟨(R u90 Z3007 90),Z6847,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3227,(R (R Z7011 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4240,(R (R Z7808 u44 44) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1759 u102 102),Z5177,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6151 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3458,Z7237,(R (R Z296 u86 86) u102 102)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨Z1917,Z5442,Z1917,Z1917⟩,⟨(R u49 Z2597 49),Z6500,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3684,Z7432,(R u90 Z495 90)⟩,⟨Z1273,(R Z4865 u120 120),Z1273,Z1273⟩,⟨Z2048,(R Z5702 u120 120),Z2048,Z2048⟩,⟨Z2806,Z6712,Z2806,Z2806⟩⟩,⟨⟨Z686,Z3876,(R (R Z7680 u44 44) u108 108),Z686⟩,⟨(R u90 Z1435 90),Z5020,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2212 u44 44),Z5845,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),Z6884,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3119,Z6917,(R u65 Z20 65)⟩,⟨Z719,(R Z4016 u102 102),(R (R Z7724 u44 44) u108 108),Z719⟩,⟨(R Z1496 u95 95),Z5056,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2330,Z5871,Z2330,Z2330⟩⟩,⟨⟨Z175,Z3264,(R (R Z7048 u44 44) u108 108),Z175⟩,⟨Z950,(R Z4358 u120 120),Z7850,Z950⟩,⟨Z1813,(R Z5219 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2514 49),Z6223,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3547,(R (R Z7278 u44 44) u108 108),(R u24 Z359 24)⟩,⟨(R u22 Z1086 22),Z4750,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1939,Z5588,Z1939,Z1939⟩,⟨Z2670,Z6563,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z550 79),Z3745,(R (R Z7474 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R u90 Z1332 90),(R Z4898 u120 120),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2107,Z5779,Z2107,Z2107⟩,⟨(R u49 Z2929 49),Z6757,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3153 127),Z6970,(R u1 Z37 1)⟩,⟨(R u79 Z747 79),Z4072,Z7750,(R u79 Z747 79)⟩,⟨(R u90 Z1545 90),(R Z5099 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2357,Z6035,Z2357,Z2357⟩⟩,⟨⟨Z192,Z3322,(R (R Z7158 u44 44) u108 108),Z192⟩,⟨Z978,(R Z4596 u102 102),Z978,Z978⟩,⟨Z1845,Z5269,Z1845,Z1845⟩,⟨(R u113 Z2536 113),Z6300,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3591,Z7341,(R Z403 u88 88)⟩,⟨Z1171,(R Z4781 u120 120),Z1171,Z1171⟩,⟨Z2013,Z5628,Z2013,Z2013⟩,⟨Z2700,Z6619,Z2700,Z2700⟩⟩,⟨⟨Z605,Z3794,(R (R Z7600 u44 44) u108 108),Z605⟩,⟨Z1367,Z4922,Z1367,Z1367⟩,⟨Z2136,(R Z5798 u102 102),Z2136,Z2136⟩,⟨(R Z2990 u26 26),Z6826,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3203,Z6991,(R u65 Z69 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4201,(R (R Z7777 u44 44) u108 108),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5157 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2381,Z6091,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z239 65),Z3417,Z7191,(R u65 Z239 65)⟩,⟨Z1004,Z4644,Z1004,Z1004⟩,⟨Z1871,(R Z5304 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2569 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3649,(R (R Z7391 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R (R u24 Z1207 24) u32 32),Z4830,(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2036,(R Z5675 u102 102),Z2036,Z2036⟩,⟨(R u22 Z2762 22),(R (R Z6677 u44 44) u108 108),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z646 79),Z3854,Z7653,(R u79 Z646 79)⟩,⟨(R (R Z1416 u26 26) u32 32),Z4987,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2172,Z5819,Z2172,Z2172⟩,⟨(R u90 Z3011 90),(R (R Z6858 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3238 63),(R (R Z7017 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z864,(R Z4244 u120 120),(R (R Z7823 u44 44) u108 108),Z864⟩,⟨(R Z1763 u102 102),Z5183,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6163,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z300,Z3465,Z7241,Z300⟩,⟨(R u22 Z1032 22),Z4708,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z1922 u102 102),(R Z5470 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z6516 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z500,Z3692,Z7441,Z500⟩,⟨(R u90 Z1316 90),(R Z4870 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2052,(R Z5706 u120 120),Z2052,Z2052⟩,⟨(R u127 Z2846 127),Z6719,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z691,Z3881,Z7686,Z691⟩,⟨(R u96 Z1439 96),(R Z5025 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2235,(R Z5850 u120 120),Z2235,Z2235⟩,⟨Z3080,Z6897,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3123 u108 108),Z6930,(R u65 Z24 65)⟩,⟨Z723,Z4032,Z7728,Z723⟩,⟨(R u22 Z1508 22),Z5063,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2343,Z5946,Z2343,Z2343⟩⟩,⟨⟨Z180,(R u63 Z3269 63),(R (R Z7077 u44 44) u108 108),Z180⟩,⟨Z964,Z4366,Z964,Z964⟩,⟨Z1818,(R Z5238 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6236,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3555,Z7288,(R u24 Z369 24)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z4759 u102 102),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z1943,(R Z5595 u120 120),Z1943,Z1943⟩,⟨Z2681,(R (R Z6583 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z557 79),Z3759,(R (R Z7482 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R u90 Z1336 90),(R Z4902 u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2112,Z5785,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6768,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3164 127),(R (R Z6977 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z753 79),Z4104,(R (R Z7759 u44 44) u108 108),(R u79 Z753 79)⟩,⟨(R u96 Z1644 96),Z5122,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2361,Z6052,Z2361,Z2361⟩⟩,⟨⟨(R u1 Z200 1),Z3327,(R (R Z7166 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z982 24),(R Z4604 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1851,(R Z5280 u102 102),Z1851,Z1851⟩,⟨(R u113 Z2540 113),Z6320,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3613,(R (R Z7348 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4801,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2022,Z5643,Z2022,Z2022⟩,⟨(R u49 Z2719 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z614 u108 108),Z3810,(R (R Z7625 u44 44) u108 108),(R Z614 u108 108)⟩,⟨Z1381,Z4929,Z1381,Z1381⟩,⟨Z2144,(R Z5802 u102 102),Z2144,Z2144⟩,⟨(R u90 Z2995 90),(R (R Z6834 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3218,Z6997,(R u1 Z89 1)⟩,⟨(R u79 Z791 79),Z4214,(R (R Z7787 u44 44) u108 108),(R u79 Z791 79)⟩,⟨Z1712,(R Z5161 u102 102),Z1712,Z1712⟩,⟨Z2393,Z6100,Z2393,Z2393⟩⟩,⟨⟨Z262,Z3433,(R (R Z7197 u44 44) u108 108),Z262⟩,⟨Z1011,(R Z4664 u120 120),Z1011,Z1011⟩,⟨Z1892,(R Z5310 u120 120),Z1892,Z1892⟩,⟨(R u113 Z2573 113),Z6463,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z463,Z3663,Z7397,Z463⟩,⟨(R Z1256 u26 26),Z4837,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2040,(R Z5679 u102 102),Z2040,Z2040⟩,⟨(R u22 Z2773 22),(R (R Z6684 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z657 79),Z3861,(R (R Z7662 u44 44) u108 108),(R u79 Z657 79)⟩,⟨(R u90 Z1424 90),(R Z4993 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2182,Z5833,Z2182,Z2182⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨Z139,(R u63 Z3247 63),(R (R Z7027 u44 44) u108 108),Z139⟩,⟨(R u90 Z904 90),Z4322,Z7830,(R u90 Z904 90)⟩,⟨Z1786,Z5188,Z1786,Z1786⟩,⟨(R Z2475 u44 44),Z6196,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z3491,Z7250,(R u15 Z320 15)⟩,⟨(R Z1070 u86 86),(R Z4724 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1927,(R (R Z5478 u102 102) u120 120),Z1927,Z1927⟩,⟨(R u113 Z2633 113),Z6532,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3699,Z7450,(R u90 Z505 90)⟩,⟨(R u90 Z1320 90),(R Z4874 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2061,(R Z5755 u102 102),Z2061,Z2061⟩,⟨(R u127 Z2852 127),Z6729,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z695,Z3886,(R (R Z7692 u44 44) u108 108),Z695⟩,⟨Z1453,Z5032,Z1453,Z1453⟩,⟨(R Z2240 u108 108),(R Z5857 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3092 u44 44),Z6901,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3097 u44 44),Z6908,(R u1 Z5 1)⟩,⟨Z710,Z3984,Z7703,Z710⟩,⟨Z1471,Z5047,Z1471,Z1471⟩,⟨Z2315,(R Z5863 u120 120),Z2315,Z2315⟩⟩,⟨⟨Z163,(R u127 Z3253 127),Z7033,Z163⟩,⟨Z925,Z4340,(R (R Z7843 u44 44) u108 108),Z925⟩,⟨Z1797,Z5210,Z1797,Z1797⟩,⟨(R Z2501 u108 108),Z6211,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z3500,(R (R Z7260 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4736,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z1932,(R Z5500 u120 120),Z1932,Z1932⟩,⟨Z2647,Z6547,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z519 15),Z3716,Z7459,(R u15 Z519 15)⟩,⟨(R u90 Z1325 90),Z4885,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2078 u102 102),(R Z5760 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u24 Z2875 24),(R (R Z6743 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3128 63),(R (R Z6941 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z734 15),Z4046,(R (R Z7736 u44 44) u108 108),(R u15 Z734 15)⟩,⟨(R u96 Z1529 96),(R Z5070 u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2349,(R (R Z6011 u44 44) u108 108),Z2349,Z2349⟩⟩,⟨⟨Z185,(R u127 (R u96 Z3294 96) 127),(R (R Z7123 u44 44) u108 108),Z185⟩,⟨Z970,(R Z4504 u120 120),Z970,Z970⟩,⟨Z1825,Z5246,Z1825,Z1825⟩,⟨(R u113 Z2529 113),Z6264,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z386,Z3574,Z7305,Z386⟩,⟨(R u22 Z1095 22),Z4769,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1978,Z5613,Z1978,Z1978⟩,⟨Z2693,Z6604,Z2693,Z2693⟩⟩,⟨⟨(R Z587 u44 44),Z3764,Z7567,(R Z587 u44 44)⟩,⟨Z1341,Z4911,Z1341,Z1341⟩,⟨Z2122,(R Z5791 u102 102),Z2122,Z2122⟩,⟨Z2965,Z6783,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3188,Z6982,(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4124,Z7764,(R u15 Z760 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5134,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2367,Z6072,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z225 65),Z3351,Z7176,(R u65 Z225 65)⟩,⟨(R u24 Z987 24),(R (R Z4612 u102 102) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1863,Z5288,Z1863,Z1863⟩,⟨(R u49 Z2545 49),Z6344,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3637,Z7361,(R u65 Z437 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4808,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2029,Z5649,Z2029,Z2029⟩,⟨(R u113 Z2738 113),Z6660,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3829,Z7640,(R u15 Z619 15)⟩,⟨(R Z1393 u95 95),Z4954,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2155,(R Z5810 u102 102),Z2155,Z2155⟩,⟨(R u90 Z3004 90),Z6842,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3224,Z7007,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4237,Z7800,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1736,(R Z5169 u120 120),Z1736,Z1736⟩,⟨(R Z2400 u102 102),Z6136,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z284,Z3454,(R (R Z7233 u44 44) u108 108),Z284⟩,⟨(R Z1019 u88 88),Z4680,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1911,Z5439,Z1911,Z1911⟩,⟨Z2593,Z6487,Z2593,Z2593⟩⟩,⟨⟨(R Z485 u26 26),Z3677,Z7425,(R Z485 u26 26)⟩,⟨(R u90 Z1265 90),Z4860,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2045,Z5698,Z2045,Z2045⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6696,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z676,Z3873,(R (R Z7673 u44 44) u108 108),Z676⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5001,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R Z2188 u108 108),Z5839,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3051 127),Z6879,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3112,Z6914,(R u1 Z9 1)⟩,⟨Z716,Z4004,Z7715,Z716⟩,⟨Z1490,Z5053,Z1490,Z1490⟩,⟨Z2327,Z5868,Z2327,Z2327⟩⟩,⟨⟨Z172,(R u127 Z3258 127),Z7038,Z172⟩,⟨Z941,Z4348,(R (R Z7847 u44 44) u108 108),Z941⟩,⟨Z1808,Z5215,Z1808,Z1808⟩,⟨(R Z2505 u108 108),(R (R Z6216 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),Z3506,(R (R Z7273 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R u22 Z1081 22),Z4747,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1936,(R Z5506 u120 120),Z1936,Z1936⟩,⟨Z2665,Z6555,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z543 79),Z3739,(R (R Z7469 u44 44) u108 108),(R u79 Z543 79)⟩,⟨(R u90 Z1329 90),Z4892,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5770,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u49 Z2920 49),Z6752,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3149,(R (R Z6966 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z743 79),Z4055,Z7745,(R u79 Z743 79)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z5092,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨Z2353,Z6024,Z2353,Z2353⟩⟩,⟨⟨Z189,Z3317,(R (R Z7132 u44 44) u108 108),Z189⟩,⟨(R u24 Z975 24),Z4570,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1834,Z5256,Z1834,Z1834⟩,⟨(R u113 Z2533 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3585,Z7336,(R Z400 u88 88)⟩,⟨(R u24 Z1130 24),Z4776,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2004,(R Z5621 u102 102),Z2004,Z2004⟩,⟨Z2697,(R (R Z6612 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z593,Z3773,Z7585,Z593⟩,⟨Z1356,(R Z4918 u120 120),Z1356,Z1356⟩,⟨Z2133,(R Z5795 u102 102),Z2133,Z2133⟩,⟨Z2977,(R (R Z6813 u44 44) u108 108),Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3199,Z6988,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R Z4180 u120 120),Z7769,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5149,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2377,(R (R Z6083 u44 44) u108 108),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z233 65),Z3380,Z7185,(R u65 Z233 65)⟩,⟨Z998,Z4636,Z998,Z998⟩,⟨(R Z1868 u108 108),Z5299,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2550 49),Z6420,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3644,(R (R Z7388 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4812,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2033,Z5667,Z2033,Z2033⟩,⟨(R u113 Z2745 113),Z6672,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z632 15),Z3843,(R (R Z7647 u44 44) u108 108),(R u15 Z632 15)⟩,⟨Z1404,Z4962,Z1404,Z1404⟩,⟨Z2169,(R (R Z5814 u102 102) u120 120),Z2169,Z2169⟩,⟨Z3008,Z6849,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3233 63),Z7012,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4241 u120 120),(R (R Z7809 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1760 u102 102),Z5178,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6152 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3460,Z7238,(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1025 22),Z4696,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1918 u102 102),(R Z5451 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),Z6504,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3689,Z7434,(R u90 Z497 90)⟩,⟨Z1274,Z4866,Z1274,Z1274⟩,⟨Z2049,Z5703,Z2049,Z2049⟩,⟨(R u63 Z2814 63),Z6713,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z688,Z3878,(R (R Z7681 u44 44) u108 108),Z688⟩,⟨(R u90 Z1436 90),(R Z5021 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2214 u44 44),(R Z5847 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z6889,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3120 u108 108),Z6920,(R u65 Z21 65)⟩,⟨Z720,Z4020,(R (R Z7725 u44 44) u108 108),Z720⟩,⟨(R Z1497 u95 95),Z5058,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2338,(R Z5872 u120 120),Z2338,Z2338⟩⟩,⟨⟨Z177,(R u63 Z3265 63),Z7051,Z177⟩,⟨Z952,(R Z4360 u120 120),Z7851,Z952⟩,⟨Z1814,Z5220,Z1814,Z1814⟩,⟨(R u49 Z2515 49),Z6227,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z360,Z3550,(R (R Z7284 u44 44) u108 108),Z360⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4751,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z1940,(R Z5589 u102 102),Z1940,Z1940⟩,⟨Z2671,Z6564,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z551 79),Z3746,(R (R Z7479 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R u90 Z1333 90),Z4899,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2108,(R Z5780 u120 120),Z2108,Z2108⟩,⟨(R u49 Z2930 49),(R (R Z6759 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3154 127),Z6971,(R u1 Z38 1)⟩,⟨(R u79 Z748 79),Z4096,Z7751,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,Z6036,Z2358,Z2358⟩⟩,⟨⟨Z193,Z3324,(R (R Z7163 u44 44) u108 108),Z193⟩,⟨Z979,(R Z4598 u102 102),Z979,Z979⟩,⟨Z1847,Z5273,Z1847,Z1847⟩,⟨(R u113 Z2537 113),Z6308,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3593,Z7342,(R Z404 u88 88)⟩,⟨Z1174,Z4782,Z1174,Z1174⟩,⟨Z2015,(R Z5629 u120 120),Z2015,Z2015⟩,⟨(R u49 Z2706 49),Z6623,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z608,Z3795,(R (R Z7613 u44 44) u108 108),Z608⟩,⟨Z1369,Z4924,Z1369,Z1369⟩,⟨Z2141,(R (R Z5799 u102 102) u120 120),Z2141,Z2141⟩,⟨(R Z2991 u26 26),Z6827,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3212,Z6993,(R u65 Z70 65)⟩,⟨(R u79 Z788 79),Z4202,Z7778,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2384,Z6093,Z2384,Z2384⟩⟩,⟨⟨Z244,Z3418,Z7192,Z244⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨Z1873,(R Z5307 u120 120),Z1873,Z1873⟩,⟨(R u113 Z2570 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z455,Z3651,Z7393,Z455⟩,⟨Z1235,Z4834,Z1235,Z1235⟩,⟨Z2037,(R Z5676 u102 102),Z2037,Z2037⟩,⟨Z2767,(R (R Z6679 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z647 79),Z3858,(R (R Z7655 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z4988 u120 120),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2179,Z5824,Z2179,Z2179⟩,⟨Z3012,(R (R Z6864 u44 44) u108 108),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3239 63),Z7019,(R u65 Z128 65)⟩,⟨(R u22 Z876 22),Z4246,(R (R Z7824 u44 44) u108 108),(R u22 Z876 22)⟩,⟨Z1765,Z5185,Z1765,Z1765⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6176,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3467,(R (R Z7243 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1063,(R Z4710 u120 120),Z1063,Z1063⟩,⟨Z1923,Z5471,Z1923,Z1923⟩,⟨(R u113 Z2623 113),Z6520,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3694,Z7442,(R u90 Z501 90)⟩,⟨(R u90 Z1317 90),(R Z4871 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2053,Z5707,Z2053,Z2053⟩,⟨(R u127 Z2847 127),Z6720,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z692,Z3882,Z7687,Z692⟩,⟨Z1440,(R (R Z5026 u102 102) u120 120),Z1440,Z1440⟩,⟨(R Z2236 u108 108),(R Z5851 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3082,Z6898,Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3124,Z6931,(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z4034,Z7730,(R u15 Z726 15)⟩,⟨(R u22 Z1509 22),(R Z5064 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2344,Z5963,Z2344,Z2344⟩⟩,⟨⟨Z181,(R u63 Z3270 63),Z7080,Z181⟩,⟨Z965,Z4448,Z965,Z965⟩,⟨Z1819,Z5239,Z1819,Z1819⟩,⟨(R u113 Z2525 113),Z6244,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3559,Z7290,(R u24 Z372 24)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4760,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z1944,Z5596,Z1944,Z1944⟩,⟨Z2682,(R (R Z6584 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z562,Z3760,Z7484,Z562⟩,⟨(R u90 Z1337 90),Z4903,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2113,(R Z5786 u120 120),Z2113,Z2113⟩,⟨(R u113 Z2946 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3166 127),Z6978,(R u1 Z42 1)⟩,⟨(R u79 Z755 79),Z4106,(R (R Z7760 u44 44) u108 108),(R u79 Z755 79)⟩,⟨(R u96 Z1645 96),Z5123,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2362,Z6055,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z201 1),Z3328,Z7168,(R u1 Z201 1)⟩,⟨(R u24 Z983 24),(R Z4606 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1854,(R Z5281 u102 102),Z1854,Z1854⟩,⟨Z2541,Z6328,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z415 1),Z3620,Z7350,(R u1 Z415 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4803,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2024,(R Z5644 u120 120),Z2024,Z2024⟩,⟨(R u113 Z2727 113),Z6648,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z615 u108 108),Z3813,(R (R Z7626 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R Z1388 u95 95),Z4933,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2145,(R Z5803 u102 102),Z2145,Z2145⟩,⟨Z2997,Z6836,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3220,Z6998,(R u1 Z91 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4220 u102 102),(R (R Z7788 u44 44) u108 108),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1723,(R (R Z5162 u102 102) u120 120),Z1723,Z1723⟩,⟨(R Z2395 u102 102),Z6103,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u22 Z263 22),Z3434,Z7199,(R u22 Z263 22)⟩,⟨Z1012,Z4668,Z1012,Z1012⟩,⟨Z1893,(R Z5311 u120 120),Z1893,Z1893⟩,⟨(R u113 Z2574 113),Z6472,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z472,Z3665,(R (R Z7418 u44 44) u108 108),Z472⟩,⟨(R Z1259 u26 26),Z4845,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2041,Z5683,Z2041,Z2041⟩,⟨Z2774,(R (R Z6687 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z658 79),Z3863,Z7665,(R u79 Z658 79)⟩,⟨(R u96 Z1425 96),Z4997,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2183 u108 108),Z5834,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3248 127),(R (R Z7028 u44 44) u108 108),Z141⟩,⟨(R u90 Z905 90),Z4330,(R (R Z7834 u44 44) u108 108),(R u90 Z905 90)⟩,⟨Z1787,(R Z5190 u120 120),Z1787,Z1787⟩,⟨(R Z2476 u44 44),Z6199,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),Z3493,(R (R Z7252 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R Z1071 u86 86),(R Z4728 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1928,Z5484,Z1928,Z1928⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z507,Z3701,Z7451,Z507⟩,⟨(R u90 Z1321 90),Z4879,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2063,(R Z5756 u102 102),Z2063,Z2063⟩,⟨(R Z2855 u120 120),Z6730,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z697,Z3915,Z7694,Z697⟩,⟨Z1454,(R Z5033 u120 120),Z1454,Z1454⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨Z3093,Z6902,Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3099,Z6909,(R u1 Z6 1)⟩,⟨Z711,Z3990,(R (R Z7707 u44 44) u108 108),Z711⟩,⟨Z1478,(R Z5048 u120 120),Z1478,Z1478⟩,⟨Z2318,Z5864,Z2318,Z2318⟩⟩,⟨⟨Z164,(R u127 Z3254 127),Z7034,Z164⟩,⟨Z926,Z4342,(R (R Z7844 u44 44) u108 108),Z926⟩,⟨Z1798,Z5212,Z1798,Z1798⟩,⟨(R Z2502 u108 108),Z6212,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z3501,Z7263,(R u79 Z341 79)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4739,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z1933,(R Z5503 u120 120),Z1933,Z1933⟩,⟨Z2652,Z6548,Z2652,Z2652⟩⟩,⟨⟨(R u15 Z525 15),Z3719,Z7460,(R u15 Z525 15)⟩,⟨(R u90 Z1326 90),(R Z4886 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5764,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u24 Z2878 24),Z6747,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3136 63),Z6943,(R u65 Z30 65)⟩,⟨(R u15 Z737 15),Z4048,Z7738,(R u15 Z737 15)⟩,⟨(R u96 Z1530 96),Z5071,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2350,(R (R Z6012 u44 44) u108 108),Z2350,Z2350⟩⟩,⟨⟨Z186,(R u127 Z3296 127),Z7124,Z186⟩,⟨(R u24 Z971 24),(R Z4554 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1828,(R Z5249 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2530 113),Z6268,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z390,Z3575,Z7329,Z390⟩,⟨(R u22 Z1096 22),Z4771,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1981,Z5615,Z1981,Z1981⟩,⟨(R Z2694 u120 120),Z6607,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3765,(R (R Z7573 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1343,(R Z4912 u102 102),Z1343,Z1343⟩,⟨Z2125,(R Z5792 u102 102),Z2125,Z2125⟩,⟨Z2966,Z6786,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3194,Z6983,(R u65 Z63 65)⟩,⟨(R u15 Z762 15),Z4130,Z7766,(R u15 Z762 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5136,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2368,Z6076,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z226 65),Z3352,Z7177,(R u65 Z226 65)⟩,⟨(R u24 Z988 24),(R Z4616 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1865 u108 108),(R Z5289 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2546 49),Z6408,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3639,(R (R Z7365 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u24 Z1189 24),Z4809,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2030,(R Z5650 u120 120),Z2030,Z2030⟩,⟨(R u113 Z2739 113),Z6663,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3830,Z7641,(R u15 Z620 15)⟩,⟨Z1394,Z4956,Z1394,Z1394⟩,⟨Z2156,(R (R Z5811 u102 102) u120 120),Z2156,Z2156⟩,⟨Z3005,(R (R Z6843 u44 44) u108 108),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3225,Z7008,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4238,Z7801,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1737,Z5174,Z1737,Z1737⟩,⟨Z2401,Z6139,Z2401,Z2401⟩⟩,⟨⟨(R Z294 u86 86),Z3455,Z7235,(R Z294 u86 86)⟩,⟨(R Z1021 u88 88),(R Z4684 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1912,(R Z5440 u120 120),Z1912,Z1912⟩,⟨Z2594,Z6492,Z2594,Z2594⟩⟩,⟨⟨(R u90 Z488 90),Z3680,(R (R Z7429 u44 44) u108 108),(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),Z4863,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2046,(R Z5699 u120 120),Z2046,Z2046⟩,⟨(R (R Z2804 u86 86) u102 102),Z6700,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z682,Z3874,(R (R Z7678 u44 44) u108 108),Z682⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5012 u102 102),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2189,Z5843,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6881,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3115,Z6915,(R u1 Z18 1)⟩,⟨Z717,Z4012,Z7716,Z717⟩,⟨(R Z1494 u95 95),(R Z5054 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2328,(R Z5869 u120 120),Z2328,Z2328⟩⟩,⟨⟨Z173,(R u127 Z3260 127),Z7041,Z173⟩,⟨Z948,Z4354,(R (R Z7848 u44 44) u108 108),Z948⟩,⟨Z1809,Z5217,Z1809,Z1809⟩,⟨(R u49 Z2509 49),Z6219,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z353,Z3528,Z7275,Z353⟩,⟨(R u22 Z1082 22),(R Z4748 u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1937,(R Z5507 u120 120),Z1937,Z1937⟩,⟨Z2667,Z6556,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z544 79),Z3741,Z7471,(R u79 Z544 79)⟩,⟨(R u90 Z1330 90),Z4894,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2083,(R Z5771 u120 120),Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6753,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3151 127),Z6968,Z35⟩,⟨(R u79 Z744 79),Z4056,Z7746,(R u79 Z744 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5093 u102 102),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2354,Z6028,Z2354,Z2354⟩⟩,⟨⟨Z190,Z3318,(R (R Z7140 u44 44) u108 108),Z190⟩,⟨(R u24 Z976 24),Z4574,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1837,Z5257,Z1837,Z1837⟩,⟨(R u113 Z2534 113),Z6288,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z401,Z3587,(R (R Z7338 u44 44) u108 108),Z401⟩,⟨Z1167,Z4777,Z1167,Z1167⟩,⟨Z2006,(R (R Z5622 u102 102) u120 120),Z2006,Z2006⟩,⟨(R Z2698 u120 120),Z6615,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z599,Z3774,Z7586,Z599⟩,⟨Z1364,Z4919,Z1364,Z1364⟩,⟨Z2134,(R Z5796 u102 102),Z2134,Z2134⟩,⟨Z2982,Z6819,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3200,Z6989,(R u65 Z67 65)⟩,⟨(R u79 Z785 79),Z4194,(R (R Z7771 u44 44) u108 108),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5153,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2378,(R (R Z6084 u44 44) u108 108),Z2378,Z2378⟩⟩,⟨⟨(R u65 Z237 65),Z3395,Z7186,(R u65 Z237 65)⟩,⟨Z999,(R Z4637 u120 120),Z999,Z999⟩,⟨(R Z1869 u108 108),(R Z5300 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2551 49),Z6424,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3645,(R (R Z7389 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4826,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2034,Z5668,Z2034,Z2034⟩,⟨Z2750,(R (R Z6675 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z634 15),Z3847,Z7649,(R u15 Z634 15)⟩,⟨Z1414,(R Z4963 u120 120),Z1414,Z1414⟩,⟨Z2170,(R (R Z5815 u102 102) u120 120),Z2170,Z2170⟩,⟨(R u90 Z3009 90),(R (R Z6851 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3235 63),Z7014,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4242 u120 120),(R (R Z7810 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1761 u102 102),Z5179,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6155,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3462,Z7239,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1027 22),(R Z4700 u120 120),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1919 u102 102),Z5452,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),Z6512,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z498,Z3690,Z7437,Z498⟩,⟨Z1287,(R Z4868 u102 102),Z1287,Z1287⟩,⟨Z2050,Z5704,Z2050,Z2050⟩,⟨(R u63 Z2815 63),Z6714,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z689,Z3879,Z7683,Z689⟩,⟨(R u96 Z1437 96),(R Z5022 u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2229,Z5848,Z2229,Z2229⟩,⟨Z3068,Z6890,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3121 u108 108),Z6921,(R u65 Z22 65)⟩,⟨Z721,Z4024,(R (R Z7726 u44 44) u108 108),Z721⟩,⟨(R Z1499 u95 95),Z5060,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2339,Z5886,Z2339,Z2339⟩⟩,⟨⟨Z178,(R u63 Z3266 63),Z7056,Z178⟩,⟨Z960,Z4362,Z7852,Z960⟩,⟨Z1815,Z5221,Z1815,Z1815⟩,⟨(R u49 Z2518 49),Z6228,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3551,(R (R Z7285 u44 44) u108 108),(R u24 Z365 24)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4753,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z1941,Z5593,Z1941,Z1941⟩,⟨Z2672,Z6571,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z555 79),Z3756,(R (R Z7480 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R u90 Z1334 90),Z4900,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2109,Z5782,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6761,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3162 127),Z6972,(R u1 Z39 1)⟩,⟨(R u79 Z750 79),Z4098,Z7752,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5115,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2359,Z6043,Z2359,Z2359⟩⟩,⟨⟨Z194,Z3325,(R (R Z7164 u44 44) u108 108),Z194⟩,⟨Z980,(R Z4601 u102 102),Z980,Z980⟩,⟨Z1848,(R Z5274 u120 120),Z1848,Z1848⟩,⟨(R u113 Z2538 113),Z6311,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3595,Z7343,(R Z405 u88 88)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4783,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2016,Z5633,Z2016,Z2016⟩,⟨(R u49 Z2707 49),Z6624,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z612,Z3799,(R (R Z7623 u44 44) u108 108),Z612⟩,⟨Z1375,Z4925,Z1375,Z1375⟩,⟨Z2142,(R Z5800 u102 102),Z2142,Z2142⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3213,Z6994,(R u65 Z71 65)⟩,⟨(R u79 Z789 79),Z4203,Z7779,(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2387,Z6095,Z2387,Z2387⟩⟩,⟨⟨Z247,Z3420,Z7193,Z247⟩,⟨Z1006,Z4656,Z1006,Z1006⟩,⟨Z1875,Z5308,Z1875,Z1875⟩,⟨(R u113 Z2571 113),Z6444,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z459,Z3656,Z7395,Z459⟩,⟨Z1247,(R Z4835 u120 120),Z1247,Z1247⟩,⟨Z2038,(R (R Z5677 u102 102) u120 120),Z2038,Z2038⟩,⟨(R u22 Z2768 22),(R (R Z6680 u44 44) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z648 79),Z3859,Z7657,(R u79 Z648 79)⟩,⟨(R u90 Z1422 90),Z4990,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2180,Z5828,Z2180,Z2180⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z3241 63),Z7020,(R u65 Z129 65)⟩,⟨(R u22 Z877 22),Z4248,(R (R Z7825 u44 44) u108 108),(R u22 Z877 22)⟩,⟨Z1770,Z5186,Z1770,Z1770⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3488,Z7245,(R u15 Z315 15)⟩,⟨Z1065,(R Z4712 u120 120),Z1065,Z1065⟩,⟨Z1925,(R Z5476 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2624 113),Z6525,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3696,Z7446,(R u90 Z502 90)⟩,⟨(R u90 Z1318 90),(R Z4872 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2054,(R Z5753 u102 102),Z2054,Z2054⟩,⟨(R u127 Z2849 127),Z6724,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z693,Z3883,Z7689,Z693⟩,⟨Z1447,(R Z5027 u102 102),Z1447,Z1447⟩,⟨(R Z2237 u108 108),Z5852,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z6899,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3125 63),Z6934,(R u65 Z26 65)⟩,⟨(R u15 Z730 15),Z4036,Z7731,(R u15 Z730 15)⟩,⟨Z1510,Z5065,Z1510,Z1510⟩,⟨Z2345,Z5987,Z2345,Z2345⟩⟩,⟨⟨Z182,(R u63 Z3272 63),(R (R Z7102 u44 44) u108 108),Z182⟩,⟨Z966,Z4454,Z966,Z966⟩,⟨Z1821,Z5242,Z1821,Z1821⟩,⟨(R u113 Z2526 113),Z6247,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z375,Z3560,Z7292,Z375⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4764,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z1948,Z5597,Z1948,Z1948⟩,⟨Z2683,Z6591,Z2683,Z2683⟩⟩,⟨⟨Z565,Z3761,Z7486,Z565⟩,⟨(R u90 Z1338 90),Z4904,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2115,(R Z5787 u120 120),Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z6776,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3175,Z6979,(R u1 Z43 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4108,(R (R Z7761 u44 44) u108 108),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5124 u120 120),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2363,Z6059,Z2363,Z2363⟩⟩,⟨⟨(R u1 Z206 1),Z3331,Z7170,(R u1 Z206 1)⟩,⟨Z984,(R Z4608 u102 102),Z984,Z984⟩,⟨Z1856,(R (R Z5282 u102 102) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2542 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3632,Z7351,(R u1 Z424 1)⟩,⟨(R Z1181 u95 95),(R Z4804 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2025,Z5646,Z2025,Z2025⟩,⟨(R u113 Z2731 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z616 u108 108),Z3823,Z7628,(R Z616 u108 108)⟩,⟨(R Z1389 u95 95),(R Z4934 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2146,(R Z5807 u102 102),Z2146,Z2146⟩,⟨(R u90 Z2998 90),Z6837,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3221,Z6999,(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4224,(R (R Z7789 u44 44) u108 108),(R u79 Z793 79)⟩,⟨Z1733,(R Z5163 u102 102),Z1733,Z1733⟩,⟨(R Z2396 u102 102),Z6123,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u22 Z267 22),Z3437,Z7200,(R u22 Z267 22)⟩,⟨Z1016,Z4672,Z1016,Z1016⟩,⟨Z1894,Z5312,Z1894,Z1894⟩,⟨(R u113 Z2575 113),(R (R Z6473 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3666,Z7421,(R Z482 u26 26)⟩,⟨(R Z1260 u26 26),(R Z4846 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2042,(R Z5684 u120 120),Z2042,Z2042⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6688 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z659 79),Z3866,(R (R Z7668 u44 44) u108 108),(R u79 Z659 79)⟩,⟨(R u96 Z1426 96),Z4998,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2184 u108 108),(R Z5835 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z6875 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨Z158,(R u127 Z3249 127),(R (R Z7029 u44 44) u108 108),Z158⟩,⟨(R Z913 u86 86),Z4332,(R (R Z7835 u44 44) u108 108),(R Z913 u86 86)⟩,⟨Z1788,(R Z5191 u120 120),Z1788,Z1788⟩,⟨(R Z2477 u44 44),Z6200,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z3495,Z7254,(R u79 Z331 79)⟩,⟨(R Z1072 u86 86),Z4732,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,(R Z5485 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z512,Z3703,Z7452,Z512⟩,⟨(R u90 Z1322 90),(R Z4880 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2065,(R Z5757 u102 102),Z2065,Z2065⟩,⟨(R u24 Z2866 24),Z6731,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z702,Z3976,Z7695,Z702⟩,⟨Z1466,Z5043,Z1466,Z1466⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R Z3094 u44 44),Z6905,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35243 ok35243)
