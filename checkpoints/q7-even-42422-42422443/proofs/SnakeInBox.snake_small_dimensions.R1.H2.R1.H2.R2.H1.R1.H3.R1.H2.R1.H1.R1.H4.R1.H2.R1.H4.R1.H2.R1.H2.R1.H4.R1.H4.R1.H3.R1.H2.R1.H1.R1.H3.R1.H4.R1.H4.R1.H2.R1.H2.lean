import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s21648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740897712603164) (lf 57349) (lf 57349)) (node (lf 62126769446953) (lf 909808494965243924) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956933029675162) (lf 8117513229723985657876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 13892706443) (lf 116553870278696) (lf 13892706443) (lf 13892706443)) (node (lf 104466155454618) (lf 909832140437930040) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500509225) (lf 1044956066809086000) (lf 66527500509225) (lf 66527500509225)) (lf 3424599)) (node (node (lf 14429905047) (lf 116561118134336) (lf 14429905047) (lf 14429905047)) (node (lf 5302214667) (lf 1044956066809110620) (lf 5302214667) (lf 5302214667)) (lf 9224480056519836713138) (lf 1080971123422527516)) (node (node (lf 1269903) (lf 860285394489851912) (lf 1269903) (lf 1269903)) (node (lf 118211795902611) (lf 936830091722391564) (lf 118211795902611) (lf 118211795902611)) (lf 14020102025498824769596) (lf 102264245534736))) (node (node (node (lf 1006706695) (lf 7084387479601361141788) (lf 1006706695) (lf 1006706695)) (node (lf 16443187379) (lf 1004400584578973734) (lf 16443187379) (lf 16443187379)) (node (lf 138553297944788) (lf 7674674288259443916838) (lf 138553297944788) (lf 138553297944788)) (lf 3309863)) (node (node (lf 87970662170760) (lf 102266258800686) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581121) (lf 108858027065404) (lf 1581121) (lf 1581121)) (node (lf 16980517099) (lf 8560226100085774745656) (lf 16980517099) (lf 16980517099)) (lf 3375473)) (node (node (lf 12416458905) (lf 14630469704) (lf 12416458905) (lf 12416458905)) (node (lf 761869) (lf 6789068426640514777096) (lf 761869) (lf 761869)) (lf 8121147479) (lf 107214598111286)) (node (node (lf 10805813393) (lf 1098953083654496264) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158293) (lf 909828284765110284) (lf 64327135158293) (lf 64327135158293)) (lf 115457138689183988937637950) (lf 131951059927056))) (node (node (node (lf 22541666164743) (lf 117658213859356) (lf 22541666164743) (lf 22541666164743)) (node (lf 135802102669479) (lf 105015708942384) (lf 135802102669479) (lf 135802102669479)) (node (lf 13060808272824844976162) (lf 127550328537130) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3350935)) (node (node (lf 12013756563) (lf 864791188845625398) (lf 12013756563) (lf 12013756563)) (node (lf 827465) (lf 1004417079401119814) (lf 827465) (lf 827465)) (node (lf 16040911055) (lf 9003056051943247773766) (lf 16040911055) (lf 16040911055)) (lf 3539321)) (node (node (lf 8043618171440365453450) (lf 131955757547606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8781650092566125265038) (lf 801715503818473480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872528070710259417144) (lf 14228676692)) (node (node (lf 100067236438150) (lf 122607894986764) (lf 100067236438150) (lf 100067236438150)) (node (lf 12618104422856248573974) (lf 1044956066809085964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658067577) (lf 10200875032))) (node (node (node (lf 2885787659) (lf 981884780365135912) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023577) (lf 134153237332016) (lf 66524816023577) (lf 66524816023577)) (node (lf 6912794663) (lf 120952453562416) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (node (lf 1035941177349128326) (lf 1044946171204460618) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17248952529) (lf 107212047974416)) (node (node (lf 120956816408724) (lf 12818571324) (lf 120956816408724) (lf 120956816408724)) (node (lf 131955422773392) (lf 8117396129536604045320) (lf 131955422773392) (lf 131955422773392)) (lf 16980599019) (lf 79169669365776)) (node (node (lf 10994520702000933650442) (lf 134153237331980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16644751512) (lf 7453313349478921994260) (lf 16644751512) (lf 16644751512)) (lf 3219847) (lf 105563317338136)))) (node (node (node (node (lf 1138823) (lf 10469310492) (lf 1138823) (lf 1138823)) (node (lf 32439284424723) (lf 945860935041040404) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241869909) (lf 9003001981259928535060) (lf 6241869909) (lf 6241869909)) (lf 3326229)) (node (node (lf 1187857) (lf 138546787188776) (lf 1187857) (lf 1187857)) (node (lf 35738222026781) (lf 1004417078461595704) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803303) (lf 1098976173398392882) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)) (node (node (lf 31337759301641) (lf 119859653066816) (lf 31337759301641) (lf 31337759301641)) (node (lf 120410416439435) (lf 666607512983797768) (lf 120410416439435) (lf 120410416439435)) (lf 13724918087124272316500) (lf 107215269134376)) (node (node (lf 1564823) (lf 891817738707189768) (lf 1564823) (lf 1564823)) (node (lf 133605361377491) (lf 91263491948556) (lf 133605361377491) (lf 133605361377491)) (lf 17249050869) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 864776895194464284) (lf 4765048839) (lf 4765048839)) (node (lf 1515669) (lf 1004411579695415334) (lf 1515669) (lf 1515669)) (node (lf 138553297895580) (lf 8560181054193896308774) (lf 138553297895580) (lf 138553297895580)) (lf 3326251)) (node (node (lf 936836693155233928) (lf 105564793733166) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 96718788228421268288241696) (lf 114362027737148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16913400042) (lf 936857579513495612) (lf 16913400042) (lf 16913400042)) (lf 3506545)) (node (node (lf 6107144219) (lf 116562057658446) (lf 6107144219) (lf 6107144219)) (node (lf 114912858300615) (lf 8117233999950018412552) (lf 114912858300615) (lf 114912858300615)) (lf 16712130791) (lf 1116999922186387510)) (node (node (lf 12953329809) (lf 105014500835340) (lf 12953329809) (lf 12953329809)) (node (lf 14832804051) (lf 1098979471933243404) (lf 14832804051) (lf 14832804051)) (lf 2105567) (lf 7084252369413516525592))) (node (node (node (lf 40134926016521) (lf 9298275991627431346204) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925142) (lf 108858027065392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 936846584397054000) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 1220629) (lf 9298023804341949300790) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 1044943978019749958) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 8117513262709334491216) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 33537050976269) (lf 136354072559706) (lf 33537050976269) (lf 33537050976269)) (node (lf 7583965263) (lf 909801896485978120) (lf 7583965263) (lf 7583965263)) (lf 17249018101) (lf 16644595832)) (node (node (lf 1035927981531652230) (lf 108858027065356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16577650887) (lf 9002758786880050085908) (lf 16577650887) (lf 16577650887)) (lf 8658034753) (lf 6863008534118911098904))) (node (node (node (lf 111061010333835) (lf 864793387331960872) (lf 111061010333835) (lf 111061010333835)) (node (lf 12953526455) (lf 891817741525762098) (lf 12953526455) (lf 12953526455)) (node (lf 15638257831) (lf 1044943972181000240) (lf 15638257831) (lf 15638257831)) (lf 3342667)) (node (node (lf 1237015) (lf 1135009369000837178) (lf 1237015) (lf 1237015)) (node (lf 7047028807) (lf 1099000918181838922) (lf 7047028807) (lf 7047028807)) (lf 7852679251) (lf 878287699444989976)) (node (node (lf 778273) (lf 74773166129160) (lf 778273) (lf 778273)) (node (lf 1728595) (lf 990866690986704904) (lf 1728595) (lf 1728595)) (lf 16846315707) (lf 1116971880478474256)) (node (node (lf 91277957943850287122137102) (lf 1004393986301149204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733439179) (lf 8560117993903508357140) (lf 121510733439179) (lf 121510733439179)) (lf 3178761) (lf 10201137176)))) (node (node (node (node (lf 106662426919046) (lf 6862972507520915324956) (lf 106662426919046) (lf 106662426919046)) (node (lf 11289920815357025861650) (lf 990873288258060308) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369941) (lf 91263492030502) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 44533509398537) (lf 1117009263874179112) (lf 44533509398537) (lf 44533509398537)) (node (lf 532543) (lf 990896933730746424) (lf 532543) (lf 532543)) (node (lf 16644907238) (lf 9003001997752602951730) (lf 16644907238) (lf 16644907238)) (lf 3309923)) (node (node (lf 10330428900450345598984) (lf 9150666030031676768320) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1053962173196812426) (lf 74770817318920) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 139104664576213) (lf 117660831105064)) (node (node (lf 8191210140627507527822) (lf 936823495659749384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043744303020015894674) (lf 4026925068) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153060609606975708) (lf 981863889644355600))) (node (node (node (lf 13355786375) (lf 9150449837458353291292) (lf 13355786375) (lf 13355786375)) (node (lf 134152768077972) (lf 1099000915765919782) (lf 134152768077972) (lf 134152768077972)) (node (lf 778319) (lf 8117504232420335550502) (lf 778319) (lf 778319)) (lf 3227955)) (node (node (lf 5570207763) (lf 116559910174766) (lf 5570207763) (lf 5570207763)) (node (lf 140750441922744) (lf 120959097602108) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449960527) (lf 1044949469739221052) (lf 7449960527) (lf 7449960527)) (lf 3309941)) (node (node (lf 10537361547) (lf 136353267253326) (lf 10537361547) (lf 10537361547)) (node (lf 114912858267791) (lf 6789149491433807593480) (lf 114912858267791) (lf 114912858267791)) (lf 16577880247) (lf 1080971125838446656)) (node (node (lf 417827) (lf 6375686156) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 936857579513495564) (lf 121510330785941) (lf 121510330785941)) (lf 2056383) (lf 783709901133512728))) (node (node (node (lf 79791760605869320014209030) (lf 95662343831592) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737953558569) (lf 114362027737136) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852597349) (lf 891813885987192880) (lf 7852597349) (lf 7852597349)) (lf 3195205)) (node (node (lf 10182981044251920580612) (lf 9150539923744552026166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027736550504451858438) (lf 1099000917913403462) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13577380161132323012656) (lf 9003056058540317540434) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 138555109113976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7583965257) (lf 1044909887320358920) (lf 7583965257) (lf 7583965257)) (lf 17249018041) (lf 7084252365015470014480)) (node (node (lf 31338833174537) (lf 114355585286156) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076798001593970114710) (lf 828743699055116308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050817) (lf 8043600154838469885976))) (node (node (node (lf 3154255887) (lf 1116994970222805032) (lf 3154255887) (lf 3154255887)) (node (lf 12953526425) (lf 945860937054306354) (lf 12953526425) (lf 12953526425)) (node (lf 16577781927) (lf 1098989367538040880) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 10268893331) (lf 119859250413626) (lf 10268893331) (lf 10268893331)) (node (lf 57729259986953) (lf 990906273606893648) (lf 57729259986953) (lf 57729259986953)) (lf 16846332147) (lf 107212584845336)) (node (node (lf 778255) (lf 860278797419986952) (lf 778255) (lf 778255)) (node (lf 63227757748243) (lf 8560181037701221892104) (lf 63227757748243) (lf 63227757748243)) (lf 9298289549712696230074) (lf 7822203192758487072784)) (node (node (lf 1071961176664227982) (lf 122605479002132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 7453376399873705295892) (lf 121510733373595) (lf 121510733373595)) (lf 3293449) (lf 116558433779736)))) (node (node (node (node (lf 1409392645) (lf 8855220867485170778140) (lf 1409392645) (lf 1409392645)) (node (lf 12550824083) (lf 1099000914557960212) (lf 12550824083) (lf 12550824083)) (node (lf 139103053766869) (lf 1044926379994775590) (lf 139103053766869) (lf 139103053766869)) (lf 3522847)) (node (node (lf 82209907429036952849072136) (lf 16643981352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1581247) (lf 1098983324787834936) (lf 1581247) (lf 1581247)) (node (lf 2056427) (lf 7674755362948341383224) (lf 2056427) (lf 2056427)) (lf 3260777)) (node (node (lf 10805780629) (lf 14227767368) (lf 10805780629) (lf 10805780629)) (node (lf 614413) (lf 990866690986311688) (lf 614413) (lf 614413)) (lf 16980582645) (lf 878307492130979886)) (node (node (lf 2214797329) (lf 990866691188293640) (lf 2214797329) (lf 2214797329)) (node (lf 1744981) (lf 127550328537100) (lf 1744981) (lf 1744981)) (lf 1007711) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 1134992876326420508) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 134153237332010) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 8560280133385698639910) (lf 843877) (lf 843877)) (lf 3359031)) (node (node (lf 12013707411) (lf 136351119769646) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 134153237332028) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 8117504250012521594950) (lf 16175194319) (lf 16175194319)) (lf 3408249)) (node (node (lf 14698111123) (lf 131955623329876) (lf 14698111123) (lf 14698111123)) (node (lf 131405532684431) (lf 8560036922513145774088) (lf 131405532684431) (lf 131405532684431)) (lf 2039929) (lf 963883583041880142)) (node (node (lf 88859811120682653817520134) (lf 105015306240012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134705007206549) (lf 1044946171204288524) (lf 134705007206549) (lf 134705007206549)) (lf 1958111) (lf 927825091356852248))) (node (node (node (lf 83572548509830) (lf 837769590141796392) (lf 83572548509830) (lf 83572548509830)) (node (lf 66524279136297) (lf 122609640030256) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 990893079265738800) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 10268876947) (lf 136351656640566) (lf 10268876947) (lf 10268876947)) (node (lf 127007486173319) (lf 945866978798223434) (lf 127007486173319) (lf 127007486173319)) (lf 16175194321) (lf 878285499884830736)) (node (node (lf 87971467575444) (lf 122606687084582) (lf 87971467575444) (lf 87971467575444)) (node (lf 12396716465226540187664) (lf 828737102253850632) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8389615707) (lf 783705503087001616)) (node (node (lf 57728186064937) (lf 122610311200780) (lf 57728186064937) (lf 57728186064937)) (node (lf 16711852185) (lf 1044916484390125588) (lf 16711852185) (lf 16711852185)) (lf 1157563659344281792) (lf 837753098406936600))) (node (node (node (lf 9731956871) (lf 12885426216) (lf 9731956871) (lf 9731956871)) (node (lf 1116998273120780440) (lf 105015708975160) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 57731139051561) (lf 1098992666072973360) (lf 57731139051561) (lf 57731139051561)) (lf 3195219)) (node (node (lf 12282159251) (lf 1080969471201968192) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874249) (lf 990907373118521426) (lf 57729796874249) (lf 57729796874249)) (lf 16577880243) (lf 878301993364799516)) (node (node (lf 1319055) (lf 74773166374920) (lf 1319055) (lf 1319055)) (node (lf 12470512453668838203410) (lf 9002947931467330224136) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 14020102025499227619388) (lf 100065222246416)) (node (node (lf 35737416622097) (lf 105013293056020) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003407855771) (lf 9002920916466635718676) (lf 138003407855771) (lf 138003407855771)) (lf 3457297) (lf 8855419023669752184856))))) (node (node (node (node (node (lf 155653) (lf 837755296490520604) (lf 155653) (lf 155653)) (node (lf 62125695639569) (lf 1004413777510744084) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029609626) (lf 8560235087493820203028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227925)) (node (node (lf 11745222791) (lf 589864) (lf 11745222791) (lf 11745222791)) (node (lf 137451705688242) (lf 909828286174543928) (lf 137451705688242) (lf 137451705688242)) (node (lf 108807751488355205487820872) (lf 1098999263142838320) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490135)) (node (node (lf 7896026202252887867526) (lf 8855392024062220468288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7181393995) (lf 1098999268176199772) (lf 7181393995) (lf 7181393995)) (lf 2007157) (lf 1135014318951071772)) (node (node (lf 1564827) (lf 860288693024784392) (lf 1564827) (lf 1564827)) (node (lf 133605361361107) (lf 1044916484389896204) (lf 133605361361107) (lf 133605361361107)) (lf 16980599029) (lf 9297996761853464100880))) (node (node (node (lf 1543577607) (lf 837755297430192156) (lf 1543577607) (lf 1543577607)) (node (lf 1466517) (lf 860288695038050342) (lf 1466517) (lf 1466517)) (node (lf 121510666338460) (lf 8560118003799113007142) (lf 121510666338460) (lf 121510666338460)) (lf 3195179)) (node (node (lf 936836693155233928) (lf 8855274920576303972398) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222010417) (lf 122608834625596) (lf 35738222010417) (lf 35738222010417)) (node (lf 1974507) (lf 9002947957855609290808) (lf 1974507) (lf 1974507)) (lf 3441009)) (node (node (lf 12416393353) (lf 16107044936) (lf 12416393353) (lf 12416393353)) (node (lf 1695823) (lf 666607515668217864) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 927848737836482614)) (node (node (lf 12953329821) (lf 1099000913752653832) (lf 12953329821) (lf 12953329821)) (node (lf 7852499029) (lf 936849882931986444) (lf 7852499029) (lf 7852499029)) (lf 2105595) (lf 136349106503696))) (node (node (node (lf 22541666164741) (lf 119857237147676) (lf 22541666164741) (lf 22541666164741)) (node (lf 135801968418983) (lf 101161445556272) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 134148203610154) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 14161240211) (lf 7822284278442500816950) (lf 14161240211) (lf 14161240211)) (node (lf 1459221260487163908) (lf 945864779774967878) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040911023) (lf 8117504252211544850506) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (node (lf 8781650092016033906830) (lf 828737101985349640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130805) (lf 14362894422)) (node (node (lf 126456052433063) (lf 12818284556) (lf 126456052433063) (lf 126456052433063)) (node (lf 14430134471) (lf 747678905225494548) (lf 14430134471) (lf 14430134471)) (lf 8658067569) (lf 1080947480969150488))) (node (node (node (lf 5033517067) (lf 12214255656) (lf 5033517067) (lf 5033517067)) (node (lf 66524279021593) (lf 134148203995184) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040927463) (lf 127550328635440) (lf 16040927463) (lf 16040927463)) (lf 3490121)) (node (node (lf 14295441557) (lf 9150449853951027707962) (lf 14295441557) (lf 14295441557)) (node (lf 1035945575395639430) (lf 1044957722653294666) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141303419314385) (lf 927848735286345744)) (node (node (lf 120957017759892) (lf 122608834625599) (lf 120957017759892) (lf 120957017759892)) (node (lf 131955422773392) (lf 8560117987306438590472) (lf 131955422773392) (lf 131955422773392)) (lf 16980599003) (lf 954842291477217296)) (node (node (lf 10994736874783047434250) (lf 134148203995148) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16644735128) (lf 7674674278363839266836) (lf 16644735128) (lf 16644735128)) (lf 3285391) (lf 9150449835259330035736)))) (node (node (node (node (lf 1204359) (lf 1080949679992406044) (lf 1204359) (lf 1204359)) (node (lf 11289668611578869858322) (lf 945837291984273428) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8389369947) (lf 9003056024455457079316) (lf 8389369947) (lf 8389369947)) (lf 3375385)) (node (node (lf 26939175837705) (lf 13825065000) (lf 26939175837705) (lf 26939175837705)) (node (lf 68723839311931) (lf 945860937456959544) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355549880550) (lf 8117504239017405317170) (lf 136355549880550) (lf 136355549880550)) (lf 3514795)) (node (node (lf 31337759285257) (lf 131954281152576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1053962173398212802) (lf 747672307484426248) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13724936101522781798484) (lf 13086818344)) (node (node (lf 1826967) (lf 1004411577682149384) (lf 1826967) (lf 1826967)) (node (lf 120410953375891) (lf 936839987327189004) (lf 120410953375891) (lf 120410953375891)) (lf 141304224719069) (lf 8855301925681393827856))) (node (node (node (lf 9597689991) (lf 7822284264148849655836) (lf 9597689991) (lf 9597689991)) (node (lf 2007225) (lf 1004417077253636134) (lf 2007225) (lf 2007225)) (node (lf 1826911) (lf 7674755353052736733222) (lf 1826911) (lf 1826911)) (lf 3440943)) (node (node (lf 114359947894920) (lf 8855301942174068244526) (lf 114359947894920) (lf 114359947894920)) (node (lf 96718788228421268288176160) (lf 114355585286204) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1957999) (lf 1044943972181000252) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 3959644179) (lf 117661569302606) (lf 3959644179) (lf 3959644179)) (node (lf 131405666967755) (lf 8559955857719852957704) (lf 131405666967755) (lf 131405666967755)) (lf 16712130775) (lf 1135014320695902262)) (node (node (lf 864779649611399312) (lf 91265840758796) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 16443416787) (lf 114354578489356) (lf 16443416787) (lf 16443416787)) (lf 2105535) (lf 702645109585575960))) (node (node (node (lf 40134926082057) (lf 819750793317302312) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651826838) (lf 122608834625584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 1044932977064558640) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 46731190542357) (lf 12214403126) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736550504854519879) (lf 1044943972181205062) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129454063665) (lf 9003002014245277368400) (lf 62129454063665) (lf 62129454063665)) (lf 3506557)) (node (node (lf 51129237020685) (lf 138553095848026) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436465169) (lf 936823494652854280) (lf 5436465169) (lf 5436465169)) (lf 16712114409) (lf 16913031292)) (node (node (lf 31339370061863) (lf 122608834625548) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430036119) (lf 828743699055067156) (lf 14430036119) (lf 14430036119)) (lf 8657969217) (lf 7084369463003828371480))) (node (node (node (lf 1946263563) (lf 102259413696552) (lf 1946263563) (lf 1946263563)) (node (lf 12416639129) (lf 1004411580500721714) (lf 12416639129) (lf 12416639129)) (node (lf 16040911047) (lf 936859778536783920) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 3691192343) (lf 113262180548666) (lf 3691192343) (lf 3691192343)) (node (lf 4899528713) (lf 945870277333106768) (lf 4899528713) (lf 4899528713)) (lf 7852679219) (lf 107212584583192)) (node (node (lf 221207) (lf 122604673400840) (lf 221207) (lf 221207)) (node (lf 47834460741651) (lf 1044909887320457224) (lf 47834460741651) (lf 47834460741651)) (lf 16846250203) (lf 1134986279256391696)) (node (node (lf 104465350049934) (lf 105013292908564) (lf 104465350049934) (lf 104465350049934)) (node (lf 138003542139091) (lf 9002839851673342902292) (lf 138003542139091) (lf 138003542139091)) (lf 3211529) (lf 1116976278525247512)))) (node (node (node (node (lf 872488965) (lf 7084333436405832597532) (lf 872488965) (lf 872488965)) (node (lf 12550856883) (lf 1044940126843371540) (lf 12550856883) (lf 12550856883)) (node (lf 6241820701) (lf 891803990382477350) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 82209907356971112272592904) (lf 14362001448) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 516155) (lf 990893079467360312) (lf 516155) (lf 516155)) (node (lf 16644964585) (lf 1044936275599523896) (lf 16644964585) (lf 16644964585)) (lf 3342691)) (node (node (lf 10268893333) (lf 9298276011418640646208) (lf 10268893333) (lf 10268893333)) (node (lf 8634058124478159274122) (lf 891787497707765768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549875) (lf 1597480)) (node (node (lf 2214830105) (lf 1004417075240370184) (lf 2214830105) (lf 2214830105)) (node (lf 8929188018558074372242) (lf 111055640854540) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1056891) (lf 9664266256))) (node (node (node (lf 11208351879) (lf 927827290380369948) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 105015306240042) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 8560226090190170095654) (lf 1827035) (lf 1827035)) (lf 3277107)) (node (node (lf 5570453523) (lf 8855392014166615818286) (lf 5570453523) (lf 5570453523)) (node (lf 1153027620231119008) (lf 120952655151164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 1044956066809086012) (lf 7449731119) (lf 7449731119)) (lf 3342709)) (node (node (lf 12550643867) (lf 138552290541646) (lf 12550643867) (lf 12550643867)) (node (lf 131405532717255) (lf 747672308961034248) (lf 131405532717255) (lf 131405532717255)) (lf 16577781975) (lf 113262784528456)) (node (node (lf 1368103) (lf 12818186252) (lf 1368103) (lf 1368103)) (node (lf 16443482325) (lf 1044943972181000204) (lf 16443482325) (lf 16443482325)) (lf 2023663) (lf 819738698689347608))) (node (node (node (lf 79791760605869320014209028) (lf 954858784151683112) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 35737953558553) (lf 114355585286192) (lf 35737953558553) (lf 35737953558553)) (node (lf 860261) (lf 909828284765110320) (lf 860261) (lf 860261)) (lf 3260741)) (node (node (lf 10182981046450943836164) (lf 117659958689846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12027736550504854511622) (lf 936859785985917002) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 111225898279995991730552880) (lf 3441023)) (node (node (lf 85837127663781805736280076) (lf 105012488036360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436416017) (lf 1098953083654111240) (lf 5436416017) (lf 5436416017)) (lf 16712016057) (lf 702640711539064848)) (node (node (lf 57728185999399) (lf 115455096930316) (lf 57728185999399) (lf 57728185999399)) (node (lf 16711868629) (lf 81367887380500) (lf 16711868629) (lf 16711868629)) (lf 17249018097) (lf 100065759117336))) (node (node (node (lf 5301739535) (lf 1135009369000722472) (lf 5301739535) (lf 5301739535)) (node (lf 16711688377) (lf 1004418177570586674) (lf 16711688377) (lf 16711688377)) (node (lf 15503777959) (lf 945870276460675120) (lf 15503777959) (lf 15503777959)) (lf 3539279)) (node (node (lf 10268893319) (lf 138550948364346) (lf 10268893319) (lf 10268893319)) (node (lf 7047094345) (lf 1044949469739343952) (lf 7047094345) (lf 7047094345)) (lf 16443662547) (lf 13087473688)) (node (node (lf 86441664369572614215221262) (lf 747672311309844488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512453668972429395) (lf 8117477194329896861704) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 2072701) (lf 95667175669776)) (node (node (lf 35737416622121) (lf 860285395295158292) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003542139035) (lf 7674737328758622568468) (lf 138003542139035) (lf 138003542139035)) (lf 3326217) (lf 9150539907251877609496)))) (node (node (node (node (lf 106501) (lf 7084369465202851627036) (lf 106501) (lf 106501)) (node (lf 16308986035) (lf 105014500868134) (lf 16308986035) (lf 16308986035)) (node (lf 121510733455517) (lf 1098969576328527910) (lf 121510733455517) (lf 121510733455517)) (lf 3162407)) (node (node (lf 82209907429036952849055752) (lf 16912449576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564859) (lf 1098979471933562936) (lf 1564859) (lf 1564859)) (node (lf 1925323) (lf 8117477220718175928376) (lf 1925323) (lf 1925323)) (lf 3309929)) (node (node (lf 10268876937) (lf 1080980466318344264) (lf 10268876937) (lf 10268876937)) (node (lf 6241738765) (lf 1044909887320064008) (lf 6241738765) (lf 6241738765)) (lf 16712114389) (lf 107214061240366)) (node (node (lf 4362346521) (lf 1044940126038065160) (lf 4362346521) (lf 4362346521)) (node (lf 6241820755) (lf 134148203610124) (lf 6241820755) (lf 6241820755)) (lf 974959) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 134148203995178) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 9003056034351061729318) (lf 942181) (lf 942181)) (lf 3424567)) (node (node (lf 14161191059) (lf 138550143057966) (lf 14161191059) (lf 14161191059)) (node (lf 1663171) (lf 1004413780866187334) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 8560226107782356140102) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 12550627467) (lf 138552693194836) (lf 12550627467) (lf 12550627467)) (node (lf 8781650092566125297862) (lf 74770012258312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 70926621122665) (lf 13826023502)) (node (node (lf 100617059360903) (lf 122607492284428) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098999269653364884) (lf 990906273405468684) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1958079) (lf 954846689523728408))) (node (node (node (lf 9664798854) (lf 864791188308672552) (lf 9664798854) (lf 9664798854)) (node (lf 66524279136281) (lf 120952655151152) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986815079) (lf 1044936275599491120) (lf 7986815079) (lf 7986815079)) (lf 3211591)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (node (lf 127008023044231) (lf 1004418179181199434) (lf 127008023044231) (lf 127008023044231)) (lf 132507192074449) (lf 107212047712272)) (node (node (lf 990879889489084564) (lf 12818571306) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 132505178595473) (lf 7305739390291907379208) (lf 132505178595473) (lf 132505178595473)) (lf 8389615675) (lf 819734300642836496)) (node (node (lf 57727649128457) (lf 127556167467020) (lf 57727649128457) (lf 57727649128457)) (node (lf 16644751572) (lf 1098959680723877908) (lf 16644751572) (lf 16644751572)) (lf 3162371) (lf 9297996766251510611992))) (node (node (node (lf 11745239183) (lf 1080969471201902632) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 891817741928415288) (lf 1531963) (lf 1531963)) (node (lf 66528037642313) (lf 990907372917112880) (lf 66528037642313) (lf 66528037642313)) (lf 3277139)) (node (node (lf 14429642899) (lf 1116998268757803072) (lf 14429642899) (lf 14429642899)) (node (lf 12101532530700077023240) (lf 1044950569250971730) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16846315731) (lf 107212853280796)) (node (node (lf 1564833) (lf 105012487651336) (lf 1564833) (lf 1564833)) (node (lf 12470512453668972421138) (lf 8560280116893024223240) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 114852675792889672658288700) (lf 9150404794865009737744)) (node (node (lf 62126769446959) (lf 891817739512496148) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003407790235) (lf 8117504222524730900500) (lf 138003407790235) (lf 138003407790235)) (lf 3490065) (lf 131951596797976))))) (node (node (node (node (node (lf 155655) (lf 864776894657396764) (lf 155655) (lf 155655)) (node (lf 62126769446929) (lf 936830092729516052) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956382669815962) (lf 9002956945263654748180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077)) (node (node (lf 13892706439) (lf 131948912115752) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998078618) (lf 936853738202202168) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807456308923179341512744) (lf 1099005860212703280) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539287)) (node (node (lf 1253401) (lf 9150539929242110165056) (lf 1253401) (lf 1253401)) (node (lf 12175328519692063694858) (lf 1098999263142862940) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 68727597867093) (lf 107214061027368)) (node (node (lf 1826971) (lf 1004403881100640264) (lf 1826971) (lf 1826971)) (node (lf 120410819158163) (lf 1098959680723648524) (lf 120410819158163) (lf 120410819158163)) (lf 139105067245789) (lf 864770298124697616))) (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (node (lf 2007219) (lf 1004403883113906214) (lf 2007219) (lf 2007219)) (node (lf 1135028616763703452) (lf 936839987327369254) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3244331)) (node (node (lf 114358941237384) (lf 864786790799114286) (lf 114358941237384) (lf 114358941237384)) (node (lf 96716463925156082222497824) (lf 111057050353724) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2072811) (lf 9002956965054864048184) (lf 2072811) (lf 2072811)) (lf 3457393)) (node (node (lf 6789122479188201341064) (lf 16643981384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100949364644900102929465358) (lf 7305577260705321746440) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986667575) (lf 13087719478)) (node (node (lf 10805780625) (lf 81370235961356) (lf 10805780625) (lf 10805780625)) (node (lf 6241820693) (lf 990893079265738764) (lf 6241820693) (lf 6241820693)) (lf 2105591) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 131951865233436) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010591510958326464662) (lf 12818284592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 1044949469739221034) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 14161436819) (lf 105565330604086) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 1004418178912763974) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 8560226109981379395658) (lf 16040714415) (lf 16040714415)) (lf 3219847)) (node (node (lf 33537051025429) (lf 138552827412566) (lf 33537051025429) (lf 33537051025429)) (node (lf 1712209) (lf 74770817613832) (lf 1712209) (lf 1712209)) (lf 16712130793) (lf 14631329882)) (node (node (lf 126455515504774) (lf 6375833612) (lf 126455515504774) (lf 126455515504774)) (node (lf 16577650899) (lf 6789149498030877360148) (lf 16577650899) (lf 16577650899)) (lf 8658067521) (lf 1116976278524985368))) (node (node (node (lf 13624270987) (lf 1080963973643681832) (lf 13624270987) (lf 13624270987)) (node (lf 11511056563710617518104) (lf 134155384815664) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16577798375) (lf 936857579513495600) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 14295474325) (lf 12482838586) (lf 14295474325) (lf 14295474325)) (node (lf 8486466157489704943750) (lf 1098989372571549770) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1153054011731804368) (lf 963877532305375248)) (node (node (lf 270359) (lf 115461539487826) (lf 270359) (lf 270359)) (node (lf 131955422773392) (lf 891787497708158984) (lf 131955422773392) (lf 131955422773392)) (lf 16980598971) (lf 9664004112)) (node (node (lf 10994736881380117200906) (lf 134155384815628) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 7748461254658811691028) (lf 1794139) (lf 1794139)) (lf 3293443) (lf 9298023787849274884120)))) (node (node (node (node (lf 1597575) (lf 1116978477548240924) (lf 1597575) (lf 1597575)) (node (lf 11289920815357227327522) (lf 1004418175557320724) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6241869853) (lf 801731996492890150) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 44531361882121) (lf 14227767336) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570860061) (lf 945857083193573432) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880550) (lf 8560226096787239862322) (lf 136355549880550) (lf 136355549880550)) (lf 3162467)) (node (node (lf 31338296188937) (lf 136352327729216) (lf 31338296188937) (lf 31338296188937)) (node (lf 981897982089117834) (lf 74770012012552) (lf 981897982089117834) (lf 981897982089117834)) (lf 139104933028083) (lf 113262784528424)) (node (node (lf 1564815) (lf 1004413776705437704) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 1044926379994693644) (lf 133605092909203) (lf 133605092909203)) (lf 17249050845) (lf 9150449830861283524624))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 16443187349) (lf 1004418176765280294) (lf 16443187349) (lf 16443187349)) (node (lf 778331) (lf 8560199068592405823526) (lf 778331) (lf 778331)) (lf 3506479)) (node (node (lf 1204243) (lf 11677532206) (lf 1204243) (lf 1204243)) (node (lf 96718788228421268019740704) (lf 115461539381308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584211023) (lf 990902974870536252) (lf 7584211023) (lf 7584211023)) (lf 3178869)) (node (node (lf 6107389979) (lf 119860592590926) (lf 6107389979) (lf 6107389979)) (node (lf 114912858300559) (lf 9002677715489687502856) (lf 114912858300559) (lf 114912858300559)) (lf 16712130743) (lf 13087752250)) (node (node (lf 319523) (lf 122606686879756) (lf 319523) (lf 319523)) (node (lf 14295916693) (lf 127550328635404) (lf 14295916693) (lf 14295916693)) (lf 2056439) (lf 85772107743256))) (node (node (node (lf 79791760605864921497911300) (lf 837765192095219752) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653868811560468630) (lf 111057050353712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1098976173398310960) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 10182728842672787832836) (lf 1116992771199664182) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027664488512367419398) (lf 1098987173548294214) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13577380161132323209296) (lf 9003056057440805912656) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539325)) (node (node (lf 51131384569877) (lf 136355548954736) (lf 51131384569877) (lf 51131384569877)) (node (lf 62127843434569) (lf 945830694041813000) (lf 62127843434569) (lf 62127843434569)) (lf 16712114361) (lf 702640709391581200)) (node (node (lf 26940786663433) (lf 111057050353676) (lf 26940786663433) (lf 26940786663433)) (node (lf 16577650839) (lf 936830091722571796) (lf 16577650839) (lf 16577650839)) (lf 17249050873) (lf 819738699897421848))) (node (node (node (lf 1946296333) (lf 12482723880) (lf 1946296333) (lf 1946296333)) (node (lf 16711622839) (lf 909832140035276850) (lf 16711622839) (lf 16711622839)) (node (lf 16040911015) (lf 990902974870536240) (lf 16040911015) (lf 16040911015)) (lf 3408207)) (node (node (lf 5838675991) (lf 116560715481146) (lf 5838675991) (lf 5838675991)) (node (lf 57729796874311) (lf 1004418179583852624) (lf 57729796874311) (lf 57729796874311)) (lf 7718199347) (lf 878297595049787416)) (node (node (lf 778267) (lf 860268901815189512) (lf 778267) (lf 778267)) (node (lf 63228026216531) (lf 7674737322161552801800) (lf 63228026216531) (lf 63228026216531)) (lf 16846250171) (lf 7084333429808762830864)) (node (node (lf 130854635823270) (lf 105013292957716) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510733439131) (lf 936830091722719252) (lf 121510733439131) (lf 121510733439131)) (lf 3227913) (lf 1134990677303164952)))) (node (node (node (node (lf 1409359877) (lf 7822203199355556839452) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 1044916484390510612) (lf 12282388627) (lf 12282388627)) (node (lf 68725718556701) (lf 936839987327270950) (lf 68725718556701) (lf 68725718556701)) (lf 3359007)) (node (node (lf 82209907429028706310520840) (lf 14630469672) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 516151) (lf 1044940129259290680) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 7674737348549831868472) (lf 7181262891) (lf 7181262891)) (lf 3178857)) (node (node (lf 10268893321) (lf 13825065032) (lf 10268893321) (lf 10268893321)) (node (lf 663627) (lf 909801896485683208) (lf 663627) (lf 663627)) (lf 16443662549) (lf 131954482479144)) (node (node (lf 2214830097) (lf 945830694914506760) (lf 2214830097) (lf 2214830097)) (node (lf 8929206032956583854226) (lf 114354578391052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1056879) (lf 1080943082922901520))) (node (node (node (lf 13355835527) (lf 10469572636) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 105015708942378) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 8560235097389424853030) (lf 1827031) (lf 1827031)) (lf 3309875)) (node (node (lf 10134659219) (lf 119858445107246) (lf 10134659219) (lf 10134659219)) (node (lf 140750441922720) (lf 127556167467068) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175194347) (lf 7748542346939895201862) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 14698127515) (lf 117661971955796) (lf 14698127515) (lf 14698127515)) (node (lf 113813078204559) (lf 7305658325498614562824) (lf 113813078204559) (lf 113813078204559)) (lf 16577781943) (lf 1597512)) (node (node (lf 30239724216359) (lf 6375735308) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832803989) (lf 936859778536783884) (lf 14832803989) (lf 14832803989)) (lf 2023647) (lf 864774695634141208))) (node (node (node (lf 84122371432583) (lf 11677319208) (lf 84122371432583) (lf 84122371432583)) (node (lf 66524816023607) (lf 115461539381296) (lf 66524816023607) (lf 66524816023607)) (node (lf 958565) (lf 936849882931986480) (lf 958565) (lf 958565)) (lf 3293509)) (node (node (lf 10182981046451145187332) (lf 119858981978166) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 127008023109831) (lf 936859779543466058) (lf 127008023109831) (lf 127008023109831)) (lf 13577380161131920359472) (lf 3506559)) (node (node (lf 121506572230805) (lf 12818571276) (lf 121506572230805) (lf 121506572230805)) (node (lf 7583965201) (lf 7674647250169005228040) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812360888) (lf 85771570872336)) (node (node (lf 57727112241161) (lf 122609640030220) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150809) (lf 936830091722620948) (lf 14430150809) (lf 14430150809)) (lf 17249018049) (lf 9150404799263056248856))) (node (node (node (lf 5301985295) (lf 105557948629032) (lf 5301985295) (lf 5301985295)) (node (lf 16711622809) (lf 1044940128856637490) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266164902) (lf 990906273405468720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211601)) (node (node (lf 12282175639) (lf 9298276008120105762874) (lf 12282175639) (lf 12282175639)) (node (lf 5436416009) (lf 1098992666073096272) (lf 5436416009) (lf 5436416009)) (lf 16443662515) (lf 1080971123154092056)) (node (node (lf 1319067) (lf 1004393985495842824) (lf 1319067) (lf 1319067)) (node (lf 12470404365078758055954) (lf 8117504215927661133832) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 68727732084797) (lf 8855220860888101011472)) (node (node (lf 26941189333009) (lf 860288693830090772) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855819) (lf 8560181044298291658772) (lf 138003407855819) (lf 138003407855819)) (lf 3244301) (lf 117657945423896)))) (node (node (node (node (lf 172037) (lf 100066027552796) (lf 172037) (lf 172037)) (node (lf 1089973376620322962) (lf 105014500917286) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103053766813) (lf 828753594928267302) (lf 139103053766813) (lf 139103053766813)) (lf 3211559)) (node (node (lf 114908697059465) (lf 1117024657037197352) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564855) (lf 1099000916973879352) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 8560199078488010473528) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 12416393365) (lf 1117009263874179144) (lf 12416393365) (lf 12416393365)) (node (lf 761937) (lf 6124985639985762959368) (lf 761937) (lf 761937)) (lf 16980549845) (lf 13087653934)) (node (node (lf 4362346513) (lf 1044909887320743944) (lf 4362346513) (lf 4362346513)) (node (lf 7852433491) (lf 1098976173398310924) (lf 7852433491) (lf 7852433491)) (lf 974943) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 8855364982673246896156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 105015306240048) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 101158828245034) (lf 942183) (lf 942183)) (lf 3506487)) (node (node (lf 12013723795) (lf 7084387493895012302902) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 936857586962661446) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 9002947965552190685254) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 14698111115) (lf 9150666041026793046100) (lf 14698111115) (lf 14698111115)) (node (lf 8191291231262545068174) (lf 936823494652805128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528306077753) (lf 1080977173353726030)) (node (node (lf 127005875364007) (lf 105015708942348) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 1044949469739221004) (lf 1761367) (lf 1761367)) (lf 9445859000902036996286) (lf 963853888912687128))) (node (node (node (lf 10201669766) (lf 100060390408232) (lf 10201669766) (lf 10201669766)) (node (lf 35737953443865) (lf 127556167467056) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047274567) (lf 1098979471933243440) (lf 7047274567) (lf 7047274567)) (lf 3260743)) (node (node (lf 10537312403) (lf 9150666024534118629430) (lf 10537312403) (lf 10537312403)) (node (lf 1035945575865442498) (lf 990902975072010314) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 17248952553) (lf 878297594512916496)) (node (node (lf 990879889489084564) (lf 105015306608690) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16107839694) (lf 7453313342881852227592) (lf 16107839694) (lf 16107839694)) (lf 8255135803) (lf 837748699420753936)) (node (node (lf 57728185999369) (lf 127550328922124) (lf 57728185999369) (lf 57728185999369)) (node (lf 14363033752) (lf 7674647256766074994708) (lf 14363033752) (lf 14363033752)) (lf 3187075) (lf 864774696171208728))) (node (node (node (lf 13892722831) (lf 1116998268757737512) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 891813887665029176) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 1044950569250865200) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 12282159239) (lf 1135012667535720512) (lf 12282159239) (lf 12282159239)) (node (lf 6107553867) (lf 1098993770618060882) (lf 6107553867) (lf 6107553867)) (lf 16846315699) (lf 927848736091652124)) (node (node (lf 1826977) (lf 74773166424072) (lf 1826977) (lf 1826977)) (node (lf 120410953392339) (lf 81367081844748) (lf 120410953392339) (lf 120410953392339)) (lf 14020102025499227422780) (lf 7084387473004291375120)) (node (node (lf 62125695688721) (lf 1004411578487455764) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 8560226080294565445652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522833) (lf 136349643374616))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 85766739132444) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1466419) (lf 1004417076045676564) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 8560280123490093989908) (lf 1810525) (lf 1810525)) (lf 3293461)) (node (node (lf 13892968591) (lf 136347495497768) (lf 13892968591) (lf 13892968591)) (node (lf 137451705688218) (lf 936849883938816056) (lf 137451705688218) (lf 137451705688218)) (node (lf 108807751456828358694338600) (lf 9002839868166017318962) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835)) (node (node (lf 13745439023113) (lf 117660629778496) (lf 13745439023113) (lf 13745439023113)) (node (lf 129207314800843) (lf 1099005865245966440) (lf 129207314800843) (lf 129207314800843)) (lf 13724936103172250681444) (lf 107214597963816)) (node (node (lf 1237135) (lf 105012487749640) (lf 1237135) (lf 1237135)) (node (lf 133604958691475) (lf 828753594659684364) (lf 133604958691475) (lf 133604958691475)) (lf 16980599005) (lf 7822284257551779889168))) (node (node (node (lf 4764803079) (lf 9150422815860589019164) (lf 4764803079) (lf 4764803079)) (node (lf 16443138197) (lf 105014501015590) (lf 16443138197) (lf 16443138197)) (node (lf 138553297944732) (lf 1044926379994873894) (lf 138553297944732) (lf 138553297944732)) (lf 3309867)) (node (node (lf 114359947894926) (lf 7822284274044454305838) (lf 114359947894926) (lf 114359947894926)) (node (lf 96718788228421268288241712) (lf 122609103093820) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2072817) (lf 8560280143281303289912) (lf 2072817) (lf 2072817)) (lf 3482023)) (node (node (lf 3959660571) (lf 16912449608) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644900102929432590) (lf 7674512142180183867400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712130803) (lf 1080971125167358006)) (node (node (lf 12953329817) (lf 122605478772748) (lf 12953329817) (lf 12953329817)) (node (lf 7852433429) (lf 1044936275599491084) (lf 7852433429) (lf 7852433429)) (lf 2105583) (lf 6862891440528599253016))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925158) (lf 108864469516336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 828760191729549360) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 7748434236364146507923) (lf 9150449851752004452406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834058006599) (lf 990900776048754758) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855513644349823500462) (lf 8560280153176907939914) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 33537319477269) (lf 131956025983066) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436465225) (lf 891787497708060680) (lf 5436465225) (lf 5436465225)) (lf 16712130745) (lf 16107724912)) (node (node (lf 126456052375686) (lf 14965768204) (lf 126456052375686) (lf 126456052375686)) (node (lf 14430134423) (lf 7748380189865518874644) (lf 14430134423) (lf 14430134423)) (lf 8658034801) (lf 95667712540696))) (node (node (node (lf 13624369291) (lf 1116992771199516712) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289750265880) (lf 860288695843356722) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15638257863) (lf 990900775847247920) (lf 15638257863) (lf 15638257863)) (lf 3195211)) (node (node (lf 954848893111279762) (lf 1080966172667084858) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 5436416071) (lf 1098989367538212938) (lf 5436416071) (lf 5436416071)) (lf 1990771) (lf 13087408144)) (node (node (lf 270351) (lf 127556167467103) (lf 270351) (lf 270351)) (node (lf 16107839632) (lf 936823494652952584) (lf 16107839632) (lf 16107839632)) (lf 16846315739) (lf 1080943082922639376)) (node (node (lf 26941189349415) (lf 860278798225293332) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357895706) (lf 8117396136133673811988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326211) (lf 954846689523990552)))) (node (node (node (node (lf 1204363) (lf 1134992876326158364) (lf 1204363) (lf 1204363)) (node (lf 11289920813158002606098) (lf 990896931314827284) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 828753594659766310) (lf 68725718605853) (lf 68725718605853)) (lf 3490073)) (node (node (lf 44533509398541) (lf 1080980466318344232) (lf 44533509398541) (lf 44533509398541)) (node (lf 68723839311901) (lf 1004418177973239864) (lf 68723839311901) (lf 68723839311901)) (node (lf 16108036326) (lf 9002947954557074407474) (lf 16108036326) (lf 16108036326)) (lf 3195235)) (node (node (lf 10330428900450345598996) (lf 138551351017536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1053955576127045770) (lf 828737101985054728) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712114419) (lf 116561319460904)) (node (node (lf 1826959) (lf 936853734980976648) (lf 1826959) (lf 1826959)) (node (lf 8929206034056162730178) (lf 101158828245004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980549853) (lf 9298023783451228373008))) (node (node (node (lf 11208302727) (lf 8855301932278463594524) (lf 11208302727) (lf 11208302727)) (node (lf 2007189) (lf 1098969576328912934) (lf 2007189) (lf 2007189)) (node (lf 778327) (lf 9002920926362240368678) (lf 778327) (lf 778327)) (lf 3162419)) (node (node (lf 3422724115) (lf 113261375242286) (lf 3422724115) (lf 3422724115)) (node (lf 106115624272032) (lf 122609640030268) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584210991) (lf 990906273405468732) (lf 7584210991) (lf 7584210991)) (lf 3277173)) (node (node (lf 10537361555) (lf 131955220676686) (lf 10537361555) (lf 10537361555)) (node (lf 131405666967751) (lf 747672308155727880) (lf 131405666967751) (lf 131405666967751)) (lf 16577880279) (lf 13087801408)) (node (node (lf 352291) (lf 12818137100) (lf 352291) (lf 352291)) (node (lf 134705007206611) (lf 134148203708428) (lf 134705007206611) (lf 134705007206611)) (lf 2056431) (lf 9297861658262689251352))) (node (node (node (lf 79791760605869319544422404) (lf 864786790262095912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515577) (lf 114354578513968) (lf 1515577) (lf 1515577)) (node (lf 133056612319426) (lf 101159096746032) (lf 133056612319426) (lf 133056612319426)) (lf 3178821)) (node (node (lf 10182981046451145187346) (lf 113261912113206) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736546106405347334) (lf 1098987168514957382) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13577312605488242360368) (lf 9003002015344788996178) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3359103)) (node (node (lf 51131384569869) (lf 138554572243056) (lf 51131384569869) (lf 51131384569869)) (node (lf 62127843434513) (lf 990866690986606600) (lf 62127843434513) (lf 62127843434513)) (lf 17249018089) (lf 6862891436130552741904)) (node (node (lf 57727649128487) (lf 122609103093772) (lf 57727649128487) (lf 57727649128487)) (node (lf 135804116164807) (lf 1098959680723828756) (lf 135804116164807) (lf 135804116164807)) (lf 17249050865) (lf 7822239225953552613400))) (node (node (node (lf 9887580933094851559428) (lf 1080966172666970152) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136901614297241) (lf 1004417078058942514) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577781959) (lf 1044946171204288560) (lf 16577781959) (lf 16577781959)) (lf 3440975)) (node (node (lf 5838921751) (lf 117660227125306) (lf 5838921751) (lf 5838921751)) (node (lf 44535120453641) (lf 990906280049344592) (lf 44535120453641) (lf 44535120453641)) (lf 16577896691) (lf 878301993096364056)) (node (node (lf 778263) (lf 1004384089891045384) (lf 778263) (lf 778263)) (node (lf 50033618214931) (lf 8117459179931387346952) (lf 50033618214931) (lf 50033618214931)) (lf 16846119099) (lf 783705504831881232)) (node (node (lf 130854635823246) (lf 81370236190740) (lf 130854635823246) (lf 130854635823246)) (node (lf 138003542139083) (lf 1044916484390223892) (lf 138003542139083) (lf 138003542139083)) (lf 3260681) (lf 113259898847256)))) (node (node (node (node (lf 73733) (lf 95667980976156) (lf 73733) (lf 73733)) (node (lf 16308953267) (lf 1098983322371915796) (lf 16308953267) (lf 16308953267)) (node (lf 8389369885) (lf 945847186716229670) (lf 8389369885) (lf 8389369885)) (lf 3473695)) (node (node (lf 82209907429036952849072140) (lf 16107044904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516143) (lf 1044936275599810616) (lf 516143) (lf 516143)) (node (lf 1958123) (lf 8560181064089500958776) (lf 1958123) (lf 1958123)) (lf 3211625)) (node (node (lf 12416393367) (lf 981901273039798344) (lf 12416393367) (lf 12416393367)) (node (lf 761931) (lf 936823494652559368) (lf 761931) (lf 761931)) (lf 139104933028053) (lf 878301994572759086)) (node (node (lf 4362346525) (lf 1004418174752014344) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 120952453464076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056863) (lf 1134986279256653840))) (node (node (node (lf 11208417415) (lf 1080949679992668188) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 127556167467050) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 9002956955159259398182) (lf 1827023) (lf 1827023)) (lf 3326259)) (node (node (lf 10403094675) (lf 131953073193006) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119008) (lf 127550328922172) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 9002920943954426413126) (lf 16175194343) (lf 16175194343)) (lf 3375481)) (node (node (lf 12550627475) (lf 119860995244116) (lf 12550627475) (lf 12550627475)) (node (lf 131405532717199) (lf 7674593206973476683784) (lf 131405532717199) (lf 131405532717199)) (lf 16577650871) (lf 131954482479176)) (node (node (lf 88859811084653856798556166) (lf 14965669900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16443416725) (lf 990902974870536204) (lf 16443416725) (lf 16443416725)) (lf 2023615) (lf 83567715876888))) (node (node (node (lf 83572548509830) (lf 1080959575597105192) (lf 83572548509830) (lf 83572548509830)) (node (lf 31339772715033) (lf 115455096930352) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892455) (lf 945857082320945200) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (node (lf 118211393151111) (lf 1004417079669555274) (lf 118211393151111) (lf 118211393151111)) (lf 16175194345) (lf 13086818339)) (node (node (lf 121506840682645) (lf 105013293342740) (lf 121506840682645) (lf 121506840682645)) (node (lf 62127843385361) (lf 9002812823478508863496) (lf 62127843385361) (lf 62127843385361)) (lf 2056315) (lf 9297861653864642740240)) (node (node (lf 31339370061833) (lf 120952655151116) (lf 31339370061833) (lf 31339370061833)) (node (lf 16711868569) (lf 990873288056373268) (lf 16711868569) (lf 16711868569)) (lf 17248952513) (lf 7084387477402337886232))) (node (node (node (lf 9731956875) (lf 954868679756480552) (lf 9731956875) (lf 9731956875)) (node (lf 136902151184537) (lf 1098983324385181746) (lf 136902151184537) (lf 136902151184537)) (node (lf 1908841) (lf 1044949469739221040) (lf 1908841) (lf 1908841)) (lf 3162451)) (node (node (lf 14429659287) (lf 12885491776) (lf 14429659287) (lf 14429659287)) (node (lf 7047028745) (lf 1099000918584492112) (lf 7047028745) (lf 7047028745)) (lf 16577880275) (lf 107212853018652)) (node (node (lf 1319063) (lf 105012487602184) (lf 1319063) (lf 1319063)) (node (lf 12470512451469814947858) (lf 8560226073697495678984) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 68727329235005) (lf 7084369458605781860368)) (node (node (lf 62125695688745) (lf 1004403881905946644) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410684874907) (lf 9002902902068126203924) (lf 120410684874907) (lf 120410684874907)) (lf 3375377) (lf 119856968712216)))) (node (node (node (node (lf 1105927) (lf 9150404801462079504412) (lf 1105927) (lf 1105927)) (node (lf 1515699) (lf 860285396503117862) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 7305739406784581795878) (lf 139103053717661) (lf 139103053717661)) (lf 3260711)) (node (node (lf 114909770817673) (lf 7822257252446690033710) (lf 114909770817673) (lf 114909770817673)) (node (lf 1564847) (lf 108864469516348) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 8117504242315940200504) (lf 16846250187) (lf 16846250187)) (lf 3285391)) (node (node (lf 10805780617) (lf 14362001480) (lf 10805780617) (lf 10805780617)) (node (lf 663565) (lf 666607514862911496) (lf 663565) (lf 663565)) (lf 1135043461982863572) (lf 1080971124630487086)) (node (node (lf 10805813401) (lf 1098983321566609416) (lf 10805813401) (lf 10805813401)) (node (lf 5704933397) (lf 891813885987192844) (lf 5704933397) (lf 5704933397)) (lf 909407) (lf 119856431841296))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 122607492284464) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 114354578391082) (lf 942187) (lf 942187)) (lf 3277113)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (node (lf 696393) (lf 936857580520210502) (lf 696393) (lf 696393)) (node (lf 16040943791) (lf 8560280150977884684358) (lf 16040943791) (lf 16040943791)) (lf 3506553)) (node (node (lf 14698373275) (lf 119861129461846) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125297806) (lf 1044909887320309768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259515448) (lf 1117005970372755534)) (node (node (lf 127005875298439) (lf 101161445556236) (lf 127005875298439) (lf 127005875298439)) (node (lf 12618104422856248672278) (lf 1098992666072973324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105473) (lf 981868287690604568))) (node (node (node (lf 10201727113) (lf 954863182198259752) (lf 10201727113) (lf 10201727113)) (node (lf 66524816023593) (lf 127550328922160) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274535) (lf 114354578489392) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 10537345173) (lf 864793387868880954) (lf 10537345173) (lf 10537345173)) (node (lf 963883583311200390) (lf 1004423676739420234) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175145169) (lf 878301992559493136)) (node (node (lf 120957017759898) (lf 105015709261880) (lf 120957017759898) (lf 120957017759898)) (node (lf 14027440272) (lf 7674674271766769500168) (lf 14027440272) (lf 14027440272)) (lf 16980599027) (lf 864770297587630096)) (node (node (lf 32438747488267) (lf 127558314950668) (lf 32438747488267) (lf 32438747488267)) (node (lf 136353804877976) (lf 7305739396888977145876) (lf 136353804877976) (lf 136353804877976)) (lf 3195139) (lf 7822284261949826400280))) (node (node (node (lf 11745222795) (lf 1135012667535654952) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109979) (lf 1004411580903374904) (lf 138001260109979) (lf 138001260109979)) (node (lf 62129453998121) (lf 1098993765584617520) (lf 62129453998121) (lf 62129453998121)) (lf 3359063)) (node (node (lf 14429642887) (lf 113262583201856) (lf 14429642887) (lf 14429642887)) (node (lf 7181295691) (lf 1098993765584724050) (lf 7181295691) (lf 7181295691)) (lf 16309182643) (lf 13087506460)) (node (node (lf 1269911) (lf 122604673695752) (lf 1269911) (lf 1269911)) (node (lf 133605092925651) (lf 828743699054886924) (lf 133605092925651) (lf 133605092925651)) (lf 14020088513050675216444) (lf 837748700360425488)) (node (node (lf 35737416572945) (lf 909832138022010900) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191345281055680184474) (lf 9002947938064399990804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178773) (lf 783712100156768284))))))
set_option maxRecDepth 524288 in
private def p21648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34da35ec2f11a951ad62198d6c8d5f005c6994283853e0a0a353c7b30f891a2e101876c8d130a44691462f892a18ba338c42d1a31193600e8d1282c717340b1420b8362082a156c2910559078e0d781e284730a5411c41b9835a06e20dbc1ad036d07a614b81e8842306c4108420d83620832154c29105510a9e14882a6854b0a4415243e7885a0f9a192c4310649185632686148c97193432545fd8c9a17f2308c68b0c21198e34586708bf71a2c2fd46418d16198a307c68b0c1d001e32080068be719042f946378c8218da2f2c6890bc91a9635386a48d031af4340469f8d921b1a343c6c90d0d1a3e368868e8bcf1b442f3467f8da219fa335c6d10cd518e636886388d271a7c357463f8d3e18fa2fac6b50be919d636286748d1b1b0c34645db8d86176a33bc6c30ced168636a85a08d231b4c2d0468f8d9e1682220c68f08811a3634684408c331a4c22046178d2211020b9c61702e5185630c81728bcf18540b940078bce001a2f2c5e5000d177e2ef80068bb7176c00343bf885e0efa1e0c42f07810c9e21883269af310cc6bc45658536159267cc43319f10ace14c82b29aa30a6c6a84d5f857a357a697c4951a5d346e27f8d1a99f70a7c67d40b7853602da0f6c29f03d90d0e21b834287fb10cc1fe431385760c4a186c2bb06190c2e15d830a867b10dc19e433b886e0cea1a0c4370681091e14e824684970a74125424d853a09321c7c2bd071d363614d828285030a6c1404397857a0e5a1c8c2bd07210b8e15c82e287a310d41e84245853a0912124c29d04910b8615c82e085bb0ae416e42df85720b7a187c2bb061d0c4615d8310872b0af41ca42b185320ac2157c299055d10162198404880310cc20043ff88660ffa201c43308050b9615c82e49ae709bc6b94d57857a355a6c5c1a31a49342614e8d089b1302a401981c48c1b1af430641ef8382071c23681ee9b0f00741614d8590ce034a341c68b0d0518ee35e863a9b0706940544d818a120b0c32a86b0978f02bc6b14b1d978e2c726bfc1a3056935f60d382b49af7181c3584d79827a33e2172c03b08e60b926bbc08300fe00426bac447001a07126b9c29d0a5a03d41244d7197ae31840a48b968f9b35c43e687b704a621723e6c25d0f9935c63ee88c104ae21d21c9c2bd07252f1e1ce83a7178d35be14f807b19f535b609e80770321184e32686129ad7069409245658aca0a0a6b4c43507b5359e23484909acb12dc25a844e8f970a7407a82448d771af435d47b38f9635943da82550f653596130825b10b51f2e131825904be1f2a594cb6b163605245954b2396462ca40a6814f16112ca6594814916311236234848c96472c8c588814b16d1333e604839f199d358e00e80d110cf34ac161439389fe0e4a3e2c8670f8935860988158963b2f241cf8c36872703141c94b0b888e00340e3428585360a12463c17502fe0492314c6410c51219e463825d04a6219a463c87d04ae231a3f1cb33163a052458547d582fa062c09247c58faa1f1412887e29abf02ec1ca4d5d801a015a6adc43507bd356601781c69aaf10cc21a838e9aab11c423685bc841f06c41074d53857a02ec1c94d518aca0a12159c5d10565353e15e83928f9b1f3412887dc9a9b12942274d4b88ba009c243804f1a931a6c2f8c6890be1351e08d805c9a8b092c07a80fd00b9350e15c846705c1350623481c2850f0a6c1434d3f853615941434d3d8342029a0f8c29f03e134ee14c81a3055d34e6229848683c306bc03081e09a6f07b469ac4c3097e113a0f2c1af00c20792699c2f708a60b0a698cd31168602345c74d31811e02445874d2f835e018c0f246558d121952303c6890c0d34b613185089a57195c304c6410c1134a622184450ae133862398ce09a4f01ec0534d258ba20ad2691c5c5055134860d482b49a3f02ac2ff4d1d8abe17342de462f80c6078a055c6c30c5d0296055817901491db60fb82010ed9028e0d2807d01451436227850d0951346e0628396846f0a5411b45618bd619422afc5610abe113a15bc299056d346609483e6867f10dc043833e9a2f01ec0524d15853615b425a85bc8a2f10cc14d856f0b79058e28b859082c305840ba81629a270e9c05780d29a23118401482d09a1f04dc00845eb8d8a17aa686c5dd0c9d342e08280d08bc7178c357850a9a1314dc08082489a0f137426b85bc9a0b0e8405880d29a0713a405883788c0b1a7c3024d0181da148467fc1110a8233f6307868b0d7d33ee25d81f099f3158c2004cf7891633d62a28cf38a9e16f205bc56d050502d605b80b50321339e31786c30d59186e673861a867f131419f4cf1853e07ba677c437098a0d0a676c0f504d60492675c437067d1996310865f8d12197a32cc6c30cc917762ee865899d31964673c6c30d29339607b81908cf7178c33d469788ba0b3a2f0c5e10d2d18ce2f186328cb7178432d461d8d8a18720f5c29f03d5188e30e86c50c4518c6361861a8c4b18c435a862499c7117c24345f98d4e17e207fc0fb01fe004207cc0fd01f20042079c43300fa01e4008838508020ffc24f830e81e303cc0788010856b0a6415a4ce18076071a155c2910555337e0bb817f02bd326e1908319193533760bc818102bd336e2d585a302660a1266cccd51246335e1a983470f3133561a883491229334e01980370321) (ReplayFast.packedGroup 6 0x2cc504863513fe0c3c18883e90646283c34b83a30aee178c32e4635892a1f1469745e593d606c410886350cbe1794167806306460c3c4ff469d820a0a6c0578d63074e28e455c827d11c9082600b8e3b1c5a01bc2f6829f053a070c22181c10012115c222800b003e38f4035843b0b62060c5348a67146608a411581af13e629dc1d382c30c9e177416782d106460ef41878a6d092a018c34685db06e229c40efcd4f072e0ea4201406b80de10ec7168e3b0b560a742db829f0532093c0e081c31c7a007c22b806b14d2260400b81dd03be1af4082810b0d4e1f244f941df849e06240bd829d053214f43d989db14ed01ae2f6824f031205ec14e829912ee005c0ee8a1300d6077c02785f30d3a34e429e87b3024a08bc4f041df83ba005c0d8824f053616ac14e85b7053e0a64082810b04b6094c3538d39109e21a42aa8695041208bc2ed81df13d5284e14e885c80d7077400b81b1049e062414d817b053a0a64509804f0bd217cc34e8d390f66095409280df10d22014104806b0bb5284e0ee80170362093c14d85ab053a16dc14c81050216096c12986a71a7221a42aa8695041208bc2ed806113d525de4bb829b053225ec0ec8987054609f443449db845e04923e4c22f0aa917b617482f7131101be51b8e3b159238b44cd82eb004e005c0c6817b05322ad44ed8a5d0142018404587c9009a17b42fa806f0292284c1148a9505461d7a3e4c9db1c5a266c0458ab5053605ec0c181d71c7a2a5453a822904fa284c0ac81490e9d10ee2298455160e08ac51b845308aa2c1c71d8ac91c5a266c175801708762a544cd8189053605ec14e8299044a08bc53a8ab51426049413e810b015e1f5c3e4821104a218d42f88e449cab05340694e53888612a2728c51f1c9f11242544e4d99fa043a468c25111a1392e2c7851e9c9313ac34985089c8f0fa41c74bc7874e2f1a722c027009d390e045806100dd38f614d829d053e07040e1800b1c793906013810b009d37966f284869c7f110c1874e3d888a087266bccd7122a0d2c3c94e3b853a0a7c71cc47300760722165c45d059534b61e18a2780620b8a511c4f30a3d287e14d829d143b031427f821c9437126c2544971876a046c1f1482b86b602a2410c971104220ac51349e789d602bc4f3820f0c6a02ac30386ad1a5a03424f3c25704b226a60688d7b0a1120ae5118a1d13ce26a40bd8183053a0a640a482a302b2201440d825704b21ea4418882907b20afc4154821943a25c44f389a9053605ec0c18299043e289c0ac8a1f0292286c71c88209437289c14d829f143609f440181f3102125c650e8a270446287c1148a2305360a7414c82a312e238ec50d827d117a095c08d87d69c77289c1118a1f05360a644348e3984fa286a4b8c9a9031a05ec14c89710142022c0eb875e9c6f09f41084e3585e21174719c02705a138c6174845d1a7138be1e1846705c538b614e829f1c5700bc0e04e2986b61b3a713c44505c20e361c683d09b9b13f46e6457d8ab615f2712cd7719e1374603a8dd09c47069c1574e21827e15bc200413180ee01e4008412f826204bc70fc055002136666cc82ac9c3b14d41264e1b8a4a03bc11c4e0f835201ec7078cf0877f03b429083be9c330bac6344e1783520aba70ac2730baa0ada309c28d0c25384e2a0859b0999384607c8011042a0922707c5a7056938361d583d09c17096c07585230471382608083d09c0f04bc0ac40bf818602fc0c84e05870a109a701c37d07c138061a1835c9bff03940ac4dfd801201726fdc13302b137e614d8133032134960238d2482e71314043834081b7036c008409782e6025a6f8c4c51be137de2ac857c9beb35dc0f84df3857a0aec1ff4df1810e07c2340c13302b919be340866e8ce718543394def827206426f6c5a30b4e37ae2018de9830233aa309c1270ab6184c0a94de78302100a6f2c5e10881189e30386269a6f021c69b4dcf8536373a6f1c1810151378603b80a69bbf067c0af42ab8556054c30886489b83370c15a817502f237026eec5af19e1376e2eb8d209bb304bc09880109a4b03ac08845f9835234920b9c5f902e5375e23f80490bf937565cb83171725374e29785bc9ba312cc1924dcf8ad20a146e6c4f90b79372e0d18dc98bae0ad26e3c5a703e13716190831918d91b4603884af0da1370e2d185a7050e06046784dc199e236fe2d7828699cb10d46724dbd8bae13926ddc57d1b731a7c32140d781ae0042340c681078136a62e58da88abb061c09243e78aba0bf41f34db781f2092a6dac075064d36ce2b784049b6306940504daf81ea09226d6c1f900e20aac6cc80969b5712bc0fd8da99b3a369e6c884d08c2715f430986cc9b4b03d41254da3805e07126d0c4690389367e091805e8b2b12e403e84e51a320d0226ac47305c5056e0cf80e102b5133e26a8595099d36760cb8d9b8b960aaa6ccc5fb0c91365e03d8cf09b2b1a942694d93863e2e5a6c8c64b0d55363e307864885f70b1c17d4d6d8daa016a6a5c07b1a8b12ec6784d37898a33c2699c4b303d1348e2348d589a33119c24845fd813217f42694d138cf6194a3e2c6290c311db60d182b68dab00ac01681908da7069c15b46d1812e13442fec5fd0d551b3e25c834080af002402b46c988aa3602363c4bb03d903ce03b80f28d8b0a746a246c3853e)) (q (ReplayFast.packedGroup 6 0x193c33b80ab086a02bc6b1820f020a041c11c83df0c7a0eac3418a2d07820dda29dc233047629ac057820e8a17117422f89e905ee2b244ba445988ba117c4f48457086a10dc22c82f705ba25d4514812315c9116655e801d08ba117c4f4845b08b210e421e8457086a10dc6c0853b0a160b74514450b803a0b0c32986930a1636044ac8435085610dc17285750d2218ec4b1821f14d5258e00e82c30c9e02ac057820f1c16358a2bac437086a0b942ba8aa292b310d421b896305ca25624f4c45f08ba289421a8ae9137627a44ba8abd01921f5451680b11ab528b621a8437145a0b945624abd88ee0ee24f4c5a9086a16d423b89e9157a27a4571c43507c2146c1ee49e995d226ec22e8a81158a2b8c4f4839f1a0a02c422f8a25020a034430386b11a3608945184d1b887210f42f24ae382362b8a682c477003a0ee2574c45f08ba2ba4514818b0b6a092422b8d591a0a346c4f4845d08be28945748a6b015e10d44ba8d5b87ba10e41cc863495d3115c5744d1b831616d4124845d08be115c3ea8a811ab228a2682c477160f03241dc4ae9886a10dc16e4975886a10dc4c582e512e92b8e21a8ae3076e0f72571c4770b5210d42da8abc944b10d421b8a7f05ca2892545c6310bd1280e2f9866087730ee43e4461984fa18621dcca6d077119ce1da8ae2877319cc50183b90a060ed454543b98ce6280c18c83b915d12b3656686509607117c01281d5036d2bf62768235041d2b2621a812307c1280e18c8a0293d310d421b845f08ba27a417289fc8ce70c8456443258ce60c92572c02f00b928c621a843714620b945684ac986322b7a545c5a90b6a2a2c5644ae3886a046c1ee4acd8bc2120a167c02908c20b3a564c43507b92af62aa83e09523098c6804a8b823a15546b44a81886a10dc5234a6789ca12a22f1c5e30ca5277e53389de8773163c21983b9084129d60be8185086605642114a6794da0c6457149c788920e5a4e0c53907c126ee21a843314e126de21a83e0935b03444b5cd7b0a1522f61568d950c8d1f264ef89c714ce114c0c585a902fa16d43e48017003a25ac4d388bd023608bc11189c1056e155412486a68f93277c4db89c714ce114c53a89c10f920b0c32b86510c1217844d685390a7a27941178225134e26ec0578d6301a604140a68d5b076627623e4c5a90b6a0e6454089a715161f246ad4a8b9502269c1cc8435086608bc06c89e507220e744ea4a8187320e9c1cf89e513aa29ee2798d5694eb271c5338453117926de4e38a6708a626dc4e088bd845208ac10f89a713ca26ec00e83a709d602bc161864f0cae194c0558609117929c615e8d1a936f07644db4821890a20840264a6d886610dc534c49b0615299e21a843705ee0ba44b589cb148f00c416f49ad88a610d421b8e3113960b944d6845f090e0bdc16f803112d528e62b7813f050d1f5e147828d0fad28d66e28dd4834f069c13b82b689ab00ec26a4a33805206da509c1491a09283e2b183fc9413126c18749ff8ba616f24fdc121022e06424f9c421026a10a24f5c421085204d420249e187c614ac1ee49db88ba0bc401382ce935f11741788486933f19f430480d0930314dc704497780120c3a4b6c13b050122f634982110c9a0a3428542ab832e0aaa410c1fd036d1f1632586c08c33084431b86188f67192c156469d815e00740688d1f041d1a5e2338d2c8c6b042c31a45618546007c0e5829f0532158232ec65d043e26f232ec9af003e0a7c14c89c31366072c0f382a3109d18d617b8d628c2f0a3445e45ed873a14222f2c53d0a1115860f3884e887f0ba4523443b88ba1212104c4f31a9d079605880d083bf0bac17a8abc803f208414e829f1a82007a037c01705861584026406b89be0d9a00fc82100d601bc21d8e2d1c760a7414f81c1038638f400f80090016110c222845703be260c4c085ed045208ac4b6899f003a02bc1d38697020a358a0efc29f053a070c22181c10012115c222800b003e38f4035806f087638b471d85ed002e08242f2865d0d2e185c21f84ed0c6a29ec51a8a8b14f209f40ef86610c5207944de4635853e0a740e184430382002422b84450016007c71d822b159a28e455c8afd04fa077c330862903ca27820efc5b103060b3c1688323077a0c3c0ef461783620a7c14e81c3088607040048457003e38ec30b82c30c9e1774055868d0c6a08ac50b8a39157202bc71b463594f628d4167849506460c3c540461783620a7c14e81c30382115c222800b003e38ec1cc863514f628d44fa83a5073e2a445458d4f072a0fa41de8a8105a2125432f86168c6b0e640d8829f053a070c0e08457088a002c1158a1714722ae41d2839f04fa2c0c57e8635072a0fa457246978cba06c414e829909d61a5c13c85391b020e641d383a3073a27e45078a09072a0fa44ff89eb04fa18d234bc503046119760d88229045e29ec51a8a9914f213ac13e863515020c3c18883230d2e19842ee86370c9e084416180b307462a2c1f48a908bcb06c400b8e3b1c5a17b414f829d0386110c0e0800908ae007c0c4817b020a179453d8a35024a08bc54c8a7909d609f431a8a81061e0c8c34b86610be6013c0ed8a408bcb041471d8e2d0bda0a7c14e81c30382002400f8229045617944fd8bc7159917960d880170886115c34e89eb13f2285c13e84eb0bca) (q (ReplayFast.packedGroup 6 0x239a432c86511393bee43c8809051221b2751cb5f05ee3282745c86311323a8c44b4b3f9d162cfc1798b3c9d170bd47454ef99df22dac1798b669df30bdc17a8cb09da300741d386c889ff13fc7684ef785d63192779cc5105d62d0a755c3dd1d56108a731c5bb0b7216cc1ee84231de6398c2924eb59d6a0bcc1738c689d6b31941748c768f5b1eb475a4ef592160d4447b483d86a20d1c41e42ab824e0aaa779c17f07ba108c1f683d09de30bcc7474eef817e0e42776c19b0fd13bae66a892282d716ec2dc816a98030e746004ee9858e3142773c5af0b4e08ac2c845138b5e16cc2894ee58b960ab2771c3d107c113462e584d08c8316bc2d386409dc30afc49c4bb385d62eca75ec5a70b6632b628c855491e70c7418a8cac8f5b066c0cb87ac904b23cc145828f104923ce4798289108d0e061f1838107c123d605d8500909304e475e482790920a2c14788269093212414488f487070e0c2144edf863232623c7c7510f1d3b760bf818700d203c224ec49d06560c2a309c06d0c253b6e5d1808b16bd3b6601481b88efb03940b047519daa1d44146877c9daf105c4874ed585160a3c3a74ed3892e12a273fce7f00213b4606283949d9f03740ac45258b5e16cc2924ecd818a2602765c21312d939fe2dd85b9017a39fa764c5c90551238641688e1051a243a763c3ab08013b1605d80e69d8716bc2d384191d8314742c848238516208a75ecebd08093afe03e833c9d7b100c1c284289c7701e401e43878b5e16cc1c38e3a9d7725641ae4eb988d60b7272ec1771cb9346e1ae80a50b6601f419780a102ee0f4468d8eb7857a18f2753c1771d4d3ad63f0819310593ab647b8ead12453ace24e830e9d632dec65fc2eb197d3abe03e835c9d5b07ec4564e61884e0eea01ac03505c11a1673086848f8b03c43e280109d570e241e84de382ea378a754c8ff068e23da752c00f01cd3a761d983a916d93a560bb8ea49c7714442804e2984b638a268dcd1b07a1086e10d8e3a8a27144c280446388c6123a3e2c0d9024910561358e94821f065c14786890f8a3a72065c0cb03360a3c20a86890c8a19243068611021d190628e864081fb092412380fd03893a9e0c380a89d4b061c0534ea386a238a20a8c13304260a12087c151021d3a86231848a8c7b130431e4e9f84360a1274ec5c10a0a14fa6a8c1331aa13a6e2d785b306fe14542804e99857a13fc2274e9784d636ba74ac2171b5d346e1bf83e28cdf346c4274525880a05fc1e840ef80ea03bc16385250cdd3a4e1d484049b470f846d183e29d230c0c3464e8f99420ba464a4da386fa26026c4cda31b113936726853e9d1b12e41af4e8b85ee3112744c10104993a1e20283a908513a160138e3514060132714c47b1c513a0e58b82f7177919be33783268c83107c2c842fb869a171c23d84cd0c820bea740c2131aa1177e02685eb0bbd0f06163852107811a8e2e386a29a930d744ba443b804e352421d40b5816a040a73fc0c10321380e70183e29cfb04fc09b839499fb044467e853e9cf7183c0884e798202092a320c6410d5128ce2308a329cef0eec1ed4e7596be0bac64a4e7384e6396a738c197051e1a22737c35d014905ae05f839482a305ac0a84e6d8c3600ec2628a6a9cd70ef41f04e6987c60f841d483d090cb21ec12a88649847308c5b181cf1661308e0ed81cd18452c0e01683d08c3700ec0e2448588be2c0c30d848485c700e41e582e293d327a46054623805e00b412641b78c4606da733c03b05c1399631d8e1a9cc70f1c0c84e618c960aa272fc2c7078139760c380a09a9335240264e5b83520ada1cbc0bf072d39664ac807b098d395e1d983e29c8300c46a14e3d898a0d7271dc133050938a62e38e289c6f0cbc1ae4e298a461a8e26685410d761a8a713c07b03d5382e2a984929c1305d40c080a09517005c17b802516062a2c0264def834205626eac4eb0d91371601882e09b5b13ac05782109b5706840504d95815e142a410c0250c9e195c32886310be6178441040f3830203ca31ac4530c691b460fe86d08bcb11442f24d25833234926c3c5cb1b5536060ce8dac9427118c53d445b88a6116a00cc01914250f9e09683e69af7175c15b46918a6e1a421c6c52f071918be0d7862e9ab701f47144d1b988a079c6194d0b82ea06040534d0587d20c42660c0311a8d32f623184650b7908de2918236997704d42004b6d8b6616bc2808d6495d3111c2454abd80720b7a551c00b01f6389a53dc497089d29ae23582e0946300d40c84a2d86a60d443d04a29834201e40c849e987460e9c603497593d225d2512c26d038527a617a89e89443288417482e71999288666082f3197927a617b82eb197525d64ba8b7705d22db24bac2f305ce2dc24b1c2f705d630a24acc43700fa0642348c3ab1c1118f625e844e8aeb019c1f883108a77069435a8e1f086637ba0d3c5d5034d142e275820e88b70ba46c344598406026221cc0151c8108e627480b108a600741cf85090d6201743038d0a820f117422f8abd020e0e641d3839f146229ec5164107957a117422f89e9049e116c21c843d086a10dc22c8a310a9a142c11c82e5150225d40838221144108e655e801d087227a422e845f08b228c42a6850b0586193c055824f08b610f422b8a290a7635644ba8107044229aa083c01d0586) (ReplayFast.packedGroup 6 0xa9e06f816083d312cc6e882a703d139fe07a81249cb331d41d28bd49c7b11142454dd5888a00d2594cb2919060e9c5eb4da780b600ac01883409a3700c402d4c7d85ee2d3a447c89108f6223a21fc43f14b931a663e839f17b1314e63d839f17ad2f4e0bc81811d9e04c2514c49f061518b6138876c854f198c31640d58b96369c15340cf8ba61392001c0d50006033a470c467091d202e3ff880b03f6201243fc28b100520964f98def08511f0e0a5814f17a51c6615c8c688c83097412887d28c33201443f828d10d1131e41288e08693131c38c4239924e23dc147883482d7072c0ec8c26825f069406f812f02b1028e0b585b31e0e028c5148dd51b4a06942dd85b90692027408a81910236015473f8345094a129c71b8f1106ba0cac2608c5304721c640e581d9171a0c6461642399c6e3af475585b3146a163c1188e9919aa190463782390e2618643e14c6f97320c6463747c39df61f0a629c349094e0d74195816b0b663c1c0518a291baa369402a8e7f1c6e3af478884ab18a63c542638e8a98a73ab45c7831918a528a61a484a71c790d2678380a3094a129c0b58e371d7a01540d28f110b5e16cc08a8d0b1cb2346c514828708d6092c1a44e8f9d1e3bc41738c9686930694053807d00f6346c1a48ee11dce1c6478ec1cb03b230ca73cc4d71d4136d62598db4954714bc55144158a62105210dc5690435186e29b8e78871b11cc30d40fb81f60e32192c4310649375e1ab8dd686933c747568c550692313a78ec92f1d1d3c1e71b816b01463af47834f1598b60ba46284f078b5e169c2d98eff07c60f842c883a91deb0174581c03116053b9e75583471d5221bc4454ee18b663ad468d8da51d5539662dd8d0b1cb2029a11cc1d3090208e2761ceb51d573c84466c8cd04b2097c4604e6d88da39b2466c8cd04a223ea73fc32f14d538de26b846298d311ac2274c4186420c745d14a7b801601720b5c4a702d528a62dd85b91bde28a46a348e78bf209e21a4cef506920a2447347b3806229aa30cc13b1cfd0e1e6af841d1d8905ae11580a30246093c10f82291dce01742d78d8d014600bc713802d006201e4005800d0bf237f423185bb0b7212ac0b586411d860ea40a085130daa18f404f8a7b1d5a24bc26387b282d716bc6c68e27014617e46fe8463092e12ac2d983dd07a2341471b81a1083a34f40b5834509ce0e1c3d984c70c3211fc7704619990a2f646318c41183231a46378c4b035e118424a8455015e18623d9c7190f650e1e75683869c6f17e423184ab1c6e3afc53d8ead125e131c7924e6386a2225a71bc0a3013a027c71b835d0656398a6c7c2e705e632aa497c351068e24ba152c1111b1e0a9271dc46b066637126eac02f1e0d227e18b8bb4907b103449b4349907a0d2240ac89f114e0a2440a4cd199a20e7c6054d1b9a4e3c1a68bc01b1ba92ca61d283a317b522ce0f98201116529ee75a8eeb070d08e660c8c1b178608e460b40a38146289626c80a491b3097c3fe48d784aa217a41bc1971d4d20ce10f824c869320cc1a48836913b2274437c25104be2362051c0a3034a16ec78947e380f602821c3c92311ee3bb475340a388c616bc2d385b31dfe16440518ebd014a397471b8e68814716bc2d38eff0b22118c1c385f9049e028c13680a5068a0d7426284c10e6221bc32083a9076a1f8c3848a7b043e144a3f1c7ad09561f8c75388f70fc220b423f804b16511f8e49188b711ae1fec42281b500961f8a437ceff014a0d74260807d098a38dc2d785a70b2217e42d9886f0e1239746d58eab14f521be2fc886f11ee240615f890090df029412785bb10de38dc1a284630bf212ac3d68ea71c32248a437c1a11e25028e2d785a71dfe164424b85f907c621bc15c846b1cda38dc68b80a28e6311b40e14565918a095c3f044c78e6207cc10088b68147028c26343878b763c7423183871d7a0f8468d80a4870f38242dd8f1302f202941ae832b00d2130426282291bde38dc1a2821f0aca397477385f9095616cc7348f15144a1c2471d863d00220e1c7554f258e323c52791c85905122002790c875110e095442e4f1f90ea221c13087b69e3b0694789c0a51c12397475d47198e3221e2753cf131dc91ece43c88970f8213442e5819b0f661aaa051cea70b6613040518279049a085c2274f159df63c5238fc71f10f53c6e5a18c5b03aa303a78cc46b065e131a6cdcf131b3536a617b8b0e913b243412c88c48f8712ac2d98da90f85219643c886304aa22623e1c89d10f621941308da50f853c5e62d82f716853c566d4889696272c4c1748b1a927b120423f893c9e2736442684d799af228226d4c8091b5221e2788c1a905652a2e0f38a8a9e1f214c43b81fb111d3c360588455073a358a5f2cbeb073a2f92785c0b1073e358a784c39d0d913c1e23681c49e0b005c3644f03875a3b12545c1d5151532961d3839f19493bde77b82f505ce2d1a77bcef716953bfe28e8efe90df0ea47814731921607dc454471f90de0a244054719912e07ec42a47098e121c7c39881f70e311c7e10081f30e3d1c2638a870503f61c22781c27913020f82780cf0116960bdc63b4f0185e60bd45a84eff8a320f8a77ec3d107b902a67538de30152256401a4e199c322d441748b469c330bdc70c4cd587c60f6c07b83d085570a2415548e799aa)))) (q (q (ReplayFast.packedGroup 6 0xd443fc437b8f7e098c12d8860845b13cc27a84e7085a10bc00f896512ba255c059837b045a19f44af863715f925ae27984f5085a10ac07b89551dc20a7400f895d12ae235411a811d12bd1f4605484f308561f4407b89551dc20e7c4b247d187320f8a3dfc24f1a121f4412c87be8cf310b41a28ceb09722484216842486b30aec1ac430583020cd420241e59b760aa2054c34503ca10c421680a9125a2484182867599d60e2603e8678860b02a4216843112d624b209ec18707a102a64ff81e5027a379c15e80a9071219d2054c1e513fe04f46f384b9098216ec1828399085e0d141e18d2d07ba247c4a083570f3a06940544de7885e0d14675833b00fa0f0c6d9c79d06a6247a09ecdb313fe07941a28de70a4a0ae467f89ff03ca36cc6f383450a4a0b5c15c85af0273101409e81390021379e1a2842f128a247c2b1840503020d4467584b9128136ce79d89fe9b070cec19e85af1bcd0ff61fe83ff0b5e37a2689c13f1b6527fe18283c788620afc48a430583ca10c42178f45078e0c14495892912660df420c8a0e860b27fc1e381e51a260f4c1824d13868a24643a08cff0972360a182c34503ca0f1c7a181e5060a10ac2d385af0b7612e474c8d12878f0c14216842f078e24fa7a2c305085a27fc7a283c7926e24841ea83d30fee25241e388949e8b27fc18284311e76245449483d507a61fbc49883c711153cee1a281e513fe3cec7a1c33b057233fa79dc5731e6f12e47694ec589723d126c1c35112710e261c4863c93ff10bc1a281e5086224ac48f89ff19d601f41a9879c93ff10bc218892b097227fa689c31515c133fe19d8ceb07860b540c08cf308091496292833a99e7159c2b5844e941712e467541e5863a079418f89d6932b0b9c56543c780960f1a4a9c07d06810f1e1318cfe83cb0f1c0f28675886210bc495891f06a20d4c4a08d5b0f3907961e382bb060a10c4215842f0cea0fa41f783f1132a24ac48f833506660d4c3ce895319e62bec0f289ff86a225020f2c42b03ca149c4ff41e5860a3cdc1f081e5141533ce23382e3032206941f0852719e5282e217891f06a61e74215834505ea26746838d830a8a0f824a9c3051e6e16ac4b38a271e76005c4a949678856119c23789670b792656221830705b919d61e3867492d712e4490842586a2251a1e3c96b093610941e3891780ce0c42212c96b05763cdc218842d08560d140bb817902f624b448b895506820f2416a892105ea344c49b83a7073a2654505811b02ae1092689c96b085a05e4218892d068a05dc48b895506820b541e984911d8933fe2ce816902de165c67f4425884a34741f149558b660ccc1e8491792d610c4216892d02f20d141e183a9068212e44a3842306aa06843cf43c792d6126c185891707860d141e3818d0b760d021e3c917078e126c215819100ca341248bc96b09363cdc216842b1a260ed41858f49073a0c7c48b895505ce27241e5c3cb066a0642689cf3712d6126c18880651e920c7c22a842b134a255400e81911a260f2c17389c89e830bd44ce4f3b88aa25944a982f51a2525ae24d83ef05763d1c1da841909523b144b5895708563d024b5cec51e6e3d1c1e9896b08aa0074689831f05ce34644e44ec5860a0c7c4ee496b9e8e0f4c1ea8f4307de0fa424d82bb060a0d1457d8ec51e76122c750846712d53cee15d896509ba3cea7a3cf3707d23d1c1ce8f49863e274a7a3c305063e25544ee82bb09360fbc762842b1a0e3d1649c835112313d0e79b830509360fbc1f482bb086210ac18f89dd12aa274c762839d1a0e12a420c89289e83341c762c4651d8925ae4b58e689e7712e42158cbd0b7a3b16297844e8cf30d4c3cf4675885a10bc49f438f87860ea41f48d0508920e3a1acc49b089d0c161798f37063e0c7418a83050936114421889d71d8a274c1ce8d1306e6005c00e867912d2269432d8675136a0b2c26589c906b200c408d808900b13b161f48d05001e0194033895508560ea479d8391074e0f1c4d2819102323b12182c31f1399018e218842d00c612541824f3f89d20dcc33b86ad0bc93cf6018805c806b0cd401a4f3b885a245a79cc3b11abd344e1ce82c31a260dce216842f09d20dca0f2c42f09d210b41ce83730cfa1824082811b142a00740f24ec582ae3b1279bc31f13c50b2e218842f05953cd61eb805c86eb10b421780b106e93cce276820e9e63174415841e184fa079c0f04f2f802601320f4c07503d13cb6017805a9e57128c2274a91833201145484f2981ee14ec6c14f2580763c92793c489089d334e29585548393334c0e44f2588e60b823f6c797008a1fb2790c443092109060e382410b791eae40380450f551f6643580450fb134060cc80451a0113de27d84f70b793c1e29785bd09f60f42778ca0900fe33c26a1cd4308ce00d401d8cfa9dcf154c68c4ee189e213bc2de4d99928a0a2c4774d3380ea34ca293c5290a4e113a542c5d504e61db2137c26f1b4925ae0c383408133067402281ff1b320262447c5d51cb5215e13982b089a70c241a140538b36134a028ca85063e26f2000c05300020142427c4550c9a13ac4b54767909e215c3b381f910f5220644788809d7b11bc2de4e99997a122a427c84f040a07ec3ac484f909e07f43af4e8b89aa07c42628eb89ba300446bb802f03e127a666883a713d1) (q (ReplayFast.packedGroup 6 0x19d61f78a288c63071c6a0803319e1185627983e9072909be296826e8c23065403686d08b57094c0fd8ea68b3b137c2544599886a374a2bdc445092115e66e6821c82cf13a405889a8813730f4623827d189d025604a81670135014e2e386450c8e1aec35280530a8115be14a80eb0c290a160bf82848a7f14c410b824c897b12f43f985258baa215a25ec53907c5121e2eb82b088bf15a474f442b83523852212c5d71cb5100613482ae80df114c17b806e87fb32945f243f189fe26021e5c0b31e650f1e24d8310841f07cc10740b5816a06421c4c31f06322b4a1bdc5ad07a10de61bc8ba3062a2e821bcc31f1dbd0cde22584a8866714b412443059bb2056216bc149102108862a58490843709ac6d240ef896603ba107c251036a303a0dcc7c316fa05345c8400588be08d40e984870d2a18c405581b9000a083a0f1c1e314da2b7a0f1c31913b1035e21a843701ad06de274837882df06dc0f1415d871a021c79241538342057a09ecd6509c9043e5e98d3c81af119c16e40a9821e10bc21880d7125602a4281859d02d205bc2cb8345122a3c941e1813d07660f541e987ef1262054c199803f19fa093c12d861b119d054e218842d125a3c9448a873b1c82119c679848b0802378c6a18799115e011c4bc897303ce25f20a8c54b1a3104f606b8431078e24a2087c43101ae043c217892b07aa24a406b83c6821f035c2188915085e24ac05485030b3a05a40b785970fde043c49883e30d220bd41bd88ce821f035c21889150152152c3df40d78152035c09e810f0b4e168c1a2815107560ecc0ae8e21080232ec15d83070302162425481530fa2113a0a9c0d70bae131c2178841044225120a8c0a901ae152408781510b9e147a0a8c0a901ae152408781510b16147a0a8c13d01ae02a41a28ded0b12286a09ec42d027a05440a9890904be22520a9c42d02a624820a8c42d02a224820a9c0d7085a175c2124151827a054c06b80a90a061664216816f0b2e10942e785d71296054448441538152140c2ce85970a7d05462d186b70d7218e434f8579051e0a2c42188f119b60544103823711a904f606b80a9085a15244a4410f821e10b41a280d70b4a169c05484f3085e24fc09e8921089216ac215835306a21e7c4a3807d0ba633ac18880670796069410d83e2821f035c2d180a909e6054c65d84010436060422485ab0a92162425485d7089a16741a283db07c6105479482d706a6246441a89271196249408788f685af16743cd87a30f4a1d543bc810f0f11086e28a80a882a702a41d980d70152162c2cc81690b2e10bc0a984290ff2251449a85030ba6175c4a189070436366425e86cd0c963b2413082550fea1054469415d86760c14675415381ae02a427985a70b4616942158345027a0c1467583f10b1616ac2a48153085104f609e834082a70f2c0cf83e281af02a40ae80d7085a05b4054815d076602a40a980d71d8a13bc27a842b1dc2145c4ad895d11da09f44b0415382a60d1419b83890c7a33fc183844f0a660b5c3e84389857a0aec15c8524866f057406b80a9085a05b61d9893682bb054c06b80a9085a057449b833702da0b5428a835882db10b406b815d126e02a428a815d085a1d141a2863d02da0d0219bc15d085a035c49b80a90a2a057421687450c7a05742168921068a19d20b6c389124105760a9834502ba0ff41e18d8282bb054c0ae8181066e0b5c2d683c508010576183815301520d143e8815d09e219e20aec42b0152054c0ae83450fa20c1c33c415d89e610040bf818312aa3b820a9c0d7015210b42178345127e1d0c49a815302ba251428885630c7a37ac183844f02da0d044b382f3123d05b621780d7126a02a40ae8945085a24fc0a9856303023b1a0aec15301ae10bc49a842d127e05b4420813501ca057421781a11b6505b60548153085e10b449f816d0443105c559415381ae10bc49a842d127e02a420c841b128a21040a9816d851e0a3448388ef027e15bc14282210561054e05480d7085e24d4216893f0832106c4208945080e140c2cc816d02d2165c2bd86cb0c220c7c0a9410f84aa043a3fcc7f91281218609f856f0509035e06b842f057e247a3fcc351123d12f6208857a845b119c51340d7885a08b4490822d01ae10b41c4433d8c362352199c2f31e8108b6116834501ae0b5c199833b060e0aec299818d085602a4770844e86731e4c1aa8922866716b41e7830485af06340c3842b068a16f416b82b905aa33ca16bc3d107ea0cea116c5b301ae061c19c83d1015213cc75b40d7845a0d143e882d701ae0cf425e834085af0d143e8839901520f8c07b80d7067a0d044aa813989e60d6206bc22d01ae158c15c83c307920b5c3fc833302711fe62b180a9085616f42c7818308010dee12d8cfc81af08b41a287d101520dec18380d70a96299c25ec307057602a425c850c81af02a41cc83e301ae12e472840d7845a0dec18482bb073202a4215834506820f0c16b851f09e23b840c1896508020e7c21480d712ad0dee1a28f3719d508b61a287d1045a0dec675833d097a0ae422747d189820b541a047bf85e6265233cc2bb089d0dee116834506f60d0416a835886f70aec31e422d815219e4287842d1292165c0b78169085a1674054892109e613d4281842b0fa225ac1168ee109720ccc4c0837b1c9a) (ReplayFast.packedGroup 6 0x1d242e086f30326050c15e82bb082e0a842138d130e5a0cdc6ed86130dcd0a8615081270e3a0aec46586e7146a07d43894637850236340ba85a3056d084627682108c4b0d741b3861180fa0d0a14bc291052e049c38e44ad895a12bc2fec73b098a1c722fbc6ff0e5a067c06f8dfa8bdb0ae46ad806d0dcd0d561aa86108b8706142de45bf88aa13ac1e586370d6617b2123c52d048d0846059827d04221894697457d84a21c5a2b7c133050111666e5872e889b175415844018e220b1c38642858426091c12285ad05090d3e2308ed885270bac5d8424185720aec19d41a387ba27841e84127824e383c39741278e5e049c12081a31b961bfa0d1c1a30dce131414984010dfa1c0c38085c3069e1bda200c6e7150a0414119800d088e0ae415e8d3b1afe259412785a5038e21241e889608527100422c86f2834717440d182b48483049c39786e7052611342e8824104d2068c15b444d85720af42b7898104d222bc3a384c50afa16fc37e87390e1a2a14226873e8b7f15f41a78d3b0ded0d3e0cc8045069d15f62df85c30eda1c0a1a7c20300e612b46eb834f0df62a143a441a383461bfa2b7c199098a1be4391872b03462a1439485c10e0e01141a78dc90e4d0d3e039834f095a080c23e85fc85271cbc09382930df21bbc22cc2711a750a4e39781270526100631386e88527100439742419b161be2093c72f04821b9c4b389790ade1d2c08284c50afa0a340938723115e3574386873d008a080c5a241278afa049c1498195086201cc3928973115e179c38987470bee01141a784588afb3704396456f92f23704373874b0e5a101c262873b051a049c1198195001a111c21880730ade1b340e3857d0d8e170c3a349798c4e1bca4b3c72f0ba23cc415a817912ce33ec1348b0a92cf1cbc4b3824092e70ae415e80eb01da25ae39289810e85259e2e882b502ea1b9c26282bb057a0d8c4ad806d176a2e542c3840512ce1cf4101870c92cf0bf43a2440183461002120c2410dcd257e0d386d884831cbc1208d8b12bd25963a485c70e8d258638987490e8e1bcc3a1847d1a01257e6e583368567068c159424184821cba4aec5a30569113623e8a908483131415d8241094e0d8c4ad86ff00da2ed418b8bba88970aec15e8a0e84830cdc2eb84bb1b820a7c226800d0896111c6e4848702ea05e40be8df319f615c4120495b86961cea4abc0e50775251e146857c898b131415c82bb010e0d0a48ac91503fe07cc36e49158db607e43824909994e0bdc5b048f385720aec25c8342867712e419d48f1857e1d02467c1351be5232e6ed85f9066d22d60438cee915f09a42434867833e37e23d9c15d19e107863d981e08f7f28b444147b38062346c03d87b31be229ac0f847b39a6e3c923bac5bd07ea19b2343c58d0b0e16f2338c26d0665078601881e100b519b627b83948cc721d40fc88508b433464272455b90aa07e443c44b390ce225a0f0c03103c201721f3c21304990b1609d806883c30784313834883c30b140f0835b148e11bc1f38875057e0f5443b446f8bae35f21f3c03103c20d6c170846f148e1ecc4788a810572027427084a707ce007c0e5890887cf03dc0d285bd19ca14ec69488cf1a1d07860d281e100fa029a0f0c8f1058a0e343d98dbd024621e475481e103b21efa162c7750522069447888cb150200c416282b911e61ecc2728345013a0d6c52382e101ee110c2378815115e215444c888b094e17242188db50966226c33686630d0e0f9c44a85170a7621b414e855b0b42218a1f3c2fd081615641f3867110da37e440448af81ee06940f988b9115e129c12f84811212339429d8dd9061622d4213881705fa10346634909803e073c0918a9491e70a841a4477585421dd41a448a780fa0d6c053477582461dd240ac8ad03e6220a3bac5a3057206941c684e1014e04c447985cf006201f417084430f861dd42d286c500620694053807d05c2110c3e18a4715463a5468582a111e2232c1c68d4707aa0f0c28f80c70432242445381f3102a1fca484c37905423aac481c2bf111923ce0d284e1014e0ae40988d0b1d9d23c668c88cb919600c402e81a71d5a23c41ec82bf0f0d23c646581a71d5a0afc1ec8f0e91db11bc2958a2691ab0fac2b848cb91960d6c45548cf99ca16f409d8d28919700c446585d30f6613942338f35144d232e0188349034e0172459c3f5077522ae0188f35148d229e4f481cf16391ece25c87b290cf1d940fe885490af125c24c85bc909305dc0c38dc705691fe669a8cf08fe723cc657832117551f7e6f88eb303d912fe25f8d968fa313cc1ca462784e2388a0f0cbbd186632c462281cb194208a4115821f17fa3334646814903c2189c32647879166229c0fb8902827b174c09e47718ee207d40f987868ee3229c0ff87708f17381421447759092109a224c4490d851a2e345878b0ee91efe3df81cf18420c7c5c3478b83ea07cc3c547758eea07fc45547c380fa01dc18747bf99420c7c5d347a3839e30823cfc75f04aa1d6a25ec4bd0fbd1e662d285b309c91de61c68ce11a6e342417246d18b1e12a2365c07b03e11ae603e84b906b633aa2d0c5230b41001627580048c2b219c00145db8a6e3a221b8c0270bba176c1b88e34875f0ebc30a46b78766150c1ed469189b6118a24fc49f07de0c4233cc3291e49))) (q (ReplayFast.packedGroup 6 0x16c36e82bb036a154c59a82e916710b4604c85d3001a0ae472d827700ba0b42180c2bb05a3154c70c42bb80b22d0a0cec735001a022402d871301320ae40ce85531c3202640ff82730e5d0676020800d0112016c021844700b20ae45ad82e916c6137c247404380b2026415c89750aa606745ad40418e26010439a80490dcd0106020819905a2010c13a80988087003422381c7057200fc02c80430576073477942778ba609dc72d42d1807e00340cc8447038e0ae439b848f12c6073470c404183320cdc02083c100860bac2ac84df06d90aee02c82b905d6307a021c0990ba6396c397800d088e071c6b7870b0e42083c38d4041866e00340cc8447038e026415c854d0aa6116439b870b0de21c846b7804300821c6c0da82bb1852076c60942bb8e6e35bc38d82b91ab61ccc0cc8721036a1b5c15d81990e4206d404c8539057a1154168857d18690b460da8059013214e422e848303b61a5469985dd0c56399416842bb813214e415d82bd185e30dc61d82ff0602117422984830d2a0dc434644598132154c0068199088e071c15c82f508b2356c6b78963098a1c34383870501de1c441e982bf0e1d131602586ed036a1bba22cc6f500961c520ccc09904da066219bc3370dd6148437844018576131435c8914866f0cdc37080450e150cde02580470db506660cc833707831c5437a8059001a111c15c873700ba123c025844a866f0cdc0cc809905720af44c083c108b20d446ba84c50801148602486d888b3061c47982b9057a2604200cd5d00b20ae42f384590dd61b6c38584010a41116602c82b903fe1b9436c86e308b21b822f3cd5d00b20ae47798b430dc21c2c02286f08783066415c82bd1302003402e83dd0132174c29680a50a360f022eac1f30e39116602584588afb13a4784455980b20ae417a8c948a43011c5ad4459858e2d6a225cb5b05d22d8a1b6c059057208de17582f7192d06761738b5e83331cd404c83d911e101c6373819d00e2375c3894059813201641ec819880b308dc39a800d088e0ae402e8059091e386202cc2b90e6a003402e82371dee026402c836d0dd60944377852d05720af44c083dd0a36093c2e983c189be15521b6c0990e5e175402c824f1cb6257c04c872f034e049c3978d75049e02642ea8e5b001a1cd402d80590dda1bac02480990baa08dc02c824f056e2cbc0bb81b506a21bba11bc24f046e0cde22c872e846f08dc3738713066e35d404c805906da09bc0f9857c86db1bac0f986ec866f0164379824f066e02646cb8e270b66169c5858555044a35ca19bc4471a96123a02cc059049e0cdc1b6872e869b0ae415d8345069a3afc39d42b199a60f72120c5cd1959016622580590e5e097436d80470e15016604c80590a9e093c1584059849e026402c844d0e5d01661e0800d020a016415c825d122a0902225c3c1001a041402c84470572112c24785210e5e1c2412e82408a43093c22cc44d0131112e12780990ba6112c158872e88970f046ba800d020a0164127809905720af4129825d122a1c1c3858b4713020d44200818711e50f061b6812686df16bc2c8436d84ba1c4a1a8c52d04950cde447809885f717dc37942c199362e9214bc39d18ad090670c870a846f07fc3894207840a080436d4099813206663a082bf0e69065667489ae825b2dbc1748b7a813302643a4412981461b2a04cc2c101320ae415e85210e8626041ea87250de6096c09484a712ca1d1c0ca86ff025a183c35f854108f61cd2096c3d50de6064c15c82bd13021c940758099022200fc051873515d20a846a4412987aa1bcc15c82bd13021c9412d80eb04821d1437381990252182c692873482531b9c038842d052e18e42f38129046e04b41038d510e590b0616084a701310b0617d82c106cd0bee160800d05721cd4574805b12e90b0639a8099048239ac3a281050ae60e6415c82bb057a147407180a305421cec16382fd196a32dc5f8836d06de007416089ac85430ae415d861082531bfc14b86e7025201c42f342418832112a0cac41f057a14744ab416583421f8a04cc16501320f543a1874b01c61cd437f87490b82111c3898491090209043a384ad032a1b9c150803f066e0bec39d43378576131438e81f718dd0a860d284ad0902148415c8975068a33b439282590d450656256819500e2080c6eb42418e6a1c4c24086ff057209044ba834505421b9c0248b71058e1cec2f68b1a85430aec0d286b919da1cec3928b0b01de35bc38e42418e6a1c4c240800d05720aec091805b0d721cec1638c9704be109439741658e9202643a582410e8a156421685210b820a5c0b28747095a1a3c39a86a108f60d44266416582ca1cbc2eb862c82cb14843a585c105760f543a1873505421c4c24085410d7e1b04341864b066e05940ce83c10dce1ae439d433782861a2414585f68543097c38942418836233a04cc2a10dfe03943a483370e8e1bfc22c86f3001a02646f7805d1c11026637f85fd0e9617043738071048202643894241868a09044ad461380961c4a2fec24f04c21cbc291c5d70ed9148615c82bd0a42148c4b543378e921cd425686f305720af41a88e2907c2260439242a185421d2a038c07300e217f2150c2a10e5e0a3c2e28197082e1bcc3a482610552190c34f8337128e1cb219bc2bb057a344c6fb87448543) (q (ReplayFast.packedGroup 6 0x10d408383dd07320ed41d485a9141a286427489a700361b222d4c0d3031616a40be85b50dae3b4427486cd151d1b5e069818b0b5205f42da8a9d0d9b0adc3e6867395ca092a083c24f0a72034c01f843507ba154c1cc89df0772041c229801d058619442f08d39090609cc3f488f71dda172c10082ad0c92247c0768e7a8b7306d40f442c781a61a3c33981e2830b111424740d788aa2f1a069c18501a60b1c2dc86e9130a2a7434781e30b5210d42da83a9076a0f8454789f70a72155427480d71da20bac53f42c78b720e640c280d30d1e078c2d485b50d9a0ea41da86d70dca155406b82c703ae299429c86d9141a27f427482eb0d911b6629c81d708aa18f452c42c7830a16d406985a90dca155406b85b90a721b6434781e3076a1b5c1d486e9073210d421b87bd0f721edc36f82c713fa2b1422a81668ddb11546b146d98b721a3c0f183b50dae0ea436686e907320614069843502161b641dc8a0d01ae13a437689fc8d9b061406985a90b6a1b342aa86e58dd226da366c6e9086a0f840c289a30d1e078c2dc83a9132e13a406b898b076a1b5c1cc85390dca1b3434fc4df0d3d1bb617589c10d911bae27582351b2a339c2f246e98b72034c34781e3076a1f522dcc68f03c610d421986e90b720f72374c0d3031610d40be812507b916e606f8422830b061435c89de831f097c413418581a611dc583817d0316049457140d3830a0ee44ef82290d1e078c219843714d21b5c3e4818f07320ea42dc86af0cae18240698319154d034e21b843314d2052406980b106322b6a2dcc3191319063e114868f14ea078a0c2c17d045206140ac8553043e08ac0c785a9056a028406b89b7020a16e44f8897f14ca28fc525845505d62f1a2dcc68f03c616e40c7843319e2035425384268dcf1e1476a87968dcb1b244d146e3839e0bdc41086ae8dc30ecc21046df93460bac56846b98d1e078c1d986b88db32a7436c8a188dbb00bc6b383d900b91b6e12d82591c891b6608589a28daf007400b896e8627271c18946cd85ce0bac4c946c3803a1852360c123086a154c1f046838d0620e235fc25f11a11ae62a58d688d67139c27484eb1aae29ca351c1fb1b351a86004805a8d1f29b418b868e8d3f10dc1ae468f8642273a344c3ef11651a0e41188288cff1f5c3d3828b0f5119ae0918f148ccb09cc788465f8a1e113a321c1f903fe21520cace3503ba065231ec10b02cd0dde058839f06ed03ae07582a4807300e4518463b8ba23b0231cc19f118e0562319c085002118b609a841d1bbd18ae1c6833f1e4918862348467007b00f4008461f91fe22a446280ef120d18762d985a70aa911ae234848e85a711ac75e413d88c200a40f382d30cca28ca006c00d0279184e00687f88c2300346fa4449801a1122307c00d19e50c1600683048c1b00346e845fd801a2f4a293c00d0a4d17de0068db68be3003479345ed801a3caa097c00d025d179e0068edc8bab00343e245c3801a18f22c9c00d1d3914ee006853a8b0300345b6457f801a284a2bec00d1c3d15b60068e2482630034098455f801a384206dc00d01b515660068d348a5700346b24521801a1b0a286c00d1a99142e0068d1c898b003428644b1801a157a07cc00d01f103c600680f081e7003407940ff801a03fa008c00d0021113e006844e82130a3c7388db9021112b623e8052854b066c15244598b5e1392223c1830b8511060548a04881f02a45294401815226421ffc0a915e50f060548af0870f02a45434371815227421b6c0a915a90d5e0548aea869f02a457a434d81522afa1a5c00d1aed0cde4978eea864f0ec41c3432585e23a1217fc41310790b3e2ed83e0841b02a4555415b826a106c0ad412b989209f461f410f850205d44ae8d8c821b00340d280a51bc2387a084c5810b2615fa039c2c70cd619fc193859b1cbd0136006810e804b13ac175846108aa005c01281ad046a0d3c310861f0c3a197c2f8863308820b3c722804d0a16083425882ff069601cc086810902560c92180c3c309a90bee00e845513cd0b4603e882a857b150c2a485bc857713642708ee08573249c41a840f12410a86294847484ef12e4103c5d30aa613920cec19d063a0c54636419d98d60c5c63a4199850215c2093c00d0ad215b479340e9837235c206ac68b0ecd026620283ff0ac610a2038c1010a6e39a202cc5cb1179010617582e916d50036074800d0082080438940418e6a0034074805900821bcc0cd89731dca1914306861302210106020873b00b2026415c83d704ea3ba43a1404180e203a400680590542010425680a30e9620dc75380d503360a2c17d407181d20034103800d01d2172c25680710e6903a639785250131010e22a82c280831cd40068357069a1b9a006c19d0332010438980e90e8e003422381c704ee1b7c09384010dc2003402d835f008509de04c85d3001a111c0e38d6f04ee175439742779ce60262093c0590132049c39786dd034e06d46ae8273166103a63a3819d0e260104006819901320ae413b873501d2016c18040e9801a111c0e382b91ab635bc392871d036a1c7402c809905720af439d8d330c56183431d8e1b0e860f5c29583d10de603a40cd811084ef003422381c70132049c39782bb0e421b8438d8277036a017459742bb8e5e049c0068447038e026415c82d10dbe) (ReplayFast.packedGroup 6 0x28946d88e090fc600dc10f8131018e2a8c1e185330bd922be6ed8278912b3a1c213488f8bfa36aa445c22910cf20940b04775863e1dd23b6cdfd0c1e0c42305c09f013a062a2ccc599032104d625d873081db04d407642ad87d610820cbc2e718a104466ad8f3d05a101d60cb82ac80e701d403940ed8306111c099876c80e703b408880730c1520de06c801087cf0f9c2b840bf817e0e5234fc69f00ce15f2377c29b0275039e53d80e6896b12d425b86ee8fd706cc0e182c9803e0b223eecabd071a387416e47d3906e1f7412f87ea858f0b1c248413b80ba04ec378427f84fe030410e4315862a2ee2152cb0307b903ae07587d3054a234a431cbc31da2306a129c7c110f2094c431485f90ee094c42f45c984263a5a1a3c86310aa224c445834701dd0aae2e482aa90af2254206880890930e5c28f483d882e2022299c53308e9100e20184050752353a406cc41193e0c7c5d242a581da0a92093c527024d2006406880104aa201241ccea305ea20e2419c833049520e61798b6280e301c41f0463d802a18f241bc26304ba23ea149c293162d20ae14e844f0e5e0c2c07e482991b21f822dcc6f31bf90bf617e85b8904700240e041018a6e0404125821f0bb507a617e81e89043318c17b8b448ff3318c5a281d5182117560d285d48f5f19fc3d747f592f60bdc52e47ef8fa61fbc3e380ef0fe91f5e18f831517251f5676b882c8f930c2c2f847c58e5e09223dec72f1b5d1ee624c85708f6734a470183d08f531cbc1264737872e1cda1e7c3cf03210e0e1c184268f4f359c70e45418b8e1502364c1a905323c4a2b4c6c9032106de14d8191036e15a23bac315176d1dbe50e83ba8edb19b42b847678772353a3a5c17b031a028222cc5a308b11d2640b8417117500de01b81c083930b240e447478e5e06423a2c26d0cbe15523a1c033038d1836004860c8e832c4c17b8bb28e7f10a421383a91a251cf63b585050ed10e6e1d2839a8e770e6c1d38cce8ad315a422745998b3214cc22742b185620f8a39cc9e107760f141f0473787720eea0cac53d03291cd639a8b2b05d62fd239ac2f705d22c92399cb5f19420bc464a472f8a6a14c422740b587a602d21e6c3cd07c11cb62a3855103211be637c82f505ce2d9237ec6fd17591cae06c81308d1b05e40c3868d02491ca658782eb173d1c9e30d83e08e4b067c0ac4723930e0bdc55a47219b1e32c41748ca88877005c229843a8e3b0e04771471b8ba6197c38bc5270aa91c0608981190315010602087008e2b36a45d340058a7a1144002471388ea12c2388ce091bdd1c2e3858baa8e1f16b4120470d80ce2822385c08f01162d9a121c1b3003e0c2c121866d089d1c2621384290c1e3a4a04cc09908451836005860c8e0f0f4c26a47058b5a168c2aa42e587860b92381c4df08d5040e081818a8e0332ac17b8b648dff067c67246fd85ee2c4237dc0910ec11be665482eb16cd0b1e29382c68def16241cb46f58352029a379c1a5014d015e02b86f1822a047c0c546ef8cbe1872374c17b031a029a372c3510496119424546df8ee607cc3c446dd8926069c06a46d98ede1e140f987608daf369413784650921086e137849108ca086a36ac0e304611b3630784028d93183c08341278536049c0c8420f8fc21f4c3e0820f0f8d1b0614c85d7061904ee09d86b9826e0042359c4b908c515760bc855c8d3f0a7407a818a8d1f119c171468d81b20d2a343c9531b4d00de01b8033031519461f687d089df009c0ee82f109dd17862288ce289df042c00a804e89c70e9c3268d2b008510f602186510bc234e421e86c889b739b43d9838c8737136c1cd83a31809136e6008c0885a7147c16984ef09e2136c271819085a738f428f40d381a60b4a15dc0d305750af606982bc8cdb034c42b461581a61dd22dec0d30cd916d606988668b53034c34340b581a602d22bcc0d319e9142e06989fa89ef034c2bc443781a63bba21ac0d31e0d10ce0698e988773034c27b439781a63b820e4c0d303910dde0698d6c861b034c65e430b81a6373205fc0d3017d0c0e0698dce85c3034c36a42c981a63552163c0d30a15078e0698d06836f034c68a41ad81a633da0c8c0d30b79062e069819082fb2dcc1908b14820f034c27b83968073034c01c82e081a7034c18f831514da273a069c17d020e277c21b843501a6291c17489cb14da0c6455d417d858e10dc21a80d3020e291c34781e308661a7c5608a070d722bdc22a83a702fa0ea457684e90162062c1f085390a121ab433b86dd1bfa0ddc0db8a2b059206b4346830d06062b5a0c5c69f058e281c34781e302fa0ea457680b101a61ae457b84e9074e115400e8433086e04141ec80d10bfe19dc36e8f21092206dc515830b08ae06b47488ad682fb0b1c50380d30d821ae457b83a708aa0074544818b086a16d41ee8d69020a14e40b38aed137629bc12486b30d3a348c11a8a2a820f041c2d4868f03c610d41ed83e107660ea408283b90c2a05f44ea8f0d13c918565478f0d153905f600d83b9086a0f841ed83990d1e078c1d4810502fa277c2298f0b0c2a0524557417d81a610d41ed818b02fa16d436643b981a610d41f0811b07b6062c0be85b5077227dc366c4930dba092c6bd8eaa8b53041c56480d2820f041c069868f03c60f6408d8a74820f2b8c29c868f03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3be0778411108d0b6e077883e858b1f5c13bcc6b06322e52131c1e70eb1093635f88c304b2241210cc5d70da5065e3b888770ec607e44294109832e315207cc6d903ea07fc452404d849a013407c81091cba19c20ccc2190331093607c804d049a128c72e810904d61f12126c0f9014a0d6c72e8e090212013414e84a709462894270872f050209340c88f25053a0f846d184350ae103e607c84a3009a042409187bc81f304240268dfd00ba2b9407c86231c3a14c42f642618496330c18c8bba84970c743ba423d8f4e12420e2c009038908ee2e984d70f91043626b84dd08d220aa084c04d0212069407a84a30e5e129c14e841504d6085410985ed0a56369408681bf09c206442b886b50afa1752084c04d09461cbc084823d0476089409d423d89461cbc14e84d709ba137c1858e950bda11a4125423b82120134251872f094e0a7410b82130bda14ac11d84e1047a3974125847305f908f60268ae50d8908ee026810909461cbc74a867301490866414825d04c624320ccc879113209843e0411196d231840ed8cb28213013411d823d09461cbc41940f387c20e044c0404d894e0132073c89111ae21da060c0c10315031600f81d1039625ea044c01f148207344c1404d8112013426f80a480e7217c3dd404d8112348c03984250946135c26f84dd1d2a1ba468582c502121a9c2d0857b0922165402686f3021a046c232830d01ce031443282db04320c0a062c11107a203cc062819884330f6c13b8219098d0c0e61281cb18bd0b6e4378ea884ef0a0411883b304ed042604484a309ae137c26e8d0b00e610942448109024e01343848276858b022426f84dd094601cc162859501ce0de2162c08909be01cc0848378850f097412887ce822310a4213837d07aa3bd2084c48909be1ba425187c301ce1bcc6ad876d11da078a073ca090f8616e2044c111014a0d6c1a28e5d1c1204246a58073084a13240448a2509c20c0c51c8287050217b4534888f044a088c10c87051ad604c416280110d4e109c1f082db01ce326c5d38b0f0e2a10ec5cf40e7884e04bc18d80e70fa90c6e5b08c5903b6329a170c80711120a3c43a41118222042209dc5d30aa904466a58e2b05360b8404e84d9022204ec02a831a82230b8404e84a30536149c088803102750b8622c8d0b050d05064188259103504be6498c4f03b62d62092cdfd14f601741f082e11606380c0a04109821201cc21284a31a9604bc5128e09014a1d2c72e84e1111e0d1c1bf86a7034a36c4395812486ff04cc0be888319260bdc5ac434799c200dc0e181a505fb0f842cc85ad0f6504ce6118f1a825f352c0848073084a04bc09988651c56131c0b5c16b1822074c6314277898e1fca099ce2b09460424039842505fa0d6c26c831b026638ac13b431b80ba0f841f180310a6617b4297837f16050bf67158073084a1ba468582fd0de21f0c1bc42fd80ba00c4747827711050b460e98a5c84ef131c12acc1d189e073c649420f99421e8c62a41e998aa06de18f8b8e825f38ac026812f09b20174018802d07c20f8c299877d0bda14bc734417d836e05f20f2c86910b2095443841339106240c1ea83468213079426c84a30ba601cc21281e904ee1d2c72e85270e2e352c0c885030a1e146c1178571085235ac1ee810919c20f441fa84c70082232a084c4c7041e04cc084864104ae2312084c10900962d6213bc1e509b20d6c25180730e36352c71588ab054107a625185d30a4e1c5c38d85fd0a3636ac4338d47198200bc23a41e58ba601cc25a84e48267094c0994073894e01ca0dbc619051e0a24439417d901e21fc40240ef8826105c49d40eb84320a02073c0e7051e236c44d89331176252c0da81f303d1039e40e88091076205c46782fd108501ce0398123034a229c6d880771412029426f811d0e22376c03c8e090fc6045c13a821f05a20a0409883d5098e031c16f80410f16232a065ce9b0a5501ce6a580e7014a0d14704874b115e09dc6ed80730f5a15342a985d3049e128c512872d0aae032c1e9838b0b8a1fbc114821f0502131c0f284070e6e0eec2b883f511961bf4025831b02f9032e1278429026608a410f8281098e032c37e80eb00960c845b440eb8f8e1f82065c9270fd2246447b80cb1069039e6a58e2b1bfa00fc45782771bb601cc2a3854d0aa6174c1278a0901ce0f4c523838b01de232c08884c70e4208a41a2809f013a13641dd85c50fde0a84075856903e61d2455841118ba6044426c82a1036d0446685845f001903be2a38553043e0442073c0e7104a03ba13bc35b04ed0e2e1a3888283cb0794280889b0096249a099c89b0f82223443c80cb101104462e9859305421c241c5844681df232c4808429146a0afc4584073911e00fc02683451b96068408888af0a8e174c12784d9111637fc1e9877d01da04cc2238407088a155c6ac8d6f0fde17140cd850101de0a2c49988bb128a01cc49340ef91ca23ac45f88a101de23ba2e2c61f11ed14060cd80eb0a0207962e281e48fdf1fbc3f447c78f821f1c3f881f31651233e40b81f3101122c644681f31161232e47b88ad110607cc51a4501917607cc44d43f38c1e1402084c927106a23dc20b810887170fcc21340f380ee01e400880f307160f6a45ec28911d122ce43a88a5036a2302168c3db023a045c0d282d10e96) (ReplayFast.packedGroup 6 0x14403980b508bf0f64093c903110502d602880730946174c26b8127094e08643e785fd098e02d2202c60f0809065e15f819680a301cc2fe805086371b3c66b4051894e0142170c1411001039e12680e6852f15d4505418f900a01b43af405180e60c6c10c805110ca01cc10c831b00a20b843d780e3031e231c1408a3907aa0a5a028c2e100a201340998f1710721c5411b835f0eca0ca43e442e180e60c6c10c8eab05c10c6e22f8da485c301cc0288219009a132409988871112201c43a82e10ec217040368d31174e2c3c5c38d81063505060a0825f04a2207a310c89d10c918565a782eb18cd0a5e53882251cc1014626f805085271c2c0478091162101a65c88c5f011a2d12028c0730432014431085fd092201342338eab0fb61e7c400835300da0a4a028c6c7094e1e9c0398219009a0144071822f03d201a40cb873d052d014602884dd09ae157418585ed08ce0c342ca8614831f063c05ac0b503ae072c59946219b4a14c423285ec8c2f1cbc6d24615901a19d41bc461192da0a040c086208bfb037c31c418f8eda063c12c81410c2e2322221c2dd05be110c4bb44fd86422422225cb8f0642316214bcca3063e2ea211bc2370895091e1e2861481130b9c59240738e4e174c03984a30e2e174c02684b50cbe146c27282a101120d7a072c32d0315022616a83dc80e71c9c03985d3048e085c27e85f080e7013403982990112094c044829f053229044c180f90c221d92039c4df00e502d660881d1168901ce3e387270912174c29c804d09ae129c25185ed0a4e08ec32f83b903c6183c14b87cd00e608c407280b480e70afc03940b58356109c1258a69078e00240408067016a3a9214bc2970f4e01343c4429798ba0a5c2fe47db9dee075c0e58b3705ce2cd23ebc3c31d711f1e29287268bfb1f1c2fe4727890e1f3c39386a68fa72e6417b8b0c8f9f01343e787d31e2e20e41af87150fae022c5b182e90f920ca45ad47d78f9e04cc3eac04d0ec91f4e3e7813311051f3e02684df0f4e1f3c3e3878980d21d92130c2610f111f3e26f87a7009a07a403487608f8f1f1c5a147c981160c645ae40698f920c7c03447c9961e07345c347c785ea31523dac3530ec91ec6032818a86170c2c1cb82308637114c18d4663890e164a07cc0f90cc51ebe15f824c8c23011c308456d897615b2331c6630ec118463da81f90f61179e25d861080d32d7c0e68c20807b01a42f3803c8cff19fc3d787e505121f6a3b6c8270ed91eee026835e8f3f1e7c3b447b3868202146d047a79a623b6c62a444f861a113a318c4690c611e8e07e8d408f17005c00e8b208d870524361478783363b923c0c3b308511db63b688e3051a244a3bac14d17051d1e47d847d11f106d63a3828b11b6226c0da88ba8e8f21b445f81b5114109863d2828b0f01092e125874704c10bfe17f883e862b0c7c18a476d904e20c22ecc4a90bb219b23a3c321113d10ee0bf843a8e77126c2ba439b93da29841c08a3c818300746c240bd817a0302160c39b0e75031664d82c1062e2e8202ec0c500b91bd603e86f48e370fa41c845f9803a006c5be45b98e36331229bc5f9095113f614e852d0cd90a9628c85cd094a1c5a016c05f054a00b427e85370ad3385c1a4410182020f8229bcae51c4e017a167c86903f62132152c02d00be13f41528273097e0d22152c02d03c229ec02f84fd026217dc15285f90b721bd2152cae5024b087c1678278818b12042b4891080bb15a443d402d80be1d1c016809d1bfa13f479e85f700ba380424d83c71436149c28c85cd0ac616441f484190549027e2e68716805b0174016803115ca031402f8747013e02746fe84fd1c2e17dc700849b078e286c2808a390ac61a9c52083e1024a16942cc40c58e8e37f427e876d093628241e3832b0a6e08ac114821f1436149c2b985cd0ac606444d98a61147a27b45228149018914de02f876d09fa087c29b88e714351db679e805f0e8e027427e85f71c011d8e69082788eb30ca471f8dc48e9317342c8474780be37f41628a0909fa3cf42fb89528e570a743a3471b86322ef22abc4a50e5e1b6229ac5570a6a080440544c3995e2eec5fd8ccb0986322a379cb8b063230aa36cc0a30b510d562e383548da71b4c6428bd905f6312a1cac3ed0729157e296855e8da7074c6068bc305f6306a362c443091d1afe3c38f0e8aaf155c41744c382920e0225ec61d0986197a143c28b10d9095e729848e80e701cc14388c304ae12f2339cc5d074e2f42338c28f11bd18f62a185490c4719b4254461f8c32187c0e98c688c3f2f0c1cf8c168c332f441cf8c568bfb2e3c62e8d17188d17de0518ed28bab05ec0ac45c58a1e184a2e1cce91c6116e650d8e00824b0f8c734877d024916ae2978c5e8b2b170c1a041f18ab207c2297cb9517aa0524297453780ba0f8429b8622897f12fc6cb80a30951164e3e98f1e8ad311fc23d887c8aaf202c0f988188a6b202c0fb88128a5f312463c838117a9140639785f689fb013402f44e388a62b3416144858bee117e29885350bd910ee0bb8158884b0ba421d438b874218f21adc19b06b50e0600e84e285f70e9c17d40c5874e213a044c0c5011109fe27e827e859306cc164437f88e206420b3c3a102cd0d6e25785aa868f0134737431b83aa1212181c3ab14450bf62f6852b08e9)) (q (ReplayFast.packedGroup 6 0x52e309814b1299184e240847d124516e650f8a71034a0e1435a857c829711fc492411182960442201c42113e627ac1e18402862b0c542dc45f7885e10c449545e1831e07e60fc871e8bb72de45df808b18f1174641e889a88172dac0e68c2685270a4c423840b10850dfe140896d0d71070e0e187311a520dfa23ac1ff07e707d445442db845217420dcc1f91095052e0a581b881df03bc16d4383832211d430741538e6e109c1c183f2811f1c2404781528bb3090c3de45d1858222322e3c527027516de20d877c820f28e41408181020d159632085648a2318f472842c98a22160c2c482c88b4b12942c687168763074c1d84591883e1d722afc04d0bed14de02685368aa309b42af45358c4e00b2286c4c10a1914c624c8718858f38dc1634513834a1a7a261c52d0e8909563358e1882d705ac12a407387fa01cc0e98b1c82972c8c0ed814b0eea2eb21aac355169d0eb61d687ae811f02440478b188867326418c8ba2879f117c3d883c6876314f42f040fd888a14c407e412b8256317a1b2c5a50b6d0d560ee8c80804b0744012433987620f3a12fc5c70999096612f82590eed0a4e20b829285bf1e3c3a8878305121d5a108cb3b169a2d041088b4883ab07545e142b599c222d43c4416598f215dc63a4157945a0ce20a9cb4f011a2e5a08ecc4d18fe310c1088c70801300e400441018c660d02020c91b08fa247201cc1230059002670582b50202154400485470e96188a004c2b50e9600e400481010a8e0102080c0390012040408b82b506aa3c02080c039001238641f083c902020ad470c874b07c20f2436485d882030ad43a58039001201067808e19094a14841ae8f19065216a451a4039856a029401c8553092600e615a803908560ad41a3834880730ad436482b5008206940a980090fc6047470481a50e9639744ac8e53007101060a98157056a002413c888f0a6a04040208741029208a439a4101871a04020abc2b502ca00247048157098e148402041579b7e365a0a9c2df056a00240a98365023b047439a80411c12055c3a0840d829214d20a9c2df056a002413c855706ca0104704874102a63a0429a81f3029e01747584365897e0ad216fc521056a0e343e382de86ab06943a58e091d750b7e25282790e5e397441942cf8bb61f720efc1df05ce0bd44c441df83be263a15ace0b0569021e7458083010e0b7a15ac2cf00120d9c4ba8f01056a0e342598a1b145a1bca167c00906ce3c0415a82cf0a4a03521a5cbfd05ee2c9a167c00906ce25d478082b501aa189c1f183e11dfe0f0c1e482cf04520eea167c0d50532129410f8512857331f464042b59a6e0d942908974852710344a54069852601a2004ce0b001107be2c18589086505fe0c083428297052c0a78bee82eb0d2c0f5411182222c8c07481db0e4d002616786c9059e09c411582cf04e608a40048e4f1ca60ce41b382cf04d2087c50d81750b66184c44181c30de505d61f18a1b09520ce41b381750b4a05fc1dd82b9098505fe1f183e10952126450d8e4f06720d9c44a83a902fe06041e8861309b61bcc1aa417589320a6415a866d02ea225439c4009859e0a6425285d1056a05dc004854d07c20f8c2db86391c19002616785d1056a05e40bb84a506ce0a64292826907c20f8c2db8229043e00240f78e690b2107be25283c30a260eea004c4a507c216dc67081ef07a239a40048e03078e092a379c6f3058a073c2dc471f80da1ffa384cc751776022c5ba452f840607d445b43cf87720f3a204ce4f1ca60d64769834285ff102417f42cf859e14bc704821f050208a438887c90e9612fc38f87090d9a109a38fc7110e3e20b41a480e88e3f07cc0748834859f14bc11484bf059d1c262ab86d90b1a151c3b142cf8e2202941a2876a83e714d414482cf0e3e07cc45142cf84020b3a366ce5314361c2436646e3975e2c445d68b8908a2005c37147c98f9214ba3b5c76b12451f2605287c79cba38243a581211d750d1e69b83468a5f08ac29747af87860e4a297c52f0d07220c3c9820303fe23e2297c229043e14ba290cd371e4a14846ea81ea8a5f0d9c34183390a5d0ae670182b88d070d9c19c8c5e863b0c746c98c74863b0c8418e8b9487032c7c5a0838116a516ce0c0817902b102e60f6852103d616cc2d7834b017223d233fc065141119c651c896d062109ee341867f0ce209ec14686828f130e340e0873100660d0a3b5c8f7115a361c41a4611850205fc3084633810218ca3aec0e102c10dbe2d3836e8e9b02f427b46cf8d9e1d32299cd7914d1143616a853285930b2428640e58aea039239ec42913e6055e08e872482ab055c0aa818a8e33161c27d88d48a2716a4289871886ab1d844428807110e0d54428471388ca16a21e7cf3907d60f3c3734557853a155a2c8c5910b5e1c4a393cc0702922f021adc85d0f6e221443a835b10a11b9e1dc8d528cff22f447e40458cfe05f402580450dcd133e2678ee4850f226c14388788e1728e427f8d8d050213ec73e44098812104c42146cf8ed60a343ae409580da0252267cd91099d18e6288858301a614322dbc5ad0b6616dc2cc445f8936245a05ac3c70846092a039ccd1074e0e74601405180e602d422f80508b8312d406740b5816a01443e785d300e608642fe84a709461c5c0b5822f044a231c14084c6816b) (q (ReplayFast.packedGroup 6 0xa208ac04d1d190446026824f0546121c3af405b805a010402d41078f760d72079c54b05a5036e77b85aa806f03cc01b817b030602f4114822b043e056401c810713da26cc522814901b5041e00f829b053e0a6407c872302fa07340e7899a8207065c07c4037806e03ce26f800881df002c02d40bd894e002201bcd9f045600da05ac67102fe0a0204ec8b5068606040bc818706f60722022c2950522230201bc2290012138426c84a3006e09ac13a8121022e0114670835f056a0cb407283cf0a160f441fb83651ced011601b827104520024253835f1be2087c05a8161013a1d94441855b00890276088809d08ea1d5204ec7f904720ae404e8577108d02d61af8df1022e048408284a309b2129c072873d07320ea405a81430b6616d4182834305b217b42738107020617e43fc81d5023a000c30286070ca61ac40218c6f090211e428440b59be21cfc05a8765110605f402285e10df902d605e84c7016902f626387f8808b1f4c0368808806f08a400484e109b2128c02280bd094e03bc13685470e5a0d7c15a81f3043e34dc3388037038606ac1f7816081df08a4004804509b6138426c84a3017a129c13c872b047e0f846d180f3086a17b42b881bf1d96004205fc76d090205f205ec26904e6372467083e307c205e41af83430b321a2469b88230621011611480090946136427084a7017a01140f6816108760d7c05f826d0e5a087c2b7853101de0f7407b842081df15bc29c85b70ae2139c07781078eca156c4418287104103be2b780ef020702d423a826081df1fe40778863036a22ca077ce19065209840248210817f09e408a872b0e5e14fc1f34045845202f400484a309b2138425384c9008a049413685470e5a087c0f6835f0356040c1ee80ef0a1a17b41dc82db05821dc405f41038946136427084a707761cdc1e981070bda0bf42b8833105b20e141fc8102808b0d7c21484271be20e6408a85390a8e1cb428b83ef0c1e115c02284c70dc602d40c781f90ec901162fc804518c62084271404584f601143e983191691045613c83e10e5603de286860e817b002425184d909c2129c1398dcb07c60d7c1f0821f06ca14340a985ec816b102c0ed81cf1665029e1c682ce813b2d4c17b8c8480bb06840af80dd00b901de01385de8053079c014816e80ab124c3628e3704ae149c2d440418c7a046c31e8055034a0c14020405d82620552020c09d0dd202740d28d270082017405e811500aa02740ae81a5009a342c053895900ee0cdc093822d08c615e405a85630d9902f604e80a4808302740d28d27008218f408a804d092602740ae805d07b602f407b86f5066e083a07bc05d02ba010431e8115013a0f6c05e81e5034a0134685814b12b20cda020c04d013a057402e83db01ee18f405e81e51c2e010415f8882848b19fc1bc422d841e1544715420f841e3c7463b81d31829052e2498e2b041e3c741228c76813b057402e8105009a052c29c83d7034e18f408d809d024e08b42a58315148229844f685f908aa0bec0b38a3d07262952116c01f053e0fc40e582d0813b01341ae8d37009a052c1ae863d022a06944ac809d07ae0bfc36285450a9e08b423183d085ff01340a5835d0c7a04540d2805d013a046c0d383d70a72041429d843708460bfc20485490a8619b426285110982160c15e440985821afc2fc8c8119062f5c63d845302cd0c5600f829f03961afc4fa83a71531052e204809d029603d414e815d00ba0f6c0f2853b09b60c52204c15d034a052c73f805d07b6088c684414b881201340ae835d1a6e220c70b814a8813057470b804d06ba34dc02e815d009a0afc020414b89263aac756814a8083124c02080e70d7e316a1f8ca79081a26f20f9c32b03e50f461a181f380ce07cc223439b8b1e1692122ceab0c72120423f825111b907565ec81d5163d05760268008817f0ae462989188083010444040bd834a02f403d813102ba38ac7668244817b38b402a853b017a071c670844508e202fc1e840bd9c5a01740d28d09062a02f4289862a808324f402040bf80ba069429d80be8297052c62d431587e23422170c58b0b0a111a137c99f1a0507ce1fd831083cb186c13783da81c30d941e8405d80ba18f402a81a501c20c1206dc7f5073501e61758bf280bb06942f181e5030e01dc03c807b01b635ac04e857d00ba0854122405d809a07940c385e300f201dc06d83d9092635ac03e83d5148e385c2be809d00f6060407584090b7208941dd805d03e63aac1a48eb483e73a3c170405d89261064534833708660b1418a8eab00ba07cc39044098daa0eac06342e19d5a09ec62741e58bc6069402683d51b62046c08a80a703ca0a7429d840905c219ac11844098aae109a0f2c1a5014e36c41ea804d03ca0b8628e835d1ca6289c20441e5834a178c70b8db100aa1bbc08a811b07b20f54082804d04621a7c2dc84bf0abe079429d874d0b1a109a0f2c231092619740f28a5d146e2ad4144c5611529079600d801f08a61ad420682e11d56074c0f2828900b91036520840d13e91ad655c8a79155a27e429e81668d3f1dbc1184245848a09242388d888c27220c30989248cd716e41dd45e3824618f2189c4550bc5030e06183128c7b0694026863d01490c4e03383f706251906731888280a711ec029463d9d5e028231cc05d0e8d) (ReplayFast.packedGroup 6 0xf0c01f4049841a0734552403f87521c6c007838e807b176c0468091173500de058826e8007000c0ae8036800704740018079043e08ac114803d007e050c6cf8b5516f22d9c59e827d0c9a347c6d6403f845208ac10f8003007a002403c803f0b5e12ec6c68039023a2d545a58b67162e2cf413e81490e9e20440fa8802807f08a4115821f000600f405e800900f2081c01f804908b2363401c8b7716ce02fc13d4049840e12446b3803901962cdc0f68b5516962d9c58b8b3d03ce09f416b403f8012081c114822b043e000c01e84a3053209c429a85d71b9236f40e48b170b4205dc2d683211cd22dd201ec009023a00f41488207007e175c6e485a102f2070a01fc009040e128c05e804919ae369c0b980b5007e131c37c40499a3614842d085a309ba36342638ef9007f09ec14a8b44807b0024251811d028616cc6e58d45007a135c034803912ea03e41c0403d887616cc08e8207007a1ea41c681c2807b05842d9811d0111000e03c821f045608a401f8049001202f425185b302c210ec3888dcb006e00f426d87a9000601a4103808984f21c9414b8cd680d3160425c87d6800701a425c800280d316cc6a280a700061f5c2c040038b6635140b08143002a081c2d0827909ba041439289f30732000c30185f500d20a542d54069807e3a0c7808e43167d00f601f8711006e15bc6e585b31a8a10ec0d0816100d2036c14a89751c6e13740e485530af60d042d685311ace08f433a80ed018e00f413c4069807e1c4401b85b30635012601f821f00d2002405e84a3009a00dc04485531dce15ec24881df0df211940e480cb0ae201241388dc91c0605dc77140cb81d61842044c04d007e087c22c8ef91b1a0224024c17d00920b7a044c27304e236f41f080cb07c501a6004804d006e00fc10f80bd01c20224034879281c3043c05b8083052a0b12044c27b04e20384044828d0fda22220f5c313008503863d5875281131f643bf407982ba00e403c8229043e00dc004808917060c7c5fe408988b236340f580e1048a022418f8bec848b0c7c5e640e196122e045be81db0df502260f580e1011107ae1a582f904c5038618f8bdd164e09f40ed886a80f308a477385530072087c00484df00f212442bd8f211ace022405e86c7052a09c408786c11b920f842b881771c060382044cb7d063e2f5203cc08905ea01e2044c089164d0156160846b001207ac14a8a4100a907ae6f881eb06c20912160c11708d6389c3a58009052a015602a844a8573002c02d42b380ca18cc18742b1883e107427f42af80821b7209bc08109a503ae09b80ea848f091c3b340b7816e19c214ac0f9009a3ab2148c4b90507013466b426d84da325c1778b6284db0bb417c8b5a845b0d94116426b808200b46d5411d80820472131c2f3165506b606a8009055d049625881ac80ef04940048b8500ee049450b831906422fe46048a1b0936161c2c6830d058d01de1358b2d17b62fac0eb801718160bdc5c28bcf011606bc0308a8b04c62f2418c832117f2302433c8bf7004e0c9403b806f077a02b41b583990e363012131c03f024a2ffc05282f909961e520e6c329020d04965ed826304d62cb40e681db03ae2f24605812517d5098e5c2826d04d62cb45ed808b17922f6c0268bcf0d8e098a136c26b165a2f6c045804d0ec2136c1758bf684d709b45ed826b181607841748bf68503183402d426d805a189c5ed802d008209b407c4275805a010413a853501f109d629a826d805a010479680ef04d909ae134826b17fd09b62f3868284d70c7c5c2426989be098608b812700bd092624d83e91a0a127400785bd0b1a138450d408f89be023a11fc927082e20d207bc0f70b3108e673c848b0e26394a116c52707c108464f6839f14a907e668482430c35023e0268c750422154c6b38c3103f2367c5ba84d709ba168465c82eb011e1d82108c4870422359c11686d702dd08b63108c9e84232bbc25185f10422135c26e830b02be18c4028421189ae2bbc26e84a30be20ee4664823b1916152c6658539046616fa0fcc1cb039a327c6cf8b7483ab061c124874281ff03fc070408386fe020c0ea41ef803e0a6c14e8299147a291411a8f2310b5054e0a981ee83e73a84279852a83c7085c07e41d59bba0a0a0e4c4dd03c60c34293849083870d0466b41b58926359c0284111804e0bac79740b9805e016a02ecb9d022206d4626823100ba14d4016804101aa3cb405c405d989a06d46438c89054608c453b8b570116075c0e180411c2e382472e828100ba20140be814f094a028c64887c50b52071e29386a683871d7c69d8f310c6e1b3a088c1b5190e01342438c4d1912070c5ab808b03ae04420e1c0ef005a3cb40ba86d5020506d60ae8b9d006e0c7c647406780ce015a0c7c54b0766063c28f4197894e00240da8161045e065a0dac4a703120024252841f0da2163415841a588ce33520c4c189083e1df20c4c4a70312058402a81a1830617520c4c4a7045e08a406f819701be129c24781850926238402a8529064e062477e4197856633741b78cf1005a36ac1b380d50639063e2c58585072e113a0bfc7c5038e01420b7c04d1ace017c028415f823600b20a9c5cf0b06128426b86f7089d052e08b8d1a824f01041b341258aa6359a090c1050059047601680a4822f0104016402988c2)))) (q (q (ReplayFast.packedGroup 6 0x2cc00389dd03b214f403b89c9016a126c4e689b100c6196432786af03c225a205ac007000626fc4ee80b3018214f405a89c5054612a42d1858d1e621d2448640b58182277400189bf0166001c29e871713ba26fc0ec80771392148478c80b48183277400189bf01660764003853d00ee272425184d909c21c5c05ac09d13ae0c5c0e689cc813b10b421781071292015c4a1407785d2170c165406785d20bdc5638067133101761b883210781015e0c680f707de183c1f584730139002605980070746015c4eb83a3073a2be402e80bb07820e6418c8add0012136427081c280130f0418c8add00ee2b1c0048a9300d2057c4cc406983ae022c034824680ef0f0c0604057873a0e6402b837113a6007c4e682bf1362018c33486670c52196c31781e713560c044e482cb0e06277202bc39d074e0e6402b804d0082002470b811d063202d456c8a8d00ee286a05ac041003e280405d8f03026209aa02bc0b508820d5c05d842d057e0c641b6849b0aea34141f482b300ae1e440458400816b0e64216842f057e0c6405a849b003e041c0e68921123e0c2407f40b5885e2b643858367016a247c29884a309c20632059c007016626d420781af07320e8c1d3839d14b627bc52b81070176007c1b380b50c6613840e78342835f006c2078319149a07341b38a4909be297c09ec2e90086031e68682ca816726d40598319149902ce24d8537009a286c20780410012290c03b832114b501de24d858d018e161c0a1872b038d01761d183a71421004e32183f310f1001e4f1831915ce0d3c00381cd159d001e1908b0506322b9c09e89a10026009c1238661147606bc030800704aa2bfc05880b300ee088c02e4255869e072e1d4801e827b04f41a78255039a2b9a09ecacf00062a6c05c8a63086210bc51781cb027a28ea12ac31913c5092602888e0848f10c4217802705d60b32033c75900cb0194033409d93020272122c041005a223a11ec57f01d908ee0af81b48473077c125421f80062d8a023c047110508460be873b1415007e00f824881ef007c07b4057803e015a092c01f0249054e00f8152840f007c11c4067803e019a0c7c01f031d072600f81c881e7007c079409d803e02720f8c01f0a2107be00f838283bf007c1e741d3803e1b9a0e7c01f0671055600f81548387007c12341b9803e0c2a0dbc01f0c4506ce00f86d88343007c11d4191803e182a0c6c01f0b31062e00f88488307007c380417d803e1bc20bdc01f0ded034e00f80d282ef007c15d416b803e0af20aec01f0cd9050e00f85a88283007c1dc4133803e0dda093c01f0619045600f81908223007c0c5410f84da1cca081c467003e122c307857881f3007c2e78563061903c62bd851e81db007c2bc40e985060cda072c00303690306194844280e703e403980c104c203b2060c0ed005a01040ab820e80e703b4016846f01f2039407887cb00e6057c087816b0182052c07484b50542143c2f640e981ce0ecc0b080e902810306016804118b62e3c5e88c4708a6052405781030181043e07280ed005a010408286d318ba2f4462380d70207346c12a407381da00b407c811b01ca040c03984f30c3d040e07286d30ce501ce00f839901da00b40208d1b01de016c015810300e61bc2081c4a70bda0bf4294851e80e70e640728073072a2ca2078c01f01da016c015802d008203bc68d86a1044a11bc07c84a30b8e121407884d909c213dc51c83c70686041a078c0e5041e3ad475581b681cb03b4016812301da09d400f80ed0206078401680410d4203bc02d80f1005614d40ba868b0946043c5d38e8f06320c8408f86f1193a329c072870c821f007c076805b005600b408181cb171a0c641908c2d18721cec3784103839e076407681e1000609d41748c1e81f300e4076c0f9020607640764103820603e459c81cb01d9040e07c81d701d903e607c80ed03ba074460c40f9965e2d440e980ed800604ca075c003046103860c281f101a9036e25c81730f65032e3ef8294818f0cac08340bf98ee117463240b5822a0d9a00fc0bf136602d400f80bf000629040e9847702f6060c06387f501962984112822f01b5031e05f80c701962984117801f017e000c52080c70196298411280b503a605ec0c180db82b207ba065c01b017e000c52080b508a6007c00283b1147a1a6c50f82230caa084416140c7816a11dc05f814b087d02fe00180bf022e000c05f80b5003e073c14d817b03060a7c14c80d503c2129c13a82e902062a7c6ff817c817f007c0d9829f053201443a580d4816b032c05a8a5d146e000c14440b5817e26cc05a831f00d6294205fc003017e02d40bd829f018e06b205fc65d017d032e55a80b513860c7c0358aa8817f02d400189b9017e26f2063c0b5003e06cc2dd818d00a2137c0f086a107120d0450440bf803e0a7414f8299039608d442d81b90eb502d608b874a814f0e9c375409987660734083832f0662026435b83db07ba1354053854d024e014451386f1088a16c42c782b908050266083832f039a0ecc1e183c905aa029c04c8e57016a0af42c28405084102d61d985b11dfe27aa04cc3b3039a0f0c083832f0792029c04c83310dfe16c42c789ea814f0b844f9409188d21e8a046c52b097603f409a40758b9601d2044c53d03ba26ba03cc10b0dd901a65018110807f) (q (ReplayFast.packedGroup 6 0x942ae859507b2152c66c8c551696305463c8bd503a20e9c446402580c2000c36b8041091e119c23180d9044608bc0808ef719b2011462a8b4b18ca30540128c7880c301042318003055e0384140868c807b118c01e8525023a07b406a403d823a123c2338157005a3bdc0018a4f18aa2d2c6328c1503a21edc3b0810b17aa088c117803d004b009462440278f3e0964013402987b20f5c6a740278ed21e34128877a803f01845f1801f09be2dfc0148b2106322f8405a8a1b1e62015200fcbe917a2031c0148b2116fe01845f1808d0116076c18c8be109361b4400f806f004e024200fc06117c602341cc801f07f9031e5bf8029164201845f184c917a2022c0ed8319084a2f7c0e68be0816b01845f182eb012307345ef408d96fe0c845f34061863e2dfa014c061005200b2030c26917c6023413a8bd080532fa4030802917bd01860f08bd0805301045e88f2d16fe2f140398bcb1c460184014849517c20ba403280ca811b0b9c0a58bde80af093c04680910ba6128c38b8523005e170425a851b02d6015c0b08cdf044e0ccc0544091849e148c0cc408d849e05bc016824f00a202d404680910ba614b423480c199e2090c0ea40918a5a0304048408d816a093c01680510a56085c04640c18ba611a412140b5849e00b405a8050816700b412780511ace00b41278051016602d609a8630816700b412780510a5a03742b68223012102a62b282528027004c36f8764813b31dc0ee8b4a8133154c0284097809a123a02bc10707ba10842b58056812706ec2a8408f8aaa1c1429687ea80ef00ac1a1406d8eaa105c3d240698a9601a41d9803902de047c0268f21026601b40e484df07f6092a036c54b00d20ecc1db822100da01dc23384b7009a137c3438cd70526023a03bc03902de047c790815b0d0234a40e4406d8a3a01a6026854b044203bc078846508ce03e43e88cd4800f001c04b406798aa2f5405f8b4b18ca38cc5018438805f065c0cf802f048a163c25383670c5a337c11c402f800606240cb859101be067c15385fd01d635846fd8e0705620044017803103ca087427c839b19a9017625d80fd0e620142024c3ab041100fe2a581b4803734dc7784007885a00fc49082bf085a00fc49b842d007e248400d8321009201742168431007e24b41948007076610b4217893f158e0bac4cc83d50059012601f80b3013900fe01f8069000e163c3c0403f80d2017400d803f009a01b40248067106901b602e801b009a1e4c033c321013a019c26f8b00809301b400d403f80d20174003842f015200fc4208835013a0afc183832b009220fc04c84a9059203da01fc03f00360c84559403f807e006c0a4814f142101a601f8161000e163c3708007015200fc02e841b012602d42708177097201dc0348056816b163c41283668167001c2168921057e05b2054c10700b9027600d831906422b7204cc58909c212a2049c42f123e10bc15f893480bb0174003822f08810176049835700ba001c00d800f06320db2007c49b1a0a003c1d740938036001c1cf83750cf6194c02e858f06320db450d804d00ee0ffc357845b08020d340328e3b1412127c19a816b0422395a03bc58f0766137426b854b031501a624c858f0766018e0b5851e8093126c50d86d10b061624093813906b214cc195817a807f08bc003401b800e006c11789a48037006c1cc80070756274c1ba867d0c1202c401f89d7003a39544e2403f80360ecc003401b86e2001c00d89dd01e6152c0a9401b8036275c02489c9074a00fa024c01b13ae0e941b88431062e273419489288037006c1cf89d306e2001c279858f03e2392c15684d902d5006e1b88007003627242c780f313ba00fe17480c708b5006e1b88099000d0066093849080130ed40a081d31e720f141f58114800f02cc0038009000601241b8845506320db400d83ff007e0d5c1b984e90cfa19dc30486ad041a006428484410a7208ea01fc11d09360e1c1b8805d1a0a00fc032834d00d2100200dc04900120dc4003831906da006c0018387027a0d3402e8f3f007e0d5a024c003000e018c0498319016a0124570809d15050126031800700120c6400d8093000602a403b8ab7027a012455040a9952e04f40544077816a001c004806308aa024c059807703962bec1b984e90cfa19dc30486ad0032142450a85390182073456540c180d225c44ce4077816a001c00480b303b214f403b81cd1e7e072c56140b580c602cc00383190642024c0018b0115262b740ec853d093601dc5638329016a027c2e384a8816b10c449840a9839a29f204ec53d0166041c05484b9094613842e3809c8153041c1b38d370ad1024e059800900c6000c26f842d085e024c10381070a8a153c2268d37036e1afc1e98419127d024e18c832109be2a4c56e8a1b04d20dbc092899908ce01a4563406380c6137c362800900c6024c26f8467091610b421780b507a624fc05485f6816b137c218842d126e24a4054c32f0205024e00480630006272426f8477137e02a42cf816902e2165c21780c1016a250448f84cd05d61aa44b485fb022e024c3ce40b589be10b41ea83d3016a1fdc245894908d2096c19e40c188ee02a42cf816902e2165c48c893905d613344b486a9022e17ec049879a816b137c1be83d507a62604353853706cd018e00189bf0012) (ReplayFast.packedGroup 6 0xb40918069006e1704251804d0d4201a401b80b90606346c07f879907b6145417e4037817200b402d800584c213640918107000a00d6028849b006a0c4401b81c900d2057c2d6856707ea183c34485f1034900de026805f093600d418884b9009a185c10c803706520cb427081ef19f601cc29388830026188478a4037897201346d34035809a0194028403182d6171a015c563083218ea011c0e90001008625d84b709720714759401d9cba0d4200ac59b04bd00261c687310681001e0468294800b00c403b40018056008c1cc8001000a005463c83a318ea0e9c5ea8007003a153c2a983d70012315478180b308c50076015802307320004002801518f20e8c63a83a717aa15ec2498f211abe0fac0e440158a96088407887d101f2124a002c023000e00ac1cc8001000a02ec07d8bd5002a3c8472c83a718f207cc0c74007804600ac1cc800701760f6c00ac0010a960052003c02b0732008c1c98001003a353c27d857b030a03b42a9805c800b119c1e18e2f05ba002c6a784fb0af61acc076400180560e64011800107860e4c624800517aa31dc00e8b4b002a08ac7808c55060202740034001800a31dc00e8b4b002a08ac00081dd18a900565ea802b074e31e2000c02b000a00745a58c7718ca0bc45ea80150732008c527822b18aa019c08584ef077a17bc02483930c0a02b462480cd18be0534000823500423052002c00318ee08bc63c845100560e64011801d169631540028c65006a065401f8c48800b31e463b83990046007478083a3000a31d201ac22f18f213ac0d88c770a7a007404e8451004602ec01583991696319405f82f1032a02246f283bd0d321a4c2838c5f02ca1c6c6358495187d00ae015803517aa00745a58017006e14e42a58c7908aa00e411186531c92312201bc037006a08ec5ea4037806a08a45ea4035803a2d2c01a810b0006315201ac0350c0a00745a58015006e089406880af189100de011801d018631dc01b801d1696005463c80390c9e17740618c7700463bdc63280d71892010c1c987e7077a0f5c6888d671829010e00e80c318ee000c0da83d90fd100fe1de8392806b194c00e8b4b002a00d463c803980460074061804318ee3bdc01bc3011dce092201ac22b003a00fc0154023803a008c1cc803518f2030c63b854b01c900d62818023073200740618c77006e2f541da831c8047008c63c803917aa0074639839d018631dc1148c551696005c27480350ae6026477b8c6500863c143278657015617cc36d83cb018d026623384910a8a153c0ae84a900f302640d08778806b31cc63c84e9003a2d2c00b839d063a02940f582771dee126c23382e30aea124401a844d0222060c0aa81aa8073008c01b802318f231cc1d0802a804731cc011822f073e2f52011c003004631cc00e8b4b18aa02740e8822f0a9630545ea810b044a12341178bd518aa3124276869d0466121c1264023804608bc5ea402b803a030c63b402398e602c400e8b4b002a000c62a810b01a218042f580230c6a31da011c01d02a2008c5a5401d807231540af8bd5005631dc0648c49003a31e405380b9182900760af8bd5005600b4020811f003a0e641cf8e5918e603bc3288132803b31dc00e80791e5a083a064c0c9044a31e2064c15f17aa00ac63b801d074e01e405c820e818f088c62440c3969611dc00b800318aa027403c4005878602ec1c883ed0e360eb46248c7908ee31540028c1505ca18cc0c18ceb0c3a0f7a003c007046a305203cc47700f22f540618f0102963ad2061c453000631540618c79044a31240578d630c6a04140168b4a818714f421e407988a601e416186530d26088c1178c4918f213ac00185e518a901e623b815f1e0100de639802b169631e422a8037000631cc1cf80b11696315403c8d191ded00de29c855307163152015c01d005631cc0278c7908aa00dc29c812102cd00de0158c73009e31e41cf8117003a3c8401686a1020a00dc1f28311058900ae015804f8a9601a4249402b8d2e00e462a811718f20e9c796805b005a14d4012821b0056039c2bd859502fa0ea41ea80c30339008e77b8e4518c9008663b8b4b0216005462480af01923c04229863501ae0e7c1cc8e5918f231cc27980070466008463286bd0a72392a010c2e5078638e4723833e800f312405786350216317c1d28015149e000406685ff015604ac1054001821600540578147028a052400085e90bde02ac31f820b04ce0aac1324001809e00040108023000d025e2c3858d012e006478884a50736031c0d94097824e025a063c0410e5e1a9a00cc019016b0104252822d036500667988019094e0d9a00cc019094e1a0c253815718a900662c68587016a00640638e8f0b0e163406988391b8a1294513818d05c634b44aa8378818f129c0838367018e0cbc08b8236818f050c1b38041016a0f8c1f083cd08320f2411b862508be064205ac39b1c6e161c076409188f632c2046c02d008203bc0ba408b81da0062037c0ed0921018644d8411111901161a98294807b1ed44414025804a12242f6803d02be00942e98e37000606e201ec0250053000c0284025804a057c01e804108c6369c66c81a700c22f542a5803d034e018402084631b4e336400e80ef020a061429c8c7908aa059c0148c72804b00f40d38061091e119c0018041030a))) (q (ReplayFast.packedGroup 6 0x6d40038469034207546a240018042129c0088029097200240078343030e000427084df0006128c116800d0c6602ec38e81a3076e1c5a006c00f0052000c0008011005a014415a84b900120d0c0bc8181116a138426f8159001a1e040478070801b00a425c8009001e0d0c0bc818102b20044000802d09c2000c15b88b509be013400b800d005601b423a801e802f006451a40118052000c25c8009001e0d0c0428081106e00142ae400f800a00a400084df0012003c0068003009a121c69b8012801f126c014800109be12e40018019002200c43828883045e003c0138781047e0d52008c0290002000c028849b09c212e40048017001e198c2378eab003a03d4395872f0f8a078c41585c90f7208540df81370021003e01480010032137c191800900062d0c62d8c510f16114c4ed85dd0c9e0b0c00d8673001e186200bc0290002006426f832300121324001802f1686316c628801708a6276c22e85dd044608bc3278695013602dc62e82c309061414474402f80520004196849b09c212e4001866308de046408981831d56077c1fd872a800300a400480030676000406d8034800300040048036805704b417b8cbe800300640004029800a128c004800300a200a4083897509ae13740458469000e18c42d680c08053006408380008013000c0048f250065002600284b90012000c26e808b1a32126403c4009800600241c68050801312e400180871be20b54670800909c207e2011c0370033006400ac015023900660018019090e220c3c981ff11ed00760de85d88033220c49182030f2500560018015003202d40114019802a00640208f110331006600c80158052013400a825700390056015824500821eb41a28199002a1f043f087fd040211f426740158056005443c890d08fa01040cc8117009a124c47b804b043d0056122802b005e01040cc8345007a080440488991ce2191432386bb0d4a220c01d80150a8100f602081990f5a0d14026803d00b200ec309403d80821eb40cc8ee5095612bc01e8d97117100f60208199068a00f40298882807b0d14256402f808206641a2889b108e243c4a88201095a01d2015c04d129e242c1228845051e01043fd889704ba010402687fb1246012c001811716b10076001802b003a1b2c22484bc803b045c0158073005e007470c8882805f00ac0398003005d00ae26d8019005600f40268a1b0c4900f62d384970e6211b4261402b800601ec6cb85c50c390076026842b0691006600c80030549006600c804d0aa6045c3328041007a04a41a288e1012e00741ad83490056185201ec0a3009a00f42348124807b173405185190006334c08384d500fa0d0c24d809e8033000c3328117009a00f40398e5d0dca00fc00c8041015100fe020804d0f9a015201ec0a30a32013423585cd1b2e023a01dc47b08fe226201ccd2900c500ce00280508053000c70b4019803600a43948b0f05ea119c5d186910032167424c806e8053006c18f8019005239d41bc84671a32126c50d81a100a21a3c01d817e8053006426f859d040e393c24c823c80372034011806b0036001427e87148037008c062880d08960d9c26c848700360a52011c44b018a126c3e1804d000a0d1c05081a9069100861a28008801b001470c400980060014006846f004201442e08799005217b4239803700660a54011800906823a5c111855c806711cc0b981bd004603a47558ca116be076c4414029801a11bc02885c1009a00a401b841519c100a644187930f4e1054466402180a214ac20a8134801b1e64016800300420034067813b09ea0172010c0290006008401b8662804300840148003005a013408787a70ec100860148003005a129c0268073006e121c2c987a7025e1e5c3c2828b06f207a440a877f004200ca014c02d09b600a2019cdc31a6e041c2724009838200cc0044037800a25d2017ce17009a225c43c8521009a23840178521009a0d22017ce17071a0d1401c819b00822154257802f1d4e066401b852d04820a14143403980821f0201bc1fb095e0d1426886ab0c9601040548786805f12bc351402b803e00bc030801f080e1df200fc5d1080e20242098857111a00ac00f803714723bea01bc7c110f200dc3b284a7112e1efc1028d9d0c9217ec0238094803f00ac404840710ae104c44680370ac6058c00f8899094e220c01e849306ce024444b401f8ac6101c0b1814d1df6218410980e30c4202f400f402b9012215c209802b111900de01580410f82064c2b18163009a225c43c85cb00821f0444c8199006e04fc77d82a90c8a191c35d86a51106190423d8e12806f21e467c8d3f006e3bec342403786d20df41df8892804f093c2fe80568017055c0004007821a3502002c02d0c4e00b402080ef01721a840088005006e00b402086a101de047c08d8123001602e41188d1b026605d401c800701aa128c280827f0392171c0398a210e42009c44c853d054601143374039805a010408f81331a361a8408d8123001608c405c8037000200e4251850104fe07242e38ec2807300b40208156806f00b402080ef023e046c091800b003e02e41188d1b026605d40208105006e001c06a8e8f0946072410d827e806f31745c78c4f021211541d386c28017013c01c8037017201cc02d811d005a002c3df811f02ea06b40004039894e) (q (ReplayFast.packedGroup 3 0x2600487d50019002600581f7001e121c004400b8016004c007400b90aa14bc00540138006121a008c001002214941a440118006004400a850f0ab205aa008c0110b5e07b2008c011000234dc00b87070025005e69b8107002a005c1128082802f006c00a8011002e34dc27885af0072399c011401b802200542b5865f08e6008a00bc0110e1d005600a80110c3a34dc678807f012633840838022802b004430e81ec8027001c0114011800211ac0008df1000e0092002c0150009003e00a8012801b0054259400b802a1dca004c0150f41001e00a8362800b0d9c00540018006128c00084d709ba022c00285ad00a2) (ReplayFast.packedGroup 1 0x8005000634dc00880190926148400380368007000c005800903ea07f444b8487001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21648 : (runProg 6 (evenMask 217) (s21648,get4 s21648 0) p21648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h34 h38 h48 h82 h86 h88 h90 h100 h102 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s21648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5060 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1200,Z6139,Z1200,Z1200⟩,⟨Z2344,Z7159,Z2344,Z2344⟩,Z3413⟩,⟨⟨(R u79 Z341 79),(R (R Z5270 u84 84) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6462,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2667,(R Z7561 u88 88),Z2667,Z2667⟩,Z3719⟩,⟨⟨(R u79 Z557 79),(R (R Z5734 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1875 38),Z6691,(R u38 Z1875 38),(R u38 Z1875 38)⟩,Z2961,Z4180⟩,⟨⟨(R u79 Z748 79),Z5978,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2113,(R Z6894 u70 70),Z2113,Z2113⟩,(R Z3203 u54 54),(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5127,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1318 90),Z6244,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z7336,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3505⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5450 u48 48) u112 112),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1606,(R Z6499 u94 94),Z1606,Z1606⟩,⟨(R u118 Z2781 118),Z7670,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3826⟩,⟨⟨(R u108 Z610 108),(R (R (R Z5779 u48 48) u100 100) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6736,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,(R u63 Z3024 63),(R Z4432 u100 100)⟩,⟨⟨(R u79 Z786 79),Z6027,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2146,(R Z6974 u70 70),Z2146,Z2146⟩,(R u63 Z3247 63),(R (R Z4898 u48 48) u112 112)⟩⟩,⟨⟨⟨Z149,(R (R Z5179 u48 48) u112 112),Z149,Z149⟩,⟨Z1376,(R Z6354 u88 88),Z1376,Z1376⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z7408 u85 85) u88 88),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3613⟩,⟨⟨(R u65 Z449 65),(R Z5598 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u38 (R u34 Z1724 34) 38),Z6576,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u127 Z2849 127),Z7795,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩,⟨⟨Z669,(R (R Z5857 u48 48) u112 112),Z669,Z669⟩,⟨Z2028,(R Z6793 u88 88),Z2028,Z2028⟩,(R Z3096 u44 44),(R (R Z4660 u48 48) u112 112)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6056 u70 70),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2214 u44 44),(R Z7031 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3265 63),(R (R (R Z4933 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5242 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1413,(R Z6398 u88 88),Z1413,Z1413⟩,⟨(R u49 Z2610 49),(R (R Z7518 u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3651⟩,⟨⟨Z498,(R (R Z5659 u48 48) u112 112),Z498,Z498⟩,⟨(R Z1814 u100 100),Z6619,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u118 Z2899 118),(R Z4012 u100 100)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5911 u94 94),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6825,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 Z3152 127),(R (R Z4774 u84 84) u100 100)⟩,⟨⟨(R Z1044 u22 22),(R Z6098 u70 70),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z7110,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,Z3320,(R (R Z5008 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1247,Z6146,Z1247,Z1247⟩,⟨(R u38 Z2353 38),Z7169,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3420⟩,⟨⟨Z353,(R (R Z5276 u84 84) u100 100),Z353,Z353⟩,⟨Z1503,Z6468,Z1503,Z1503⟩,⟨Z2678,(R Z7587 u94 94),Z2678,Z2678⟩,Z3756⟩,⟨⟨Z573,(R (R Z5743 u48 48) u112 112),Z573,Z573⟩,⟨Z1912,(R Z6713 u70 70),Z1912,Z1912⟩,(R Z2989 u26 26),(R Z4212 u84 84)⟩,⟨⟨(R u79 Z752 79),Z5994,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2121,(R (R Z6921 u70 70) u94 94),Z2121,Z2121⟩,(R u118 Z3214 118),(R (R Z4855 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5138 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6260,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z2400 u102 102) u112 112),Z7367,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3525⟩,⟨⟨(R Z404 u88 88),(R (R Z5460 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1629,(R Z6506 u94 94),Z1629,Z1629⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z7698 u94 94),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3831⟩,⟨⟨(R u15 Z622 15),(R (R Z5819 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2004,Z6744,Z2004,Z2004⟩,(R u127 Z3049 127),Z4464⟩,⟨⟨(R u79 Z792 79),(R Z6038 u70 70),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z2163 108),(R Z6981 u70 70),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3251 127),Z4910⟩⟩,⟨⟨⟨Z160,Z5192,Z160,Z160⟩,⟨Z1390,(R Z6367 u88 88),Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R Z7494 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618⟩,⟨⟨Z459,Z5607,Z459,Z459⟩,⟨Z1773,Z6590,Z1773,Z1773⟩,⟨Z2859,Z7819,Z2859,Z2859⟩,Z3875⟩,⟨⟨Z688,(R (R Z5864 u48 48) u112 112),Z688,Z688⟩,⟨(R u38 Z2033 38),(R Z6798 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u108 Z3109 108),(R (R Z4716 u48 48) u112 112)⟩,⟨⟨(R Z969 u81 81),(R Z6067 u70 70),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2223 108),Z7067,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3271 63),Z4979⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5247 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u90 Z1421 90),Z6414,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2624 113),(R Z7536 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3670⟩,⟨⟨Z512,(R Z5671 u100 100),Z512,Z512⟩,⟨(R u34 Z1821 34),Z6628,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u49 Z2920 49),Z4052⟩,⟨⟨(R u15 Z730 15),(R Z5955 u70 70),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2083,(R Z6835 u94 94),Z2083,Z2083⟩,(R u127 Z3163 127),(R Z4782 u84 84)⟩,⟨⟨Z1154,Z6108,Z1154,Z1154⟩,⟨Z2326,Z7115,Z2326,Z2326⟩,Z3351,(R (R (R Z5017 u48 48) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5090,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1260 u26 26),Z6155,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2365 38),(R (R Z7309 u88 88) u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3456⟩,⟨⟨Z372,(R Z5296 u84 84),Z372,Z372⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6478,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z7629,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3773⟩,⟨⟨(R Z590 u44 44),Z5750,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1922 u102 102),(R (R Z6720 u70 70) u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2997,(R Z4232 u84 84)⟩,⟨⟨(R u79 Z757 79),Z6003,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2131,(R (R (R Z6948 u70 70) u88 88) u94 94),Z2131,Z2131⟩,(R Z3226 u94 94),(R Z4863 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5146,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6292,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7379,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3557⟩,⟨⟨(R u1 Z415 1),(R (R Z5490 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6518 u94 94),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u63 Z2820 63),(R Z7715 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3848⟩,⟨⟨(R u79 Z646 79),(R (R Z5833 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2010,Z6767,Z2010,Z2010⟩,(R u127 Z3057 127),Z4544⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6043 u70 70) u85 85),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2169,(R Z7002 u70 70),Z2169,Z2169⟩,(R u127 Z3256 127),(R Z4922 u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5212 u84 84) u100 100),Z166,Z166⟩,⟨Z1399,(R Z6374 u88 88),Z1399,Z1399⟩,⟨(R u49 Z2543 49),(R Z7503 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3633⟩,⟨⟨(R Z483 u26 26),Z5636,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1789 u33 33),Z6600,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2883 u54 54),Z7841,(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3881⟩,⟨⟨Z694,(R (R Z5871 u48 48) u112 112),Z694,Z694⟩,⟨(R u38 Z2042 38),(R Z6803 u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u108 Z3116 108),Z4757⟩,⟨⟨Z978,(R Z6075 u70 70),Z978,Z978⟩,⟨Z2241,(R Z7083 u88 88),Z2241,Z2241⟩,(R u127 Z3294 127),Z4986⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5256 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1432 90),Z6426,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2635 113),(R Z7545 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩,⟨⟨(R u79 Z539 79),(R (R Z5698 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1828,Z6639,Z1828,Z1828⟩,(R u113 Z2943 113),(R Z4084 u100 100)⟩,⟨⟨(R u15 Z739 15),Z5966,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2099,Z6853,Z2099,Z2099⟩,Z3175,Z4806⟩,⟨⟨(R Z1180 u88 88),(R Z6116 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2330,Z7137,Z2330,Z2330⟩,Z3357,(R (R Z5038 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5099,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1267 90),Z6168,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2380,(R Z7317 u88 88),Z2380,Z2380⟩,Z3467⟩,⟨⟨Z378,(R (R (R Z5308 u48 48) u84 84) u112 112),Z378,Z378⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6490,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7660,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3797⟩,⟨⟨(R u108 Z604 108),(R (R (R Z5770 u48 48) u100 100) u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z6727 u70 70),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,(R u90 Z3004 90),Z4328⟩,⟨⟨(R u15 Z763 15),Z6015,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2136,(R (R Z6956 u70 70) u88 88),Z2136,Z2136⟩,(R u63 Z3239 63),(R (R Z4879 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5156 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1366,(R Z6346 u85 85),Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z7392,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3572⟩,⟨⟨(R u65 Z440 65),(R (R Z5504 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6530 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),Z7778,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3859⟩,⟨⟨(R u79 Z657 79),(R (R Z5847 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2022,Z6776,Z2022,Z2022⟩,Z3071,Z4628⟩,⟨⟨Z941,(R Z6050 u70 70),Z941,Z941⟩,⟨Z2181,(R Z7013 u70 70),Z2181,Z2181⟩,(R u127 Z3260 127),(R Z4929 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5235 u84 84),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1403,(R Z6380 u88 88),Z1403,Z1403⟩,⟨(R u49 Z2595 49),(R Z7508 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3642⟩,⟨⟨(R u90 Z488 90),(R (R Z5648 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1810,Z6607,Z1810,Z1810⟩,(R u118 Z2888 118),Z3976⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5890,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2055 u48 48),(R Z6818 u94 94),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u63 Z3127 63),(R Z4769 u84 84)⟩,⟨⟨Z988,(R Z6088 u70 70),Z988,Z988⟩,⟨(R u108 Z2284 108),(R Z7092 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R Z3316 u112 112),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1445 u84 84),(R Z6450 u94 94),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2663,(R Z7551 u88 88),Z2663,Z2663⟩,Z3699⟩,⟨⟨(R u79 Z550 79),(R Z5714 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1837,Z6659,Z1837,Z1837⟩,(R u113 Z2953 113),Z4140⟩,⟨⟨(R u79 Z744 79),(R Z5971 u85 85),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2108 u33 33),Z6868,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R Z3199 u54 54),(R (R Z4834 u48 48) u112 112)⟩,⟨⟨Z1190,(R Z6126 u94 94),Z1190,Z1190⟩,⟨Z2340,Z7151,Z2340,Z2340⟩,Z3395,Z5048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5061 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,Z6140,Z1201,Z1201⟩,⟨Z2345,Z7160,Z2345,Z2345⟩,Z3415⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6463,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2668,(R Z7563 u88 88),Z2668,Z2668⟩,Z3722⟩,⟨⟨Z562,Z5735,Z562,Z562⟩,⟨(R u38 Z1879 38),Z6698,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2965,Z4188⟩,⟨⟨(R u79 Z749 79),Z5982,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2115,(R Z6898 u70 70),Z2115,Z2115⟩,(R u118 Z3208 118),Z4848⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5128 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6246,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7340,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3519⟩,⟨⟨(R Z401 u70 70),Z5451,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1617,(R Z6500 u94 94),Z1617,Z1617⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7672,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3828⟩,⟨⟨(R u108 Z611 108),(R (R (R Z5783 u48 48) u100 100) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1977,(R Z6737 u94 94),Z1977,Z1977⟩,(R u63 Z3025 63),Z4440⟩,⟨⟨(R u79 Z787 79),Z6028,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u34 Z2153 34),(R Z6975 u70 70),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u127 Z3248 127),(R (R Z4899 u48 48) u112 112)⟩⟩,⟨⟨⟨Z155,(R (R Z5183 u48 48) u112 112),Z155,Z155⟩,⟨Z1382,(R Z6355 u88 88),Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R (R Z7410 u85 85) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615⟩,⟨⟨(R u65 Z450 65),Z5601,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6579,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u127 Z2850 127),Z7799,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩,⟨⟨Z671,(R (R Z5858 u48 48) u112 112),Z671,Z671⟩,⟨Z2029,(R Z6794 u88 88),Z2029,Z2029⟩,(R u108 Z3100 108),(R (R Z4680 u48 48) u112 112)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z6058 u70 70) u94 94),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 Z2217 108),(R Z7054 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3266 63),(R Z4934 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1414,(R Z6399 u88 88),Z1414,Z1414⟩,⟨(R u113 Z2621 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3658⟩,⟨⟨(R u90 Z501 90),Z5661,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1815 u100 100),Z6620,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2902,Z4020⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5918,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6826,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u127 Z3153 127),(R Z4777 u84 84)⟩,⟨⟨(R Z1046 u22 22),(R Z6099 u70 70),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z7111,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,Z3324,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5070 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1256 u26 26),Z6147,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2356 38),Z7171,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3432⟩,⟨⟨Z365,(R (R (R Z5288 u48 48) u84 84) u112 112),Z365,Z365⟩,⟨Z1504,Z6470,Z1504,Z1504⟩,⟨(R (R Z2694 u100 100) u114 114),Z7614,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3763⟩,⟨⟨Z579,(R (R Z5747 u48 48) u112 112),Z579,Z579⟩,⟨(R Z1918 u102 102),(R Z6715 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2990 u26 26),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u79 Z753 79),Z5996,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2122,(R Z6925 u70 70),Z2122,Z2122⟩,Z3215,Z4856⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5141,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6268,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2401,Z7370,Z2401,Z2401⟩,Z3539⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5461,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1630,(R Z6507 u94 94),Z1630,Z1630⟩,⟨Z2806,(R Z7702 u94 94),Z2806,Z2806⟩,Z3832⟩,⟨⟨(R u15 Z630 15),(R (R Z5824 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2006,Z6745,Z2006,Z2006⟩,(R u127 Z3050 127),Z4468⟩,⟨⟨(R Z810 u112 112),(R Z6039 u70 70),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u108 Z2165 108),(R (R Z6985 u70 70) u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3252 127),(R Z4911 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z5209 u84 84),Z161,Z161⟩,⟨Z1392,(R Z6368 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R Z7498 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3619⟩,⟨⟨Z472,(R (R (R Z5613 u48 48) u100 100) u112 112),Z472,Z472⟩,⟨(R Z1786 u33 33),Z6591,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2878,Z7829,Z2878,Z2878⟩,Z3878⟩,⟨⟨Z689,(R (R Z5865 u48 48) u112 112),Z689,Z689⟩,⟨(R u38 Z2034 38),(R Z6799 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u108 Z3111 108),(R (R Z4720 u48 48) u112 112)⟩,⟨⟨Z975,(R Z6068 u70 70),Z975,Z975⟩,⟨(R u108 Z2224 108),(R Z7070 u85 85),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3273 63),Z4980⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R Z5248 u84 84) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1423 90),Z6416,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2632 113),(R Z7539 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680⟩,⟨⟨(R u15 Z518 15),(R (R Z5683 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u34 Z1822 34),Z6631,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u49 Z2921 49),(R Z4056 u84 84)⟩,⟨⟨(R u15 Z731 15),(R Z5956 u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2087,(R Z6836 u94 94),Z2087,Z2087⟩,(R u127 Z3164 127),(R Z4783 u84 84)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z6110 u85 85),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2327,Z7117,Z2327,Z2327⟩,Z3352,(R Z5019 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1262 90),Z6158,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u38 Z2366 38),(R Z7311 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3458⟩,⟨⟨Z375,(R (R (R Z5299 u48 48) u84 84) u112 112),Z375,Z375⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6479,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z7640 u94 94),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3774⟩,⟨⟨(R u108 Z595 108),Z5752,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1923,(R Z6722 u70 70),Z1923,Z1923⟩,(R u90 Z2998 90),(R (R (R Z4240 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z759 15),Z6004,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2133,(R (R Z6951 u70 70) u88 88),Z2133,Z2133⟩,(R u63 Z3232 63),(R (R (R Z4864 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5149 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z6298 u85 85),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7380,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3559⟩,⟨⟨(R u1 Z426 1),Z5491,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1655 u94 94),(R Z6519 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2826 63),(R Z7727 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3849⟩,⟨⟨(R u79 Z647 79),(R (R Z5834 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2015,(R Z6768 u94 94),Z2015,Z2015⟩,(R u127 Z3061 127),(R Z4560 u100 100)⟩,⟨⟨Z917,(R (R Z6046 u70 70) u88 88),Z917,Z917⟩,⟨(R u108 Z2174 108),(R Z7006 u70 70),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3257 127),(R Z4924 u84 84)⟩⟩,⟨⟨⟨Z167,(R Z5215 u84 84),Z167,Z167⟩,⟨Z1400,(R Z6375 u88 88),Z1400,Z1400⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z7504 u88 88),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3637⟩,⟨⟨(R Z484 u26 26),(R (R Z5639 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1791 u33 33),Z6602,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2884,Z3883⟩,⟨⟨Z695,Z5875,Z695,Z695⟩,⟨(R u38 Z2043 38),(R Z6805 u88 88),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u108 Z3117 108),(R Z4758 u100 100)⟩,⟨⟨Z979,(R Z6079 u70 70),Z979,Z979⟩,⟨(R u108 Z2271 108),(R (R Z7084 u88 88) u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3295 127),(R (R Z4987 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5257 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1433 90),Z6428,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2636 113),(R Z7546 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3688⟩,⟨⟨(R u79 Z543 79),(R (R Z5704 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u34 Z1830 34),Z6643,(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u113 Z2946 113),(R (R Z4108 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),Z5967,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2104 u33 33),Z6859,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3177,(R (R Z4809 u48 48) u112 112)⟩,⟨⟨Z1187,Z6118,Z1187,Z1187⟩,⟨Z2331,Z7138,Z2331,Z2331⟩,Z3359,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5116,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u90 Z1268 90),(R Z6234 u85 85),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2381,(R Z7319 u88 88),Z2381,Z2381⟩,Z3498⟩,⟨⟨Z379,(R (R (R Z5309 u48 48) u84 84) u112 112),Z379,Z379⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6491,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7663,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3799⟩,⟨⟨(R u108 Z606 108),(R Z5771 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u38 Z1933 38),(R Z6728 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u90 Z3007 90),(R Z4332 u100 100)⟩,⟨⟨(R u15 Z764 15),Z6018,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u34 Z2141 34),(R (R Z6958 u70 70) u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u63 Z3241 63),(R (R Z4885 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5168 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R Z6347 u85 85),Z1369,Z1369⟩,⟨(R u49 Z2511 49),Z7396,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3575⟩,⟨⟨(R u65 Z441 65),(R (R Z5505 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),Z7779,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩,⟨⟨(R u79 Z658 79),(R (R Z5849 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2024,(R (R Z6779 u85 85) u88 88),Z2024,Z2024⟩,Z3082,(R (R Z4636 u48 48) u112 112)⟩,⟨⟨Z960,(R Z6052 u70 70),Z960,Z960⟩,⟨(R Z2187 u98 98),(R Z7018 u70 70),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3261 127),(R Z4930 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z5236 u84 84),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1404,(R Z6387 u88 88),Z1404,Z1404⟩,⟨(R u49 Z2596 49),(R Z7509 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3644⟩,⟨⟨Z489,(R (R Z5649 u48 48) u112 112),Z489,Z489⟩,⟨Z1811,Z6608,Z1811,Z1811⟩,Z2891,(R Z3984 u84 84)⟩,⟨⟨(R Z719 u70 70),(R Z5895 u85 85),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2066,Z6820,Z2066,Z2066⟩,(R u63 Z3128 63),(R Z4771 u84 84)⟩,⟨⟨Z989,(R Z6090 u70 70),Z989,Z989⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7094 u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3317,Z5001⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5265 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,Z6458,Z1447,Z1447⟩,⟨Z2664,(R Z7553 u88 88),Z2664,Z2664⟩,Z3703⟩,⟨⟨(R u79 Z551 79),(R Z5715 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1843 u44 44),Z6663,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2955 113),(R Z4152 u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z5974 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2109 u33 33),Z6878,(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3200,Z4836⟩,⟨⟨Z1191,Z6134,Z1191,Z1191⟩,⟨Z2341,Z7154,Z2341,Z2341⟩,Z3397,(R (R Z5051 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5062 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1202,Z6143,Z1202,Z1202⟩,⟨Z2347,Z7162,Z2347,Z2347⟩,Z3417⟩,⟨⟨(R u79 Z344 79),(R (R Z5274 u84 84) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1496 u94 94),Z6466,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2670,(R Z7565 u88 88),Z2670,Z2670⟩,Z3724⟩,⟨⟨Z565,Z5736,Z565,Z565⟩,⟨(R Z1897 u33 33),Z6699,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2977,(R Z4196 u84 84)⟩,⟨⟨(R u79 Z750 79),Z5984,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2116,(R Z6900 u70 70),Z2116,Z2116⟩,Z3209,(R Z4849 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5134 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6248,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2397 u112 112),(R Z7346 u94 94),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3521⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5454 u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1627,(R Z6503 u94 94),Z1627,Z1627⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7677,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3829⟩,⟨⟨Z612,(R (R (R Z5784 u48 48) u100 100) u112 112),Z612,Z612⟩,⟨Z2001,Z6739,Z2001,Z2001⟩,(R u63 Z3037 63),(R (R Z4456 u48 48) u112 112)⟩,⟨⟨(R u79 Z789 79),(R Z6031 u70 70),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u34 Z2154 34),(R Z6978 u70 70),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u127 Z3249 127),(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z5187 u48 48) u112 112),Z158,Z158⟩,⟨Z1388,(R (R Z6358 u88 88) u94 94),Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z7471 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3616⟩,⟨⟨(R u65 Z452 65),(R (R Z5604 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7800,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩,⟨⟨Z677,(R (R Z5859 u48 48) u112 112),Z677,Z677⟩,⟨Z2030,(R (R Z6795 u88 88) u94 94),Z2030,Z2030⟩,(R u108 Z3105 108),(R (R Z4696 u48 48) u112 112)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z6059 u70 70) u94 94),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u108 Z2218 108),Z7056,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3268 63),(R Z4935 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5244 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1415 u26 26),(R Z6400 u88 88),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2622 113),(R Z7532 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨(R u90 Z504 90),(R (R (R Z5668 u48 48) u100 100) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1817,Z6626,Z1817,Z1817⟩,(R Z2910 u88 88),Z4028⟩,⟨⟨(R u15 Z727 15),Z5931,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6830 u94 94),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3154 127),(R (R (R Z4780 u48 48) u84 84) u112 112)⟩,⟨⟨(R Z1048 u22 22),(R Z6100 u70 70),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,Z7112,Z2295,Z2295⟩,Z3325,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5071 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1257 u26 26),Z6148,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u38 Z2357 38),(R Z7307 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3434⟩,⟨⟨Z366,(R (R (R Z5294 u48 48) u84 84) u112 112),Z366,Z366⟩,⟨Z1510,Z6471,Z1510,Z1510⟩,⟨(R (R Z2695 u84 84) u114 114),Z7615,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3765⟩,⟨⟨Z582,(R (R Z5748 u48 48) u112 112),Z582,Z582⟩,⟨(R Z1919 u102 102),(R (R Z6717 u70 70) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2992,(R Z4224 u84 84)⟩,⟨⟨(R u79 Z754 79),Z6000,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,(R Z6929 u70 70),Z2125,Z2125⟩,(R u118 Z3217 118),Z4857⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5144 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1330 90),Z6272,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7374,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3542⟩,⟨⟨Z406,(R (R (R Z5469 u48 48) u100 100) u112 112),Z406,Z406⟩,⟨Z1631,(R Z6510 u94 94),Z1631,Z1631⟩,⟨(R u63 Z2814 63),(R Z7708 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3842⟩,⟨⟨(R u15 Z634 15),(R (R Z5828 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2007,Z6747,Z2007,Z2007⟩,(R u127 Z3051 127),(R (R Z4500 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6040 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2166 108),(R (R Z6989 u70 70) u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3253 127),(R (R Z4917 u48 48) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5210 u84 84),Z164,Z164⟩,⟨Z1393,(R Z6371 u88 88),Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R Z7500 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3620⟩,⟨⟨(R Z480 u26 26),(R Z5615 u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1787 u33 33),Z6598,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2880 u54 54),Z7831,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3879⟩,⟨⟨Z690,(R (R Z5869 u48 48) u112 112),Z690,Z690⟩,⟨Z2036,(R Z6800 u88 88),Z2036,Z2036⟩,(R u108 Z3113 108),(R Z4751 u84 84)⟩,⟨⟨Z976,(R Z6071 u70 70),Z976,Z976⟩,⟨(R u108 Z2225 108),(R Z7075 u85 85),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3291 127),(R Z4981 u100 100)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1424 90),Z6418,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2633 113),(R Z7542 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3682⟩,⟨⟨(R u15 Z519 15),(R (R Z5689 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1824,Z6632,Z1824,Z1824⟩,(R u49 Z2932 49),Z4064⟩,⟨⟨(R u15 Z734 15),Z5958,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2095,Z6849,Z2095,Z2095⟩,(R u127 Z3165 127),Z4802⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z6114 u88 88),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2328,(R Z7121 u94 94),Z2328,Z2328⟩,Z3353,(R Z5020 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1264 90),Z6159,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2367,(R Z7313 u88 88),Z2367,Z2367⟩,Z3460⟩,⟨⟨Z376,(R (R (R Z5303 u48 48) u84 84) u112 112),Z376,Z376⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6482,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z7653,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3793⟩,⟨⟨(R u108 Z600 108),(R (R (R Z5764 u48 48) u100 100) u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z6723 u70 70),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,(R u90 Z3001 90),(R Z4244 u84 84)⟩,⟨⟨(R u15 Z760 15),Z6007,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2134,(R (R Z6952 u70 70) u88 88),Z2134,Z2134⟩,(R u63 Z3234 63),(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5153 u48 48) u100 100) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R Z6302 u85 85),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7385,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3560⟩,⟨⟨(R u65 Z434 65),(R (R Z5499 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6522 u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 Z2834 127),Z7770,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩,⟨⟨(R u79 Z648 79),(R (R Z5839 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2016,Z6770,Z2016,Z2016⟩,(R u127 Z3062 127),(R (R (R Z4576 u48 48) u100 100) u112 112)⟩,⟨⟨Z922,(R (R Z6047 u70 70) u88 88),Z922,Z922⟩,⟨(R u108 Z2175 108),(R Z7009 u70 70),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3258 127),(R Z4926 u84 84)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5218 u48 48) u84 84) u112 112),Z172,Z172⟩,⟨Z1401,(R Z6378 u88 88),Z1401,Z1401⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z7505 u88 88),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3639⟩,⟨⟨(R Z485 u26 26),(R (R Z5643 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1808,Z6603,Z1808,Z1808⟩,(R Z2885 u54 54),Z3885⟩,⟨⟨Z704,(R Z5879 u70 70),Z704,Z704⟩,⟨(R u38 Z2046 38),Z6811,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3119,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z980,(R Z6080 u70 70),Z980,Z980⟩,⟨(R u108 Z2272 108),(R Z7088 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u127 Z3297 127),Z4989⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5258 u84 84) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1436 90),Z6438,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2645,(R Z7548 u88 88),Z2645,Z2645⟩,Z3690⟩,⟨⟨(R u79 Z544 79),Z5707,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u34 Z1831 34),Z6651,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u113 Z2947 113),Z4112⟩,⟨⟨(R u79 Z742 79),Z5968,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2105 u33 33),Z6865,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3184,Z4810⟩,⟨⟨Z1188,Z6122,Z1188,Z1188⟩,⟨Z2338,Z7142,Z2338,Z2338⟩,Z3375,(R (R Z5043 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z5123 u48 48) u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1287 u81 81),(R Z6238 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2384,(R Z7332 u94 94),Z2384,Z2384⟩,Z3500⟩,⟨⟨Z386,(R Z5310 u84 84),Z386,Z386⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6492,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),Z7664,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩,⟨⟨(R u108 Z607 108),(R Z5772 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6732,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,(R u90 Z3010 90),(R (R Z4356 u48 48) u112 112)⟩,⟨⟨(R u15 Z766 15),Z6019,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z2144 34),(R Z6970 u70 70),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u63 Z3242 63),(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨Z139,Z5169,Z139,Z139⟩,⟨Z1370,(R Z6350 u88 88),Z1370,Z1370⟩,⟨(R u49 Z2515 49),(R (R Z7399 u85 85) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3578⟩,⟨⟨(R u65 Z446 65),Z5587,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6574,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),Z7781,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨(R u79 Z659 79),Z5850,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2025,(R Z6786 u85 85),Z2025,Z2025⟩,Z3086,Z4640⟩,⟨⟨Z961,(R Z6054 u70 70),Z961,Z961⟩,⟨Z2189,(R Z7019 u70 70),Z2189,Z2189⟩,(R u127 Z3263 127),(R Z4931 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R Z5237 u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1411,(R Z6390 u88 88),Z1411,Z1411⟩,⟨(R u49 Z2597 49),(R Z7511 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3647⟩,⟨⟨(R u90 Z491 90),Z5650,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1812 u100 100),Z6615,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u118 Z2896 118),Z3992⟩,⟨⟨(R Z720 u94 94),Z5903,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6821,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u63 Z3140 63),(R Z4772 u84 84)⟩,⟨⟨Z990,(R Z6091 u70 70),Z990,Z990⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z7100,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,Z3318,(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5266 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,Z6459,Z1452,Z1452⟩,⟨Z2665,(R Z7554 u88 88),Z2665,Z2665⟩,Z3706⟩,⟨⟨(R u79 Z555 79),(R Z5716 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1873 38),Z6670,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2956 113),Z4160⟩,⟨⟨(R u79 Z746 79),(R Z5975 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2110,(R (R Z6887 u70 70) u88 88),Z2110,Z2110⟩,(R Z3201 u54 54),Z4838⟩,⟨⟨Z1192,Z6136,Z1192,Z1192⟩,⟨Z2342,Z7155,Z2342,Z2342⟩,Z3399,(R (R Z5052 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z5063 u84 84) u100 100),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1235,Z6144,Z1235,Z1235⟩,⟨Z2348,Z7167,Z2348,Z2348⟩,Z3418⟩,⟨⟨(R u79 Z346 79),(R (R Z5275 u84 84) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6467,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2671,Z7577,Z2671,Z2671⟩,Z3735⟩,⟨⟨Z567,(R (R Z5739 u48 48) u112 112),Z567,Z567⟩,⟨Z1911,Z6706,Z1911,Z1911⟩,(R Z2987 u26 26),(R Z4204 u84 84)⟩,⟨⟨(R u79 Z751 79),(R Z5986 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2119,(R Z6920 u70 70),Z2119,Z2119⟩,(R u118 Z3211 118),Z4852⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1324 90),(R Z6250 u94 94),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7350 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3524⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5457,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1628,(R Z6504 u94 94),Z1628,Z1628⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7682,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3830⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5785 u48 48) u100 100) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2002,Z6741,Z2002,Z2002⟩,(R u127 Z3045 127),Z4460⟩,⟨⟨(R u79 Z790 79),(R Z6032 u70 70),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u34 Z2156 34),(R Z6979 u70 70),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u127 Z3250 127),Z4909⟩⟩,⟨⟨⟨Z159,(R (R Z5189 u48 48) u112 112),Z159,Z159⟩,⟨Z1389,(R Z6366 u88 88),Z1389,Z1389⟩,⟨(R u113 Z2532 113),(R Z7489 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3617⟩,⟨⟨Z455,Z5606,Z455,Z455⟩,⟨Z1770,Z6587,Z1770,Z1770⟩,⟨Z2855,Z7812,Z2855,Z2855⟩,Z3874⟩,⟨⟨Z683,(R (R Z5863 u48 48) u112 112),Z683,Z683⟩,⟨(R u38 Z2031 38),(R Z6797 u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u108 Z3107 108),(R (R Z4712 u48 48) u112 112)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z6060 u70 70) u94 94),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u108 Z2219 108),Z7062,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3269 63),(R (R Z4962 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5245 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1418 u26 26),Z6402,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2623 113),(R Z7535 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3663⟩,⟨⟨(R Z507 u66 66),(R Z5669 u100 100),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u34 Z1819 34),Z6627,(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2912,(R (R Z4036 u48 48) u112 112)⟩,⟨⟨(R u15 Z728 15),Z5943,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6832 u94 94),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u127 Z3162 127),(R Z4781 u84 84)⟩,⟨⟨Z1130,Z6106,Z1130,Z1130⟩,⟨Z2319,Z7114,Z2319,Z2319⟩,Z3327,(R Z5014 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5072 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1259 u26 26),Z6154,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,(R Z7308 u88 88),Z2358,Z2358⟩,Z3437⟩,⟨⟨Z369,(R Z5295 u84 84),Z369,Z369⟩,⟨Z1516,Z6472,Z1516,Z1516⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z7617,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3767⟩,⟨⟨(R Z588 u44 44),(R (R Z5749 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1920 u102 102),(R Z6719 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u90 Z2995 90),(R Z4228 u84 84)⟩,⟨⟨(R u79 Z755 79),Z6002,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2130,(R (R Z6947 u70 70) u88 88),Z2130,Z2130⟩,(R u118 Z3220 118),Z4858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5145,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6291,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7376,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3553⟩,⟨⟨(R u1 Z414 1),(R (R Z5484 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6512 u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u63 Z2815 63),(R Z7714 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩,⟨⟨(R u79 Z645 79),(R (R Z5832 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2009,(R Z6765 u88 88),Z2009,Z2009⟩,(R u127 Z3056 127),(R (R Z4540 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6042 u70 70) u85 85),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2168,(R (R Z6991 u70 70) u94 94),Z2168,Z2168⟩,(R u127 Z3254 127),Z4920⟩⟩,⟨⟨⟨Z165,(R Z5211 u84 84),Z165,Z165⟩,⟨Z1394,(R Z6373 u88 88),Z1394,Z1394⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7501 u88 88) u94 94),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3632⟩,⟨⟨(R Z482 u26 26),(R (R Z5628 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1788 u33 33),Z6599,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2882 u54 54),Z7839,(R Z2882 u54 54),(R Z2882 u54 54)⟩,Z3880⟩,⟨⟨Z691,(R (R Z5870 u48 48) u112 112),Z691,Z691⟩,⟨Z2040,(R Z6802 u88 88),Z2040,Z2040⟩,(R u108 Z3114 108),Z4756⟩,⟨⟨Z977,(R Z6072 u70 70),Z977,Z977⟩,⟨Z2229,(R Z7081 u85 85),Z2229,Z2229⟩,(R u127 Z3292 127),Z4984⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5255 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1430,Z6424,Z1430,Z1430⟩,⟨(R u113 Z2634 113),(R Z7543 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3683⟩,⟨⟨(R u15 Z531 15),(R (R Z5694 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1825,Z6638,Z1825,Z1825⟩,(R u113 Z2940 113),Z4072⟩,⟨⟨(R u15 Z737 15),Z5960,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2096,Z6852,Z2096,Z2096⟩,(R u127 Z3166 127),(R Z4803 u100 100)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z6115 u88 88),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2329,(R Z7125 u94 94),Z2329,Z2329⟩,Z3355,(R (R Z5032 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z5098 u48 48) u112 112),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u90 Z1265 90),Z6166,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2368 38),(R Z7314 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3464⟩,⟨⟨Z377,(R (R (R Z5307 u48 48) u84 84) u112 112),Z377,Z377⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6483,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7657,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3794⟩,⟨⟨(R u108 Z601 108),(R Z5769 u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z6724 u70 70),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,Z3003,Z4320⟩,⟨⟨(R u15 Z761 15),Z6008,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R (R Z6955 u70 70) u88 88),Z2135,Z2135⟩,(R u63 Z3235 63),(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5154 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,(R Z6338 u85 85),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7387,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3561⟩,⟨⟨(R u65 Z437 65),(R (R Z5503 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1657 u88 88),(R Z6523 u94 94),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2837 127),Z7775,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3858⟩,⟨⟨(R u79 Z656 79),(R (R Z5843 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2019,Z6772,Z2019,Z2019⟩,(R u127 Z3063 127),(R Z4580 u100 100)⟩,⟨⟨Z940,(R (R Z6048 u70 70) u88 88),Z940,Z940⟩,⟨(R u108 Z2178 108),(R Z7012 u70 70),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3259 127),(R (R Z4927 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z5219 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1402,(R Z6379 u88 88),Z1402,Z1402⟩,⟨Z2594,(R Z7506 u88 88),Z2594,Z2594⟩,Z3641⟩,⟨⟨Z486,(R (R Z5647 u48 48) u112 112),Z486,Z486⟩,⟨Z1809,Z6604,Z1809,Z1809⟩,(R u118 Z2886 118),(R Z3934 u100 100)⟩,⟨⟨Z710,Z5883,Z710,Z710⟩,⟨Z2049,Z6817,Z2049,Z2049⟩,Z3124,Z4767⟩,⟨⟨Z987,(R Z6087 u70 70),Z987,Z987⟩,⟨(R u108 Z2278 108),(R Z7091 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3299 127),Z4991⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z5261 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1439,Z6446,Z1439,Z1439⟩,⟨Z2647,(R Z7549 u88 88),Z2647,Z2647⟩,Z3697⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5713 u48 48) u100 100) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u34 Z1834 34),Z6652,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R u113 Z2952 113),(R Z4124 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z5970 u85 85),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2107 u33 33),Z6866,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3196,Z4827⟩,⟨⟨Z1189,Z6124,Z1189,Z1189⟩,⟨Z2339,Z7144,Z2339,Z2339⟩,Z3392,(R (R Z5047 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5125,Z88,Z88⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6242,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2393,Z7334,Z2393,Z2393⟩,Z3503⟩,⟨⟨Z397,Z5447,Z397,Z397⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6498 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z7669,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3823⟩,⟨⟨(R u108 Z609 108),(R (R (R Z5775 u48 48) u100 100) u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z6734 u88 88),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,(R Z3012 u114 114),Z4360⟩,⟨⟨(R u79 Z785 79),Z6026,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u34 Z2145 34),(R Z6973 u70 70),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u63 Z3244 63),(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5174 u48 48) u112 112),Z141,Z141⟩,⟨Z1375,(R Z6352 u88 88),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R (R Z7404 u85 85) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3585⟩,⟨⟨(R u65 Z447 65),(R (R Z5594 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z6575,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u127 Z2847 127),Z7791,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3863⟩,⟨⟨(R u79 Z660 79),(R (R Z5853 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2027,(R Z6790 u85 85),Z2027,Z2027⟩,(R Z3094 u44 44),Z4644⟩,⟨⟨Z963,(R Z6055 u70 70),Z963,Z963⟩,⟨(R Z2212 u44 44),(R Z7021 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3264,(R Z4932 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R Z5240 u84 84),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1412,(R Z6391 u88 88),Z1412,Z1412⟩,⟨(R u49 Z2598 49),(R (R Z7515 u88 88) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3649⟩,⟨⟨(R u90 Z497 90),(R Z5653 u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1813 u100 100),Z6616,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u118 Z2897 118),Z4000⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5907,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6822,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u127 Z3151 127),(R Z4773 u84 84)⟩,⟨⟨Z1037,(R Z6092 u70 70),Z1037,Z1037⟩,⟨(R (R u108 Z2291 108) u112 112),Z7109,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3319,Z5005⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5267 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1492,Z6460,Z1492,Z1492⟩,⟨Z2666,(R Z7556 u88 88),Z2666,Z2666⟩,Z3716⟩,⟨⟨(R u79 Z556 79),(R (R Z5728 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1874 38),Z6671,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u113 Z2958 113),(R (R Z4176 u48 48) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z5976 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2112,(R Z6889 u70 70),Z2112,Z2112⟩,(R Z3202 u54 54),(R Z4839 u100 100)⟩,⟨⟨Z1199,Z6138,Z1199,Z1199⟩,⟨Z2343,Z7157,Z2343,Z2343⟩,Z3412,(R Z5058 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21648 ok21648)
