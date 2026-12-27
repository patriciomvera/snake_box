import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s28170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939170862) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 630578720997998600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 909407) (lf 127556503371880) (lf 909407) (lf 909407))) (node (node (lf 13490004103) (lf 109955995140131) (lf 13490004103) (lf 13490004103)) (node (lf 33538661834789) (lf 1116978477548830748) (lf 33538661834789) (lf 33538661834789)) (node (lf 942183) (lf 122608701292594) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 129756465823780) (lf 3440927) (lf 3440927))) (node (node (lf 702645114753925252) (lf 123156241973344) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7010609527555859234970) (lf 102262098051124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742763) (lf 6789203534629336137736) (lf 7315742763) (lf 7315742763)) (node (lf 3539279) (lf 1044942878306795580) (lf 3539279) (lf 3539279))) (node (node (lf 1279055281669775386) (lf 138546787221520) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1646665) (lf 1135009369000869946) (lf 1646665) (lf 1646665)) (node (lf 16712130775) (lf 115461875400716) (lf 16712130775) (lf 16712130775)) (lf 13086752784))) (node (node (node (lf 1335431) (lf 100060054863924) (lf 1335431) (lf 1335431)) (node (lf 1368201) (lf 981870486713909276) (lf 1368201) (lf 1368201)) (node (lf 991257) (lf 105012755988492) (lf 991257) (lf 991257)) (node (lf 8658067577) (lf 120957419438116) (lf 8658067577) (lf 8658067577))) (node (node (lf 13624254603) (lf 136350381572160) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 1135007169977434158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929278100447367282850) (lf 14765555807) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 1062970469479448614) (lf 3195179) (lf 3195179))) (node (node (lf 12282175639) (lf 1008889885857349648) (lf 12282175639) (lf 12282175639)) (node (lf 11658900734477227950108) (lf 109958679560244) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68727060930661) (lf 8560136001704948105224) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195235) (lf 14765670596) (lf 3195235) (lf 3195235))) (node (node (lf 6936696433977169445004) (lf 1008889885857529880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081294923) (lf 1117005965339246656) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032761) (lf 103364025614372) (lf 8121032761) (lf 8121032761)) (lf 138549404860432))) (node (node (node (lf 13221601413) (lf 123151745310772) (lf 13221601413) (lf 13221601413)) (node (lf 1548459) (lf 819740899189112860) (lf 1548459) (lf 1548459)) (node (lf 120410684874907) (lf 14094426260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 1044932977064558628) (lf 3195139) (lf 3195139))) (node (node (lf 85771370446980) (lf 119859854393420) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813337) (lf 1008916274136809518) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986798663) (lf 1062977062656868447) (lf 7986798663) (lf 7986798663)) (node (lf 3178809) (lf 7453331380370105925682) (lf 3178809) (lf 3178809))) (node (node (lf 101715094462601) (lf 123151745138704) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806492703664705601592) (lf 1117015860944044084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70926084186217) (lf 747678911399510028) (lf 70926084186217) (lf 70926084186217)) (lf 3457393)) (node (node (lf 1319063) (lf 819738699360550936) (lf 1319063) (lf 1319063)) (node (lf 182526178598924) (lf 1135017065582264392) (lf 182526178598924) (lf 182526178598924)) (node (lf 16980599027) (lf 1062940781457539110) (lf 16980599027) (lf 16980599027)) (lf 981891931351760920))) (node (node (node (lf 11208417415) (lf 100066497790006) (lf 11208417415) (lf 11208417415)) (node (lf 32439284424723) (lf 900805692481929244) (lf 32439284424723) (lf 32439284424723)) (node (lf 794719) (lf 14764728356) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 1062952873400696868) (lf 3293453) (lf 3293453))) (node (node (lf 1224996691971768328) (lf 1135020366734786638) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1531963) (lf 138546787516462) (lf 1531963) (lf 1531963)) (node (lf 66528037642313) (lf 115458654142472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 8560199075189475590194) (lf 3211591) (lf 3211591))) (node (node (lf 6107127827) (lf 100059853537296) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 9150548930943806783542) (lf 1630279) (lf 1630279)) (node (lf 1024121) (lf 1044912086343516172) (lf 1024121) (lf 1024121)) (lf 3408255)) (node (node (lf 4362346521) (lf 1116976278525181976) (lf 4362346521) (lf 4362346521)) (node (lf 15034073288) (lf 1117010363385823308) (lf 15034073288) (lf 15034073288)) (node (lf 141304224653533) (lf 891813891221798968) (lf 141304224653533) (lf 141304224653533)) (lf 900827138327379996)))) (node (node (node (node (lf 548869) (lf 13086752814) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 1008889886931681304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 991319) (lf 860285394489851912) (lf 991319) (lf 991319)) (node (lf 2105583) (lf 115462278119498) (lf 2105583) (lf 2105583))) (node (node (lf 13490135177) (lf 10939367488) (lf 13490135177) (lf 13490135177)) (node (lf 4094107701) (lf 4295393326) (lf 4094107701) (lf 4094107701)) (node (lf 1990885) (lf 846777891391242296) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 6789203551122010554406) (lf 3178789) (lf 3178789))) (node (node (lf 85771907383428) (lf 136350381572208) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 5100798004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040960235) (lf 7453286321284087955464) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 1044950574888190012) (lf 3359067) (lf 3359067))) (node (node (lf 86322065875085) (lf 1117015860944044048) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028745) (lf 109956263641152) (lf 7047028745) (lf 7047028745)) (node (lf 16577781975) (lf 8560181039900245147660) (lf 16577781975) (lf 16577781975)) (lf 13086851088))) (node (node (node (lf 1597579) (lf 4496818228) (lf 1597579) (lf 1597579)) (node (lf 1908921) (lf 819740897712701468) (lf 1908921) (lf 1908921)) (node (lf 8120770585) (lf 891789698409218060) (lf 8120770585) (lf 8120770585)) (node (lf 8658034801) (lf 846770192460890148) (lf 8658034801) (lf 8658034801))) (node (node (lf 13624369291) (lf 963880284506996808) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 927843783054671918) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258149) (lf 129755526299743) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 6936804527508742930474) (lf 3326251) (lf 3326251))) (node (node (lf 12282159239) (lf 85764994203664) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 123151745384500) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429734148749317144652) (lf 120959433506824) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178857) (lf 129757137633388) (lf 3178857) (lf 3178857))) (node (node (lf 8117414155484147122316) (lf 819738698689445912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233316286277107722) (lf 1117012562409111616) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1153058410315186360) (lf 14094073892) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 107212584681496))) (node (node (node (lf 1006706695) (lf 136347495333923) (lf 1006706695) (lf 1006706695)) (node (lf 1941693) (lf 837755297698627612) (lf 1941693) (lf 1941693)) (node (lf 9224371956933029675162) (lf 129752305074271) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 891813885987192868) (lf 3293443) (lf 3293443))) (node (node (lf 3154255887) (lf 10939662412) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 123151745384494) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577798375) (lf 6936606350433440595976) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 891820490304831538) (lf 3440955) (lf 3440955))) (node (node (lf 101715631349897) (lf 100059182432272) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 1135043453861691444) (lf 581699) (lf 581699)) (node (lf 1657395039200723052) (lf 107762072780812) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178869)) (node (node (lf 1269903) (lf 9150404799263056248856) (lf 1269903) (lf 1269903)) (node (lf 13893198023) (lf 981894677446475848) (lf 13893198023) (lf 13893198023)) (node (lf 16846315739) (lf 1044928581971279914) (lf 16846315739) (lf 16846315739)) (lf 107212585173016))) (node (node (node (lf 1122313) (lf 107214866481210) (lf 1122313) (lf 1122313)) (node (lf 92487031319406406267060242) (lf 9298059818845317169180) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1843423) (lf 129755190755364) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 14765555748) (lf 3490065) (lf 3490065))) (node (node (lf 1234013787435221011) (lf 1008923977362178134) (lf 1234013787435221011) (lf 1234013787435221011)) (node (lf 67624059232299) (lf 900819985864507444) (lf 67624059232299) (lf 67624059232299)) (node (lf 13282196226605860028488) (lf 828737101985251336) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162443) (lf 882808893406150712) (lf 3162443) (lf 3162443))) (node (node (lf 10537361547) (lf 109955995140112) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 900822184887844922) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1024101) (lf 6789203536828359393292) (lf 1024101) (lf 1024101)) (lf 3539327)) (node (node (lf 6510092321) (lf 8265042148516679974936) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 136347495825484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153060609606910140) (lf 1044936278552674360) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 107212853313564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745138723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9298275989428408090648) (lf 56628540203047) (lf 56628540203047)) (node (lf 8120885321) (lf 891787499385962504) (lf 8120885321) (lf 8120885321)) (node (lf 2056383) (lf 129756466151532) (lf 2056383) (lf 2056383))) (node (node (lf 2885787659) (lf 113262784528448) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 117653515960366) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 1044938474623066172) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 882806693174902822) (lf 3309861) (lf 3309861))) (node (node (lf 1677910023) (lf 1135043458626453624) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311931) (lf 123151745286196) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943819) (lf 6936804508817045258248) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 115462010077254) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 702645112269930520) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012103) (lf 1117002666804314176) (lf 15638012103) (lf 15638012103)) (node (lf 2039929) (lf 8707773006888699510796) (lf 2039929) (lf 2039929)) (lf 117660831105040))) (node (node (node (lf 1089541) (lf 5100822580) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 85767007666204) (lf 1400875) (lf 1400875)) (node (lf 1558312547588464666) (lf 9932890148) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 8657969217) (lf 1062942977795899428) (lf 8657969217) (lf 8657969217))) (node (node (lf 15944059559947) (lf 1117002671837872200) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968320663) (lf 1135009369000722478) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906709733) (lf 120959567388742) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 1044942877098836010) (lf 3506479) (lf 3506479))) (node (node (lf 1253401) (lf 900805692213133328) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 113257214492724) (lf 532543) (lf 532543)) (node (lf 138554371817700) (lf 945864782526332936) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178861) (lf 1044956073117417542) (lf 3178861) (lf 3178861))) (node (node (lf 221207) (lf 83567984410648) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 1135030259721961536) (lf 129206509461643) (lf 129206509461643)) (node (lf 140754200363192) (lf 765703206050545702) (lf 140754200363192) (lf 140754200363192)) (lf 89620398735384))) (node (node (node (lf 2617434119) (lf 138546787024931) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709890977949) (lf 103360468844580) (lf 123709890977949) (lf 123709890977949)) (node (lf 3383707) (lf 1044936275599491108) (lf 3383707) (lf 3383707))) (node (node (lf 13892706439) (lf 136352529055820) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 1117005965339246638) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 1044942877635706930) (lf 3375425) (lf 3375425))) (node (node (lf 828746454143238280) (lf 5100699664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 100063074844726) (lf 1663171) (lf 1663171)) (node (lf 942131) (lf 1044916486806503436) (lf 942131) (lf 942131)) (lf 3187075)) (node (node (lf 1564823) (lf 9297996766251510611992) (lf 1564823) (lf 1564823)) (node (lf 13893165199) (lf 9298167929425630068808) (lf 13893165199) (lf 13893165199)) (node (lf 16846119099) (lf 891810592686915634) (lf 16846119099) (lf 16846119099)) (lf 1135014318682636312))) (node (node (node (lf 40133852274697) (lf 963872585778118714) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213598867) (lf 85769423781916) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843297) (lf 115461540069414) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 120959567183908) (lf 3490073) (lf 3490073))) (node (node (lf 14161191059) (lf 1117010368419266646) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 100063074762804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904835899593) (lf 909801896485879816) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342667) (lf 115461875761208) (lf 3342667) (lf 3342667))) (node (node (lf 14698111123) (lf 138546787123216) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 1116994970222854202) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023543) (lf 990889783952031756) (lf 2023543) (lf 2023543)) (lf 136350381572163)) (node (node (lf 123156108116120) (lf 927825091357147160) (lf 123156108116120) (lf 123156108116120)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 1153060608667254972) (lf 909830488754569276) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 981874339434151964)))) (node (node (node (node (lf 1335429) (lf 10939662382) (lf 1335429) (lf 1335429)) (node (lf 12282290311) (lf 85766202310684) (lf 12282290311) (lf 12282290311)) (node (lf 991329) (lf 1044940126038065160) (lf 991329) (lf 991329)) (node (lf 1958111) (lf 765703198936973348) (lf 1958111) (lf 1958111))) (node (node (lf 5033517067) (lf 123156241842240) (lf 5033517067) (lf 5033517067)) (node (lf 65424767508503) (lf 138546787024942) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925315) (lf 111063829307466) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 115461875613734) (lf 3227943) (lf 3227943))) (node (node (lf 5838659603) (lf 83567178874896) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 109956263641140) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224444023324234301610) (lf 8560117987306438590472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490145) (lf 115462278512714) (lf 3490145) (lf 3490145))) (node (node (lf 103914386137229) (lf 83567179055128) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595131529) (lf 123151745384512) (lf 128106595131529) (lf 128106595131529)) (node (lf 991337) (lf 91269397528612) (lf 991337) (lf 991337)) (lf 123158389325840))) (node (node (node (lf 9463472261) (lf 117660831105076) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 85769423585308) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439131) (lf 103364025901116) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 891810587452260388) (lf 17249018081) (lf 17249018081))) (node (node (lf 9887797105876965343236) (lf 113254932774947) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651826838) (lf 136347495432238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 1062960575552520266) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 990893085037101106) (lf 3227955) (lf 3227955))) (node (node (lf 3825410057) (lf 1134992876326060048) (lf 3825410057) (lf 3825410057)) (node (lf 1564859) (lf 1135024762163740724) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 1044956068956667912) (lf 7449731119) (lf 7449731119)) (node (lf 3342701) (lf 8707908148962381332554) (lf 3342701) (lf 3342701))) (node (node (lf 516111) (lf 1008889885857579032) (lf 516111) (lf 516111)) (node (lf 1053962173196812426) (lf 981894675969966152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389615675) (lf 891803995617148966) (lf 8389615675) (lf 8389615675)) (lf 107212584878104))) (node (node (node (lf 11208302727) (lf 100066497396790) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 1008892084880932892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123160135155868) (lf 108858027065380) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293449) (lf 909830483788398628) (lf 3293449) (lf 3293449))) (node (node (lf 10035172900632860393480) (lf 981897979403911246) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 123152819290158) (lf 16711622839) (lf 16711622839)) (node (lf 9076870068535266164902) (lf 828743704423890952) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 990900781618610226) (lf 3506497) (lf 3506497))) (node (node (lf 1946378259) (lf 123151745187856) (lf 1946378259) (lf 1946378259)) (node (lf 109964384813188) (lf 9150485880549023481910) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846315731) (lf 107761535057932) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 2214830097) (lf 963853888912883736) (lf 2214830097) (lf 2214830097)) (node (lf 15034073288) (lf 113257214492748) (lf 15034073288) (lf 15034073288)) (node (lf 8389500989) (lf 1044932980017791026) (lf 8389500989) (lf 8389500989)) (lf 837759151358033948))) (node (node (node (lf 9740205143286557491204) (lf 102265521045562) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1089973376418857106) (lf 963856089681149980) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1153045214564941984) (lf 846774592856358962) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 1044946171204288548) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 1117012565295038554) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 900822184887795764) (lf 138001394393267) (lf 138001394393267)) (node (lf 1117020816129425608) (lf 1062924286098178056) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359055) (lf 891820490975920188) (lf 3359055) (lf 3359055))) (node (node (lf 8043618171440365453450) (lf 1135017065582231568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 9150485882748046737466) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986896951) (lf 882808890453360652) (lf 7986896951) (lf 7986896951)) (lf 10939170832)) (node (node (lf 352291) (lf 83570400526360) (lf 352291) (lf 352291)) (node (lf 135804116066455) (lf 1117015860944175200) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 1062952876085444668) (lf 1056863) (lf 1056863)) (lf 1116982328255512604))))) (node (node (node (node (node (lf 90117) (lf 100066497314862) (lf 90117) (lf 90117)) (node (lf 1315079680977813508) (lf 963853890657894424) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 9076798001593970114710) (lf 81372988039176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 129755526627436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268778629) (lf 109962102112320) (lf 10268778629) (lf 10268778629)) (node (lf 4094074931) (lf 9298275991627431346204) (lf 4094074931) (lf 4094074931)) (node (lf 106994141370981130044981282) (lf 891817741525762098) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 127558113624100) (lf 3473695) (lf 3473695))) (node (node (lf 702645114753925252) (lf 123158389456992) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029098) (lf 1116994970222805044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449960491) (lf 6936777487219280986120) (lf 7449960491) (lf 7449960491)) (node (lf 3178841) (lf 1062957276816310332) (lf 3178841) (lf 3178841))) (node (node (lf 10478020867438799962124) (lf 981897974504865808) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047028807) (lf 9150593969139103825978) (lf 7047028807) (lf 7047028807)) (node (lf 16712130743) (lf 120959433539596) (lf 16712130743) (lf 16712130743)) (lf 109962102112272))) (node (node (node (lf 1597575) (lf 102265520603188) (lf 1597575) (lf 1597575)) (node (lf 1908903) (lf 1008892084880785436) (lf 1908903) (lf 1908903)) (node (lf 8120967241) (lf 860285394758287372) (lf 8120967241) (lf 8120967241)) (node (lf 8658067569) (lf 1044926379994693668) (lf 8658067569) (lf 8658067569))) (node (node (lf 11476787339) (lf 138549404860480) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 102258876825646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 127556503724136) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 6789203553321033809962) (lf 3244331) (lf 3244331))) (node (node (lf 14429659287) (lf 83570400100368) (lf 14429659287) (lf 14429659287)) (node (lf 11658900736126696718364) (lf 1135017065582231604) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 62129722662989) (lf 8707709954294892953608) (lf 62129722662989) (lf 62129722662989)) (node (lf 3228003) (lf 127557443289192) (lf 3228003) (lf 3228003))) (node (node (lf 8117288054694580748428) (lf 83570400280600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979623499) (lf 1008923970718318656) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905775456441) (lf 13154549796) (lf 136905775456441) (lf 136905775456441)) (lf 878287699444989976))) (node (node (node (lf 13221666949) (lf 123158389325876) (lf 13221666949) (lf 13221666949)) (node (lf 1400973) (lf 9297978754052024352796) (lf 1400973) (lf 1400973)) (node (lf 138003407855771) (lf 14094073951) (lf 138003407855771) (lf 138003407855771)) (node (lf 3219847) (lf 1062947375842476068) (lf 3219847) (lf 3219847))) (node (node (lf 1171471) (lf 123156241842252) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 109958679560238) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986798631) (lf 666609719791681544) (lf 7986798631) (lf 7986798631)) (node (lf 3211577) (lf 990895284060389426) (lf 3211577) (lf 3211577))) (node (node (lf 88520954912905) (lf 7516569616) (lf 88520954912905) (lf 88520954912905)) (node (lf 96718788228421268288241696) (lf 1135030259721961524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323242088) (lf 801722106928054284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023)) (node (node (lf 1319055) (lf 7379517368183718068248) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 8265105225299742343240) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 801734202092830762) (lf 16980599019) (lf 16980599019)) (lf 1008895936929988632))) (node (node (node (lf 13355901063) (lf 1116992774085738550) (lf 13355901063) (lf 13355901063)) (node (lf 63225878437907) (lf 7896107269240841109532) (lf 63225878437907) (lf 63225878437907)) (node (lf 778331) (lf 127556167467044) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 108864805060644) (lf 3375377) (lf 3375377))) (node (node (lf 1204243) (lf 1135020368882270286) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 1135043453861691438) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282160193960349040712) (lf 1044916486538067976) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227975) (lf 120960373375026) (lf 3227975) (lf 3227975))) (node (node (lf 3959644171) (lf 1116992771199516688) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 9150593966940080570422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389599285) (lf 1062926485121433612) (lf 8389599285) (lf 8389599285)) (lf 3441023)) (node (node (lf 6509830169) (lf 1134990677303099416) (lf 6509830169) (lf 6509830169)) (node (lf 1835208) (lf 1117012562409111628) (lf 1835208) (lf 1835208)) (node (lf 141304224522429) (lf 909828289731313720) (lf 141304224522429) (lf 141304224522429)) (lf 85767007526940)))) (node (node (node (node (lf 155655) (lf 109962102112302) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 9150593950447406153752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 712729) (lf 107764958429192) (lf 712729) (lf 712729)) (node (lf 2105535) (lf 1044946174157324362) (lf 2105535) (lf 2105535))) (node (node (lf 900803497552822404) (lf 5100822592) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825639461) (lf 109955995041838) (lf 3825639461) (lf 3825639461)) (node (lf 1876163) (lf 107764958822456) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 6936777503711955402790) (lf 3195173) (lf 3195173))) (node (node (lf 85772108734596) (lf 136352529055856) (lf 85772108734596) (lf 85772108734596)) (node (lf 1548349) (lf 113254932676660) (lf 1548349) (lf 1548349)) (node (lf 16846266603) (lf 945853787409891336) (lf 16846266603) (lf 16846266603)) (node (lf 3391835) (lf 1044956072446328892) (lf 3391835) (lf 3391835))) (node (node (lf 103914386186389) (lf 702645108243398680) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490512069) (lf 963880277192015936) (lf 13490512069) (lf 13490512069)) (node (lf 16577781943) (lf 8707754992490189996044) (lf 16577781943) (lf 16577781943)) (lf 113260637044752))) (node (node (node (lf 1335443) (lf 109962102112308) (lf 1335443) (lf 1335443)) (node (lf 1908873) (lf 837755296490618908) (lf 1908873) (lf 1908873)) (node (lf 12691900407449786056728) (lf 909804095509356556) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 8658034785) (lf 107763548373028) (lf 8658034785) (lf 8658034785))) (node (node (lf 13624500363) (lf 109962102440008) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669463) (lf 1008908577555300398) (lf 135802102669463) (lf 135802102669463)) (node (lf 893029) (lf 909835982755938374) (lf 893029) (lf 893029)) (node (lf 3359023) (lf 882806693443338282) (lf 3359023) (lf 3359023))) (node (node (lf 14429642887) (lf 85765396856848) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 7516815412) (lf 16980091037) (lf 16980091037)) (node (lf 13429788191944845590604) (lf 1044942874817134600) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211625) (lf 1062977068562481256) (lf 3211625) (lf 3211625))) (node (node (lf 8117414157133615890572) (lf 837753097467363352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 1135026961187029056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140754200477880) (lf 14765162532) (lf 140754200477880) (lf 140754200477880)) (lf 819744752580083736))) (node (node (node (lf 1543577607) (lf 136350381572148) (lf 1543577607) (lf 1543577607)) (node (lf 1941645) (lf 7896044218846057807900) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029609626) (lf 105014769303588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 909828284765110308) (lf 3318163) (lf 3318163))) (node (node (lf 5301739535) (lf 7516815427) (lf 5301739535) (lf 5301739535)) (node (lf 35737953542169) (lf 136347495530542) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638257863) (lf 882782501905465352) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 909834888814346290) (lf 3506491) (lf 3506491))) (node (node (lf 6789122479188201341064) (lf 102258474123280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 614467) (lf 900819985864589366) (lf 614467) (lf 614467)) (node (lf 1657395039200723048) (lf 909808497985142796) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277173)) (node (node (lf 1564827) (lf 837753097870065688) (lf 1564827) (lf 1564827)) (node (lf 16040714443) (lf 9298140907827865796680) (lf 16040714443) (lf 16040714443)) (node (lf 16846315707) (lf 828760197903614002) (lf 16846315707) (lf 16846315707)) (lf 1116982327987077144))) (node (node (node (lf 13745036271623) (lf 900822190994817082) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816619585683) (lf 927827290380402716) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827035) (lf 129757338239012) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 127556503011364) (lf 3522833) (lf 3522833))) (node (node (lf 10134659219) (lf 117658683834454) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 100060658843700) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904835915977) (lf 846751500763168776) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 8560136028093227171896) (lf 3195211) (lf 3195211))) (node (node (lf 12550643867) (lf 5100797968) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 102259682181178) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389435445) (lf 6936777489418304241676) (lf 8389435445) (lf 8389435445)) (lf 10939293712)) (node (node (lf 10805813401) (lf 900803495874592792) (lf 10805813401) (lf 10805813401)) (node (lf 1089988771729391762) (lf 138546787516492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153060609606779068) (lf 1062950677062189112) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 927831143905607708)))) (node (node (node (node (lf 1106053) (lf 123156241842222) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 85765397004316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839069209) (lf 909801897895477256) (lf 5839069209) (lf 5839069209)) (node (lf 2023663) (lf 127558113984616) (lf 2023663) (lf 2023663))) (node (node (lf 5033271307) (lf 117660831105088) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 123151745187886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 1062952873400983612) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 882808892198191142) (lf 3326245) (lf 3326245))) (node (node (lf 3691192343) (lf 702645106632753168) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 7516717108) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846250187) (lf 882806691161636872) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 120959568216134) (lf 3375457) (lf 3375457))) (node (node (lf 103914654638229) (lf 9150287705672744402968) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512009) (lf 1135017065582231616) (lf 13490512009) (lf 13490512009)) (node (lf 8121147497) (lf 1044950571666964492) (lf 8121147497) (lf 8121147497)) (lf 119857706909712))) (node (node (node (lf 872488965) (lf 13086851124) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 927827290380206108) (lf 58827831894059) (lf 58827831894059)) (node (lf 12765696389844702937114) (lf 105014501736486) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8657838145) (lf 828760191729549348) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944059559941) (lf 1135017065582231587) (lf 15944059559941) (lf 15944059559941)) (node (lf 7010591510958326464662) (lf 109955995140142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638241477) (lf 1044943972181205062) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 6936804531906789441586) (lf 3522863) (lf 3522863))) (node (node (lf 31337759301641) (lf 85767007469584) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 1135020364117164084) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 8560199052099731406856) (lf 1957999) (lf 1957999)) (node (lf 3195245) (lf 8707908146763358076998) (lf 3195245) (lf 3195245))) (node (node (lf 221199) (lf 927825091356950552) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 136347495825472) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056315) (lf 801732003069575206) (lf 2056315) (lf 2056315)) (lf 107212584779800))) (node (node (node (lf 4765048839) (lf 138549404860468) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 9297996768450533867548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 139103053766813) (lf 13154902052) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 1062950674377408548) (lf 3178761) (lf 3178761))) (node (node (lf 113259295359110) (lf 138549404860492) (lf 113259295359110) (lf 113259295359110)) (node (lf 11511308765289750364184) (lf 1135020364117164078) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577781959) (lf 81372987555848) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 1062957276145221682) (lf 3408193) (lf 3408193))) (node (node (lf 828750302635278472) (lf 113254932578320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1728707) (lf 1116992771199598646) (lf 1728707) (lf 1728707)) (node (lf 7986896947) (lf 801717702841630732) (lf 7986896947) (lf 7986896947)) (lf 3219847)) (node (node (lf 1564815) (lf 900803493190172696) (lf 1564815) (lf 1564815)) (node (lf 16040714383) (lf 1117002666804641864) (lf 16040714383) (lf 16040714383)) (node (lf 9298289549712696230074) (lf 909824991196430386) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 89620667023388))) (node (node (node (lf 9739988966106397196292) (lf 963877535123947578) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837769598262853778) (lf 1116978477548535836) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1585337444088922144) (lf 107764958707754) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375389) (lf 1044943972181000228) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1116992771199516724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16712016101) (lf 115457848016904) (lf 16712016101) (lf 16712016101)) (node (lf 3391821) (lf 120959433900088) (lf 3391821) (lf 3391821))) (node (node (lf 12550627467) (lf 109956263641104) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 1135009369000771642) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121147479) (lf 8560090967907697573900) (lf 8121147479) (lf 8121147479)) (lf 89620398407696)) (node (node (lf 1335331) (lf 963853888912982040) (lf 1335331) (lf 1335331)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 115461338595388) (lf 1056891) (lf 1056891)) (lf 981891931620196380)))) (node (node (node (node (lf 1597573) (lf 136350381572142) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 900805692213280796) (lf 15503646887) (lf 15503646887)) (node (lf 794649) (lf 1044909887320743944) (lf 794649) (lf 794649)) (node (lf 1958079) (lf 846767993437601828) (lf 1958079) (lf 1958079))) (node (node (lf 9597722763) (lf 123158389325888) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 100059853537326) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925283) (lf 111063828521034) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 1062957275339915302) (lf 3309863) (lf 3309863))) (node (node (lf 5838921751) (lf 83567984181264) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 963880277192015924) (lf 68723839311925) (lf 68723839311925)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 120959836651594) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 900803493190025240) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012041) (lf 7516815424) (lf 15638012041) (lf 15638012041)) (node (lf 8121032761) (lf 93468420816932) (lf 8121032761) (lf 8121032761)) (lf 10939662352))) (node (node (node (lf 10000343173) (lf 119857706909748) (lf 10000343173) (lf 10000343173)) (node (lf 12550758539) (lf 1116978477548339228) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139083) (lf 13154549855) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304157634784) (lf 909824986230177828) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 9887797112474035109892) (lf 113254932774979) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 138546787123246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 127557443248232) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 8560118010396182773810) (lf 3375413) (lf 3375413))) (node (node (lf 10330428900450345598984) (lf 3490037776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 119854284357684) (lf 1564855) (lf 1564855)) (node (lf 16040943823) (lf 1062970467466182664) (lf 16040943823) (lf 16040943823)) (node (lf 3285391) (lf 127558114492520) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 83570400329752) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 1008916274136842312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332443) (lf 909818394126663718) (lf 8255332443) (lf 8255332443)) (lf 927848735823216664))) (node (node (node (lf 13355786375) (lf 100066497495094) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 85769423683612) (lf 1466419) (lf 1466419)) (node (lf 1135030266232520860) (lf 111057050353700) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326217) (lf 115461337874468) (lf 3326217) (lf 3326217))) (node (node (lf 1224988445433233416) (lf 113260637323342) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136901614297241) (lf 1117015860944044078) (lf 136901614297241) (lf 136901614297241)) (node (lf 1908841) (lf 846758102933405704) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 8560181060790966075442) (lf 3522881) (lf 3522881))) (node (node (lf 3959660571) (lf 7516618768) (lf 3959660571) (lf 3959660571)) (node (lf 1026930679425286276) (lf 9298059833138968330294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846315699) (lf 891789696731217932) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 4362346525) (lf 981868287690801176) (lf 4362346525) (lf 4362346525)) (node (lf 15034073288) (lf 1135020364117164108) (lf 15034073288) (lf 15034073288)) (node (lf 14020102025499227553852) (lf 1062947378527305778) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 878304192388087836))) (node (node (node (lf 9740205143287027277828) (lf 1116994973108994106) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061901273685835922) (lf 9150548916650155622428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843877) (lf 107764085415986) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1062960569982205988) (lf 3522845) (lf 3522845))) (node (node (lf 14161436819) (lf 1117012567442522202) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 102259682132020) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925227) (lf 8707610875103090622472) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 909834889485434940) (lf 3408207) (lf 3408207))) (node (node (lf 1286173) (lf 113254932774928) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 9298059835337991585850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986667575) (lf 8560136003903971360780) (lf 7986667575) (lf 7986667575)) (lf 100066497314832)) (node (node (lf 417827) (lf 1116976278525280280) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 9298276029010826690656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007735) (lf 111063828955210) (lf 1007735) (lf 1007735)) (lf 1116999920441557020))))) (node (node (node (node (node (lf 155653) (lf 102265520603182) (lf 155653) (lf 155653)) (node (lf 1315106070263537698) (lf 9150548914451132366872) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 794711) (lf 105012487553032) (lf 794711) (lf 794711)) (node (lf 2105595) (lf 115462009684038) (lf 2105595) (lf 2105595))) (node (node (lf 110511187370117) (lf 109955995164736) (lf 110511187370117) (lf 110511187370117)) (node (lf 3557187621) (lf 100059182432302) (lf 3557187621) (lf 3557187621)) (node (lf 1892581) (lf 115461540167730) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 129757136912420) (lf 3490079) (lf 3490079))) (node (node (lf 85772108734610) (lf 1117015863829921888) (lf 85772108734610) (lf 85772108734610)) (node (lf 9224227824150620029082) (lf 1135009369000722484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255266859) (lf 882803392626704392) (lf 8255266859) (lf 8255266859)) (node (lf 3227993) (lf 8560181066288524214332) (lf 3227993) (lf 3227993))) (node (node (lf 1279055281468424204) (lf 1008923970718318608) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4899528713) (lf 9298167921729048674362) (lf 4899528713) (lf 4899528713)) (node (lf 16577880279) (lf 1044942875085570060) (lf 16577880279) (lf 16577880279)) (lf 109964249595920))) (node (node (node (lf 1204363) (lf 102259078152244) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 1116978477548290076) (lf 15637733513) (lf 15637733513)) (node (lf 6510157849) (lf 107764958461964) (lf 6510157849) (lf 6510157849)) (node (lf 8658067553) (lf 1062940778772611108) (lf 8658067553) (lf 8658067553))) (node (node (lf 13624270987) (lf 138551552344128) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 900822184887795758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 127556503011423) (lf 7315726437) (lf 7315726437)) (node (lf 3260715) (lf 6936777505910978658346) (lf 3260715) (lf 3260715))) (node (node (lf 12282159251) (lf 1116976278524854288) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 113254932774964) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930637) (lf 891820487486259208) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309923) (lf 129756466544748) (lf 3309923) (lf 3309923))) (node (node (lf 8117414157133615939732) (lf 1116976278525034520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829979639883) (lf 1117010363385823296) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303956185273) (lf 108861583835172) (lf 141303956185273) (lf 141303956185273)) (lf 89620398587928))) (node (node (node (lf 882786900221427845) (lf 10939662388) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1941675) (lf 837755296893321244) (lf 1941675) (lf 1941675)) (node (lf 9224371956933029675210) (lf 14765162591) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 846777889042399268) (lf 3227907) (lf 3227907))) (node (node (lf 1140973579) (lf 123158389325900) (lf 1140973579) (lf 1140973579)) (node (lf 35737953558553) (lf 1135017065582231598) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 630578717038575624) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 8560136024794692288562) (lf 3359035) (lf 3359035))) (node (node (lf 101715631349909) (lf 136347495284752) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806492703664705601568) (lf 136347495825460) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13577380161132323242088) (lf 828743704692326412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506545)) (node (node (lf 1564833) (lf 819738700165857304) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 963880278936961096) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599003) (lf 846770198366617642) (lf 16980599003) (lf 16980599003)) (lf 1008913529116033048))) (node (node (node (lf 13356032135) (lf 1135007172595253302) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 900805694897848348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778327) (lf 127550328922148) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 111063828348964) (lf 3408145) (lf 3408145))) (node (node (lf 3422740499) (lf 981902379597906006) (lf 3422740499) (lf 3422740499)) (node (lf 67624059232307) (lf 837769590141796404) (lf 67624059232307) (lf 67624059232307)) (node (lf 13282196222757368004680) (lf 1062930885047582728) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293511) (lf 1044950574217101362) (lf 3293511) (lf 3293511))) (node (node (lf 6107389979) (lf 102258876825616) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 1116992771199991862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120999989) (lf 6936723446222775697420) (lf 8120999989) (lf 8120999989)) (lf 3473791)) (node (node (lf 4362346513) (lf 900803493458673688) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 123152819290188) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104127525053) (lf 115461070159928) (lf 139104127525053) (lf 139104127525053)) (lf 89620667269148)))) (node (node (node (node (lf 155659) (lf 13086851118) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9298167903037351002136) (lf 1368103) (lf 1368103)) (node (lf 8120967255) (lf 107761267105800) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 14765670548) (lf 2056439) (lf 2056439))) (node (node (lf 1138699) (lf 13086851136) (lf 1138699) (lf 1138699)) (node (lf 4094074917) (lf 5100699694) (lf 4094074917) (lf 4094074917)) (node (lf 1876131) (lf 107764958855228) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 882803394639970342) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 138549404860528) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 117653516058676) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906726091) (lf 990889783683596296) (lf 15906726091) (lf 15906726091)) (node (lf 3490139) (lf 8707908141265799938108) (lf 3490139) (lf 3490139))) (node (node (lf 121506572230805) (lf 702645109048705048) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147973) (lf 1008916274136809536) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577650871) (lf 945866981818056716) (lf 16577650871) (lf 16577650871)) (lf 113262784528400))) (node (node (node (lf 1597587) (lf 5100699683) (lf 1597587) (lf 1597587)) (node (lf 15637880969) (lf 85766202359836) (lf 15637880969) (lf 15637880969)) (node (lf 1794139) (lf 1044912086343999500) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 891806189405683748) (lf 8658034753) (lf 8658034753))) (node (node (lf 7453250302387237781643) (lf 109964249923656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 102262098051118) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 115462010036294) (lf 7315693605) (lf 7315693605)) (node (lf 3408175) (lf 891820489767960618) (lf 3408175) (lf 3408175))) (node (node (lf 14429905047) (lf 837755296490422288) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 136347495530548) (lf 138551150198940) (lf 138551150198940)) (node (lf 16980484331) (lf 1062957273326649352) (lf 16980484331) (lf 16980484331)) (node (lf 3309929) (lf 8560199086184591867974) (lf 3309929) (lf 3309929))) (node (node (lf 270363) (lf 83567179104280) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 123152819290176) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905708339384) (lf 127553281785892) (lf 136905708339384) (lf 136905708339384)) (lf 878301993096364056))) (node (node (node (lf 2617319431) (lf 136347495456820) (lf 2617319431) (lf 2617319431)) (node (lf 129754989936780) (lf 8264979100320919928860) (lf 129754989936780) (lf 129754989936780)) (node (lf 9224371956382669815962) (lf 122606955348004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 115461069406244) (lf 3350935) (lf 3350935))) (node (node (lf 5301985295) (lf 13087146060) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023605) (lf 138546787221550) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638257831) (lf 7305541231908302716936) (lf 15638257831) (lf 15638257831)) (node (lf 3277117) (lf 115461875712050) (lf 3277117) (lf 3277117))) (node (node (lf 720660063086346376) (lf 4295393296) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1614019) (lf 100060658925622) (lf 1614019) (lf 1614019)) (node (lf 1657395039200706664) (lf 115458654175244) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3252619)) (node (node (lf 1826971) (lf 837753098675372056) (lf 1826971) (lf 1826971)) (node (lf 13893197967) (lf 1008916275210747976) (lf 13893197967) (lf 13893197967)) (node (lf 16846250203) (lf 846774596413128754) (lf 16846250203) (lf 16846250203)) (lf 1116999920173121560))) (node (node (node (lf 13745036271621) (lf 102265520750650) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213631667) (lf 963856087936237596) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 846767995786592294) (lf 1827031) (lf 1827031)) (node (lf 3391763) (lf 129755526299684) (lf 3391763) (lf 3391763))) (node (node (lf 10403094675) (lf 117660831318102) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 963870381587218484) (lf 67623924949035) (lf 67623924949035)) (node (lf 16712016103) (lf 107761266622472) (lf 16712016103) (lf 16712016103)) (node (lf 3244363) (lf 891820490707484728) (lf 3244363) (lf 3244363))) (node (node (lf 14698127515) (lf 123151745286160) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 1008908577555349562) (lf 127007486189767) (lf 127007486189767)) (node (lf 1024053) (lf 882803392895139852) (lf 1024053) (lf 1024053)) (lf 10939293760)) (node (node (lf 15100813469) (lf 9150485864056349065240) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970752647314) (lf 1135043453861691468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445872513899808129212) (lf 107764757200956) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 927848736091652124)))) (node (node (node (node (lf 1138821) (lf 123151745310766) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 819740897712652316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8120885273) (lf 115457848500232) (lf 8120885273) (lf 8120885273)) (node (lf 2023647) (lf 129757137240172) (lf 2023647) (lf 2023647))) (node (node (lf 2885902347) (lf 119857706909760) (lf 2885902347) (lf 2885902347)) (node (lf 31339772698647) (lf 7516618798) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892515) (lf 108864806051910) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 945859286981378086) (lf 3162407) (lf 3162407))) (node (node (lf 5838675991) (lf 83565970915344) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 136347495432244) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846250155) (lf 7305739390291907379208) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 1044943978355294278) (lf 3408225) (lf 3408225))) (node (node (lf 121506840682645) (lf 83566373748760) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638012101) (lf 117653516156992) (lf 15638012101) (lf 15638012101)) (node (lf 66528440295481) (lf 1044956069225103372) (lf 66528440295481) (lf 66528440295481)) (lf 119859854393360))) (node (node (node (lf 2483101701) (lf 113260637044788) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 963856087936040988) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510733439179) (lf 97866467500082) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050873) (lf 846774590507466788) (lf 17249050873) (lf 17249050873))) (node (node (lf 42333143965709) (lf 1135017065582231619) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925158) (lf 5100797998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676933) (lf 1062958370959122502) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 882806693980209202) (lf 3162419) (lf 3162419))) (node (node (lf 1677910025) (lf 927827290380009488) (lf 1677910025) (lf 1677910025)) (node (lf 516151) (lf 1008923970718318644) (lf 516151) (lf 516151)) (node (lf 7584211023) (lf 120960373030920) (lf 7584211023) (lf 7584211023)) (node (lf 3244397) (lf 1044950575827714122) (lf 3244397) (lf 3244397))) (node (node (lf 778267) (lf 963853888912785432) (lf 778267) (lf 778267)) (node (lf 981897982089117834) (lf 1135043453861691456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389615731) (lf 846767999343362086) (lf 8389615731) (lf 8389615731)) (lf 900827138058944536))) (node (node (node (lf 9597689991) (lf 138546787147828) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 900805692213428252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103322218653) (lf 13154115620) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 107764756480036) (lf 3211529) (lf 3211529))) (node (node (lf 9346855575561) (lf 138551552344140) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242387992) (lf 1135024762163740718) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16577781927) (lf 765693309640589320) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 7453376416366379712562) (lf 3440961) (lf 3440961))) (node (node (lf 828750302635262088) (lf 117653515960336) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125907571875973) (lf 1135007169977516086) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577880275) (lf 828739301008506892) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 8191210140627507527822) (lf 83567984508952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1135017065582559304) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 115460667506738) (lf 2072701) (lf 2072701)) (lf 89620667072540))) (node (node (node (lf 79791760533807327459983364) (lf 1008908582051905594) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1089973376620322978) (lf 1134992876326453276) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 17248821469) (lf 107763548807210) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 1062958370958917668) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 119857707090010) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 1135007169977434164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241481) (lf 120955406155784) (lf 15638241481) (lf 15638241481)) (node (lf 3457357) (lf 1044942878038360120) (lf 3457357) (lf 3457357))) (node (node (lf 14698111115) (lf 109958679560208) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 900822185156345914) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121147447) (lf 882806691430072332) (lf 8121147447) (lf 8121147447)) (lf 107212584452112)) (node (node (lf 303139) (lf 981868287690899480) (lf 303139) (lf 303139)) (node (lf 118211661586583) (lf 1117010363386036310) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056887) (lf 120958896734268) (lf 1056887) (lf 1056887)) (lf 1008895937198424092)))) (node (node (node (node (lf 1138823) (lf 138549404860462) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 85767007617052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 991305) (lf 1062954524547579912) (lf 991305) (lf 991305)) (node (lf 9445859000902036996286) (lf 107763279904804) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403029131) (lf 10939662400) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 1008906378532012078) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990851) (lf 14094467263) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 990900780813303846) (lf 3326247) (lf 3326247))) (node (node (lf 10268893331) (lf 927825091356721168) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 981894675969933364) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930667) (lf 882808890184925192) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539297) (lf 1044946177378549834) (lf 3539297) (lf 3539297))) (node (node (lf 121508719730837) (lf 83567984361496) (lf 121508719730837) (lf 121508719730837)) (node (lf 1044945627757707400) (lf 136347495530560) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 991289) (lf 97866467393572) (lf 991289) (lf 991289)) (lf 136350381572112))) (node (node (node (lf 13221568645) (lf 123151745187875) (lf 13221568645) (lf 13221568645)) (node (lf 15772115115) (lf 1134992876326256668) (lf 15772115115) (lf 15772115115)) (node (lf 121510733373595) (lf 108861584040006) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 115460666703908) (lf 3162371) (lf 3162371))) (node (node (lf 10537246859) (lf 113262784528460) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 109956263641134) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 127557442535519) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 8707691962986127622194) (lf 3359031) (lf 3359031))) (node (node (lf 84122774184073) (lf 102258474074128) (lf 84122774184073) (lf 84122774184073)) (node (lf 70922862567481) (lf 1117012562409111604) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040911055) (lf 8707908112678497615880) (lf 16040911055) (lf 16040911055)) (node (lf 3375473) (lf 1062977070173093992) (lf 3375473) (lf 3375473))) (node (node (lf 86441664369572614215221262) (lf 1116976278525083672) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710733) (lf 109958679593032) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332411) (lf 115459862200358) (lf 8255332411) (lf 8255332411)) (lf 963859940656201752))) (node (node (node (lf 11208351879) (lf 107214598144054) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 1116978477548437532) (lf 32439284441139) (lf 32439284441139)) (node (lf 138553297944732) (lf 14094426148) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178765) (lf 120958896013348) (lf 3178765) (lf 3178765))) (node (node (lf 1224996691971784716) (lf 113262784806990) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622809) (lf 1135030259721961518) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 107762072748040) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 8707755013380910923826) (lf 3547567) (lf 3547567))) (node (node (lf 6107144219) (lf 136347495333904) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 927841584031563830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16309182643) (lf 115458116452364) (lf 16309182643) (lf 16309182643)) (lf 3359103)) (node (node (lf 6509830173) (lf 1008889885857677336) (lf 6509830173) (lf 6509830173)) (node (lf 1687752) (lf 981902372551442508) (lf 1687752) (lf 1687752)) (node (lf 139105067180253) (lf 846777894948012088) (lf 139105067180253) (lf 139105067180253)) (lf 89620667170844))) (node (node (node (lf 10268778631) (lf 1135009371618508858) (lf 10268778631) (lf 10268778631)) (node (lf 31339638579237) (lf 9150593952646429409308) (lf 31339638579237) (lf 31339638579237)) (node (lf 876645) (lf 107764958773298) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 14765670436) (lf 3359007) (lf 3359007))) (node (node (lf 86321931657363) (lf 1135026963804553306) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 963872580610506804) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449976939) (lf 6936741458422261956616) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 115461875793980) (lf 3457359) (lf 3457359))) (node (node (lf 10478020867438799962124) (lf 7516815376) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466154191170060422) (lf 981886979388571706) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130803) (lf 8707709956493916209164) (lf 16712130803) (lf 16712130803)) (lf 102265520603152)) (node (node (lf 1368227) (lf 1134990677303197720) (lf 1368227) (lf 1368227)) (node (lf 999917328870719638) (lf 1135043453861691504) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007727) (lf 14094467220) (lf 1007727) (lf 1007727)) (lf 1134996726765027356))))) (node (node (node (node (node (lf 286725) (lf 10939269166) (lf 286725) (lf 286725)) (node (lf 1315106069256880132) (lf 9298122867041077215256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 712777) (lf 860280996443275272) (lf 712777) (lf 712777)) (node (lf 2105591) (lf 1044943975134068806) (lf 2105591) (lf 2105591))) (node (node (lf 13490004101) (lf 5100797987) (lf 13490004101) (lf 13490004101)) (node (lf 33538930286629) (lf 102258474123310) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925349) (lf 1044940128856637490) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 1062977062656868388) (lf 3522847) (lf 3522847))) (node (node (lf 83572884127876) (lf 1117015865977405536) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 109955995140148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181262891) (lf 7305712368694143107080) (lf 7181262891) (lf 7181262891)) (node (lf 3293529) (lf 8560199080687033729084) (lf 3293529) (lf 3293529))) (node (node (lf 1279055281669775372) (lf 1117010363385823248) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 57729259986953) (lf 9298276008120105762874) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880247) (lf 1062957273595084812) (lf 16577880247) (lf 16577880247)) (lf 10939367440))) (node (node (node (lf 1335435) (lf 10939269172) (lf 1335435) (lf 1335435)) (node (lf 1515657) (lf 1134992876326207516) (lf 1515657) (lf 1515657)) (node (lf 8120967193) (lf 107761535541260) (lf 8120967193) (lf 8120967193)) (node (lf 8658067521) (lf 828755793682972708) (lf 8658067521) (lf 8658067521))) (node (node (lf 11476885643) (lf 109964249628744) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 102259682132014) (lf 101717107957911) (lf 101717107957911)) (node (lf 860261) (lf 129755526979692) (lf 860261) (lf 860261)) (node (lf 3309867) (lf 882803394908405802) (lf 3309867) (lf 3309867))) (node (node (lf 14429642899) (lf 1134990677302771728) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 117653516156980) (lf 16980091067) (lf 16980091067)) (node (lf 13429788193594314408036) (lf 909834885995773960) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342691) (lf 127558114377832) (lf 3342691) (lf 3342691))) (node (node (lf 8117414157133615939724) (lf 1134990677302951960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291179273090748661770) (lf 1135024762163740736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140754200477928) (lf 111060607123492) (lf 140754200477928) (lf 140754200477928)) (lf 89620398637080))) (node (node (node (lf 1105927) (lf 7516741684) (lf 1105927) (lf 1105927)) (node (lf 1548429) (lf 7379535384781250838556) (lf 1548429) (lf 1548429)) (node (lf 8191345281055680184474) (lf 127553281785951) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 107764488011812) (lf 3252619) (lf 3252619))) (node (node (lf 1140973575) (lf 7516815395) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023607) (lf 113254932774958) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 8707709977384637136946) (lf 3391803) (lf 3391803))) (node (node (lf 101715094446217) (lf 138546786975760) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568800) (lf 138546787516468) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1657386792662171752) (lf 846758103201841164) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539313)) (node (node (lf 1269911) (lf 819738702581776408) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 9150548940839411433544) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980598971) (lf 120957688774698) (lf 16980598971) (lf 16980598971)) (lf 89620399128600))) (node (node (node (lf 7305658333200028598407) (lf 102265520652346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 9150485866255372320796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778319) (lf 127558314950692) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 14094467108) (lf 3457297) (lf 3457297))) (node (node (lf 3422773267) (lf 1008923975214694486) (lf 3422773267) (lf 3422773267)) (node (lf 33539064422427) (lf 100059853537332) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196226605860044872) (lf 801715503818375176) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342663) (lf 1044956071775240242) (lf 3342663) (lf 3342663))) (node (node (lf 10537361555) (lf 1008908577555300368) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 9298276005921082507318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991285) (lf 8560054939110678544396) (lf 991285) (lf 991285)) (lf 3506559)) (node (node (lf 6509830161) (lf 7896107267041817853976) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 1117015860944044108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153060609606910172) (lf 120958628298808) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 85767007789084)))) (node (node (node (node (lf 548883) (lf 117660831105070) (lf 548883) (lf 548883)) (node (lf 30239724199943) (lf 1116976278525575192) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510272537) (lf 891817738707189768) (lf 6510272537) (lf 6510272537)) (node (lf 2056431) (lf 127557442895976) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 113260637044800) (lf 1006739467) (lf 1006739467)) (node (lf 11363464596172608782372) (lf 113254932578350) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1925351) (lf 107764756766780) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 6936804525309719674918) (lf 3260709) (lf 3260709))) (node (node (lf 1677910035) (lf 1135043456478969976) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 119852807749684) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726059) (lf 8560090965708674318344) (lf 15906726059) (lf 15906726059)) (node (lf 3539291) (lf 909835989533933638) (lf 3539291) (lf 3539291))) (node (node (lf 121508719730843) (lf 702645109854011416) (lf 121508719730843) (lf 121508719730843)) (node (lf 110514274869385) (lf 109958679560256) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150697582724241866934) (lf 8560199054298754662412) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 117658683621392))) (node (node (node (lf 7158066364012550996100) (lf 10939367476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698213000) (lf 900805692213329948) (lf 127555698213000) (lf 127555698213000)) (node (lf 1558297154224209946) (lf 1062926485121916940) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8657969249) (lf 1044928579017981988) (lf 8657969249) (lf 8657969249))) (node (node (lf 1155085) (lf 1117002669690388552) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 1116994970222805038) (lf 135801968418983) (lf 135801968418983)) (node (lf 827429) (lf 115462009249862) (lf 827429) (lf 827429)) (node (lf 3457327) (lf 115461875646506) (lf 3457327) (lf 3457327))) (node (node (lf 7896026202252887867526) (lf 85766202163216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 138546787221556) (lf 1564735) (lf 1564735)) (node (lf 16980484325) (lf 7453376393276635529224) (lf 16980484325) (lf 16980484325)) (node (lf 3342697) (lf 1044950575559278662) (lf 3342697) (lf 3342697))) (node (node (lf 270351) (lf 900803493190074392) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 1117015860944044096) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153058410315186360) (lf 129752305074212) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 837759151089598488))) (node (node (node (lf 4764803079) (lf 136352529055796) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 837755300114546716) (lf 25841409253391) (lf 25841409253391)) (node (lf 139103322218715) (lf 105015306240036) (lf 139103322218715) (lf 139103322218715)) (node (lf 3482023) (lf 120958627545124) (lf 3482023) (lf 3482023))) (node (node (lf 13892706443) (lf 136350381572172) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 963883575726948398) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911047) (lf 945832896688652296) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 120959433850930) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278484) (lf 109955995041808) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630403) (lf 1008906378532094006) (lf 1630403) (lf 1630403)) (node (lf 974963) (lf 120956212314124) (lf 974963) (lf 974963)) (lf 3449251)) (node (node (lf 1237135) (lf 8264979098121896673304) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 16846250171) (lf 107764086112306) (lf 16846250171) (lf 16846250171)) (lf 1134996726496591896))) (node (node (node (lf 40133315338245) (lf 927843788759089210) (lf 40133315338245) (lf 40133315338245)) (node (lf 133602945163411) (lf 1008892084881031196) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 107764958674982) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 909835981346619428) (lf 3424537) (lf 3424537))) (node (node (lf 12013707411) (lf 1117010366271782998) (lf 12013707411) (lf 12013707411)) (node (lf 67623924883483) (lf 1008906378532012084) (lf 67623924883483) (lf 67623924883483)) (node (lf 15638257865) (lf 891787497707962376) (lf 15638257865) (lf 15638257865)) (node (lf 3293515) (lf 909834889216999480) (lf 3293515) (lf 3293515))) (node (node (lf 12550627475) (lf 136347495432208) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 102262098100282) (lf 113812943986823) (lf 113812943986823)) (node (lf 13724936103172049240116) (lf 945853787678326796) (lf 13724936103172049240116) (lf 13724936103172049240116)) (lf 10939662403)) (node (node (lf 15100813465) (lf 9298059816646293913624) (lf 15100813465) (lf 15100813465)) (node (lf 8929206034056095482002) (lf 1008923971792142422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1139548160517701820) (lf 891816090245054524) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 963877533110681628)))) (node (node (node (node (lf 1204357) (lf 123158389325870) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 837755296490569756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 794697) (lf 120955406639112) (lf 794697) (lf 794697)) (node (lf 2023615) (lf 1062977065341255784) (lf 2023615) (lf 2023615))) (node (node (lf 5033385995) (lf 119859854393408) (lf 5033385995) (lf 5033385995)) (node (lf 65424767508519) (lf 136347495333934) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990891) (lf 108864805265478) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8707709970787567370278) (lf 3211559) (lf 3211559))) (node (node (lf 3691175955) (lf 83566373568528) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860061) (lf 138546787123252) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772246187) (lf 7453313342881852227592) (lf 15772246187) (lf 15772246187)) (node (lf 3473761) (lf 1062958376864809030) (lf 3473761) (lf 3473761))) (node (node (lf 121506840682637) (lf 837753097467314200) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490495625) (lf 119852807848000) (lf 13490495625) (lf 13490495625)) (node (lf 8658034745) (lf 8707908114877520871436) (lf 8658034745) (lf 8658034745)) (lf 123156241842192))) (node (node (node (lf 2483134469) (lf 117658683621428) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 1008892084880834588) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 97866467762226) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 107764085309476) (lf 17249050849) (lf 17249050849))) (node (node (lf 42333143932933) (lf 1135017070347386952) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653869361651925142) (lf 123151745286190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 129757943210180) (lf 1044946171204460618) (lf 129757943210180) (lf 129757943210180)) (node (lf 3195187) (lf 7305739413381651562546) (lf 3195187) (lf 3195187))) (node (node (lf 2214797321) (lf 1008892084880637968) (lf 2214797321) (lf 2214797321)) (node (lf 516143) (lf 117655261069364) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 1044950571398529032) (lf 7584210991) (lf 7584210991)) (node (lf 3309933) (lf 1044956073385853002) (lf 3309933) (lf 3309933))) (node (node (lf 778263) (lf 981868287690702872) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 963880277192048712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389615707) (lf 107763280805926) (lf 8389615707) (lf 8389615707)) (lf 89620398833688))) (node (node (node (lf 10134560903) (lf 837769597188259894) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 85767007764508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138553499295962) (lf 14966882340) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227913) (lf 891816085010481188) (lf 3227913) (lf 3227913))) (node (node (lf 18143082815497) (lf 963883583041880142) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416639129) (lf 1135026961187029038) (lf 12416639129) (lf 12416639129)) (node (lf 15503777959) (lf 801722106659618824) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 945864785344905266) (lf 3473729) (lf 3473729))) (node (node (lf 1269787) (lf 119852807651344) (lf 1269787) (lf 1269787)) (node (lf 125357748953282) (lf 900819988549009462) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577880243) (lf 846753699786424332) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 2214830105) (lf 927825091357048856) (lf 2214830105) (lf 2214830105)) (node (lf 15101190345) (lf 9298276015816687157320) (lf 15101190345) (lf 15101190345)) (node (lf 8658067565) (lf 120958225645618) (lf 8658067565) (lf 8658067565)) (lf 819744752848519196))) (node (node (node (lf 9740205138888510980100) (lf 1008913531397734458) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1089971177395601554) (lf 8265105201110486532124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101304993) (lf 860288695843356722) (lf 15101304993) (lf 15101304993)) (node (lf 3473693) (lf 120959835652132) (lf 3473693) (lf 3473693))) (node (node (lf 12013756563) (lf 119859854573658) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 102258876825652) (lf 103916399648923) (lf 103916399648923)) (node (lf 16712016073) (lf 1044909887320260616) (lf 16712016073) (lf 16712016073)) (node (lf 3490125) (lf 1062957276547874872) (lf 3490125) (lf 3490125))) (node (node (lf 14698373275) (lf 1117002666804314128) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 900822187572265018) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986896983) (lf 8560117989505461846028) (lf 7986896983) (lf 7986896983)) (lf 89620666875920)) (node (node (lf 319523) (lf 1008889885857775640) (lf 319523) (lf 319523)) (node (lf 135804116164759) (lf 9298276023513268551766) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056879) (lf 1044938477575929916) (lf 1056879) (lf 1056879)) (lf 89620667564060)))) (node (node (node (node (lf 1204359) (lf 100066497314868) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 927827290380156956) (lf 1515687) (lf 1515687)) (node (lf 598041) (lf 81373256474636) (lf 598041) (lf 598041)) (node (lf 2105473) (lf 891803990382395428) (lf 2105473) (lf 2105473))) (node (node (lf 11476770955) (lf 13087146048) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 1116992771199516718) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990819) (lf 14094467167) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 8707755006783841157158) (lf 3162411) (lf 3162411))) (node (node (lf 10268893319) (lf 963853888912556048) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 1008916274136809524) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129722712141) (lf 7305757404690416893960) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162467) (lf 1062960575888064586) (lf 3162467) (lf 3162467))) (node (node (lf 121508719730829) (lf 963853888912736280) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 138546787221568) (lf 1663051) (lf 1663051)) (node (lf 8658034793) (lf 101165002326052) (lf 8658034793) (lf 8658034793)) (lf 136352529055760))) (node (node (node (lf 10000375941) (lf 123156241842228) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 819740898383806492) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 138003542139035) (lf 111060607295562) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 120958224842788) (lf 3187075) (lf 3187075))) (node (node (lf 10537246853) (lf 117660831105100) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558581) (lf 981894675969933358) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449927751) (lf 127558113624159) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 882808893003497522) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462613) (lf 4295344144) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806208975238779568160) (lf 123152819290164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131407344877774) (lf 81373255991308) (lf 131407344877774) (lf 131407344877774)) (lf 3408241)) (node (node (lf 1319067) (lf 1134990677303001112) (lf 1319067) (lf 1319067)) (node (lf 182526178598986) (lf 1117002666804346952) (lf 182526178598986) (lf 182526178598986)) (node (lf 8255135803) (lf 1044926382948024358) (lf 8255135803) (lf 8255135803)) (lf 963877532842246168))) (node (node (node (lf 13355835527) (lf 981884785264377910) (lf 13355835527) (lf 13355835527)) (node (lf 30240126951443) (lf 1134992876326354972) (lf 30240126951443) (lf 30240126951443)) (node (lf 138553499295900) (lf 14093639716) (lf 138553499295900) (lf 138553499295900)) (node (lf 3244301) (lf 1044938474622779428) (lf 3244301) (lf 3244301))) (node (node (lf 1224996691971784712) (lf 1117005970372755534) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136351858475160) (lf 136347495825454) (lf 136351858475160) (lf 136351858475160)) (node (lf 66528037642341) (lf 891794099207192584) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 945866984368193586) (lf 3162439) (lf 3162439))) (node (node (lf 3959644179) (lf 138546787024912) (lf 3959644179) (lf 3959644179)) (node (lf 125357547602052) (lf 100063074943030) (lf 125357547602052) (lf 125357547602052)) (node (lf 942133) (lf 120955674591244) (lf 942133) (lf 942133)) (lf 3383707)) (node (node (lf 2214797329) (lf 83570400428056) (lf 2214797329) (lf 2214797329)) (node (lf 1835214) (lf 1008923970718318668) (lf 1835214) (lf 1835214)) (node (lf 139105067049149) (lf 107764488765496) (lf 139105067049149) (lf 139105067049149)) (lf 107212853215260))) (node (node (node (lf 110511187370119) (lf 1135014320964337722) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825639475) (lf 9298167905236374257692) (lf 3825639475) (lf 3825639475)) (node (lf 876647) (lf 107764085678130) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 127557442535460) (lf 3408159) (lf 3408159))) (node (node (lf 86321931657349) (lf 1135026965952036954) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109979) (lf 1008908577555300404) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742795) (lf 882798994580127752) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 120959433932860) (lf 3490127) (lf 3490127))) (node (node (lf 1279039888305635340) (lf 136347495530512) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486466157489704943750) (lf 1008908577555447866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130791) (lf 891820487754694668) (lf 16712130791) (lf 16712130791)) (lf 10939269136)) (node (node (lf 1400995) (lf 9150512885654113337368) (lf 1400995) (lf 1400995)) (node (lf 1108007568553951382) (lf 13154902111) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974959) (lf 14765555860) (lf 974959) (lf 974959)) (lf 1135014318951071772))))))
set_option maxRecDepth 524288 in
private def p28170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4438f420583ea0812105c1f5006e082a294c4ff0a51202e0fa828d04151cd60f5814e8ddf1d3439a46e983361b8601f80c08dbf163409682b68d2b027434a46b783ea082a34bc6e90ea21a2234ac01d002a026c0458651828604f40ea435f893a12241af46438ab6174413c463f8b1a04b41ff45f18dd21d4432e410b80820d6a082c10b002e041223ec3510a2e02ac1db43c18b9e0c0a001c0ed01d60752000c0c30062032c03780c90006000423e863f069a0d7c01880350c860d3425184b518d636bc63485990782389432685f1001239d2321c24b0c863e0c7434643896612d4743463f88fa00d47c843c1897a0f04002c4e5000a1a5223ec035006600c47ba8d591ac60d3425a835b0716356c253863e801312ec7c38e2a8003000c064806f00da032c0618035006239ec004847d069a00041218f988003002423e80351f2600c41a68f810486066c0188e711c56000437086970c861a847168c4d1896193231fc4bb1c561b7c31f87290ca11a5e70c8e1f1c5a1bbc71545f18716286a1acc34d06b111f601a8da318a6315c018847d1c5a1a8432186970dc20f047158e1d1cc60d3c3268f96842700947a04009806a00c400482130c8e36b2109c009069a00c42f8835f069a00d401884b30426319c6318e230d6e19360c48191017a0754075864c8be300c401a834d000217c41ad8f83071639ca2f8c03509663e1410945ef8bde18142f84009806a39ac40580088c9b07f4060802f03121932405c0351b4601a401880011cc60d3c1c882291016286c4cd8191017a1a767b181528c9b06447a3400984463872003c64d0d39000600480070002131410a83670d361b9638886e49cf701bc0658f75094a00d40198e7f1ab138c63af873c8deb1d4437446ef8a061a82325c63f0dbd0f060038001097a085204fc6df000b1d4439440038192032c0d981af006a00cc0188009000e000c0bd8f7f000a030404f80a11c6239ec28382370d4e192c37783a702fe0f0433b87430de939ee1258e7a9c63092c7184005806a3dfc0bd80310182027c0028f8f069a032403780cb1f2a3e666cd8e2d0d42190c3708e2b1f0236927cbcf8d01813e567bf817b1f2700c406080251f251a7e3a8869e9f2700c40844f91849639b27c7c17b1efe00d401880c1004a04246d14f8d804a04227bfc035006600c46ac834d1efe358c7c5c4b506bd3e1e37284e50c961cb27bfc033006a356400284a500de032c73fc0311cfe18fc2cc8f7e9cff00d40198d59069a00c436f8e2b1cfd3dfe394834d09ca12ec73fc3590716356a717c5011f0d38b600380030a0208da715c00900021d2625d83668e57190c39540058192032c01a80311eea00143a4864704251d260bd80310d6e3e0c7c546b7869a3dd401a80310012001c0018489096612d47438501046e030435380250142192c73c86ef075610b41f68e7e800b001401a8e1d044639aa281c6430dc100160bd80c900de032c01a80310012001c00080050a0612f410a86950d3618fc32587290dca0d9c35b847d069a030404f8f811c591ade01a8033006235646ad834d07160d7425186518b321392281c03500623dd4109864708fb090c7154213848638ba0ddc34d06b906e634b87530d6d0016064806f037606e400380030002001425e82150d2a1a5c31f86430e521a8411b847d0a02140c28284e309ca18a42a4873d0ca21d742c98602800b03240378031000a3dd41098f8b1f0600d4003800300023dfc1258e6d0a0208dc34f86a10c7e190c3a48697042a11ec24084b9098a398c1c884f90b222acc18c831d0add3e2e01a80311cd63e261a6835e9f0f1cc42954213806a001c0018001091212347c284b3096238dc6d18e6d01de140411b86a10c861a5c109829104ed3e1624580350062001c00180011cd6092c7438501046e1a843218697042a13147398f8187160d627bec3a71eee1a9a7bac035006600c47ba8d591f0635827bdc52b0dd21d4439846b98c46152a11ac7530d2d0016064806f019600d40188009000e000c0008005042a1a5c34d86430c961a84372823506ce0b8c7bd8f7d1efe191e2598f82800b00d400380050006000423f8481098a08dc35086a30c86191c34b86b904260a4c7bd8f8105c60a0c1334f83869a0e541ad4f819efa091c1148e449eff091c72a4f7d848e397a7bdc035006600c47ba8d591ac2356c1a6839106b53de607781089eef192c3774f759ab212cc6b04f738ea21a52360c6950ea21b027b8c74d0d453dbe25e84e49edb03c40844f6b8e2e3da63a186669ecf049c095802e9ecb04a4092802e9ec7047c08e802e9ec317140b684489ebf032406f434586620d12327c5370c5e118c06481e708e61c4c38b86510c9e1c243338741086603741de854896a7028c11f49c981de09da4e0c9c916a60b3c16189c096a727245a982c113c1272616682bf059627227aec41b083210145024f5b8382071c0d34f5993f62f9c2078be09eaf07ac09081529eab05a40b683b89ea73bbc1de8ef69ea306340ca81d49e9f070c0e481a6840f07d41034f4d83fa1244136821c9e973d347a78f4a9e9b0a247a64f4f84fe0a2c71a4f4b9e963d36141828d1c653d2e72282851d653d2602e8f4780c207527a2c2d7024205427a1c04106bd3d0601f81089e7f3cfc01980351a7d3cfe66980371985) (q (ReplayFast.packedGroup 6 0x38923a8c4631fc51d361de8f288e9302647be4743866e3efa38dc4631ee91c461a487488e1b12bc405420983ea0822101c1f504050d1e198834684ab0cdc12a423983f208e211bc1f9046d0eae1a583aa8dbb07947af447388c211ca1b1c34906c50da61a48368854b0cd4152421783ee085a10ac1f70429095e19b8256874f0d2c1d342a1866a0a8212cc33704b1094e19b825284d307ec134426783f6099a1a1c33106850d061988340867f0cc419f436586920d921b3c34906cd10ce2318432878b119c1e2467d8dba19f236dc6dd0db51ace36e86b28cd71b7433541bd8e3606f233cc71b0cf11bde38d86f68dff1c6c37f46cf8e361c32334c71b0cd119c638d86708d271b3c349465b8d9e196a008c71100211c1e38887068cc31c4433047418e861d0237ec7430df91abe3a186ae81d31d5c074474b8eae1d52385c7570e151bce3ab86f28d8f1d5c363471f8ebe1c7a324c75f0c911c263af87088df31d7c37c46c58ebe1b1235ec75f0d791cee39d874a8d9b1cec36646ed8e9a1bb232fc74d0cbd1b0e3a986c28d0f1d44343463d8ea218f2301c7650c051d763b486028e4f1d8430147258ece180a390c7630c051c7e3ae860289071c8424146878e3e120a342c72709051a0e3928482837b1a140de46818d0606f233ec687037919b634081bc8c9319f40de40e98cda03a2008c6490021191632280108c831904008463d8c7a004233ac46108e61c543ab86751fcd3fee0218f8885eb0ccc17a42f186660bc2179c33305e510c62318430878f119c1e343a986960ea27c5c34d1f153f8619c8fe086bb0d341ae4fcb88d23f2a7a1c34d1e853ec62368fb09fa307fc7e84fc386723f0a7e4c3531f913fe60f38fa69c3b18cc70e4fad8a0e3eb27cec3511f393e7e1a88f9e9f4315747d04e7f86a239fa105c4ad0415190e10086429c330ccc70c4c6b869231aa1afc04106bd0d6e1a6835a82170d3408543c186720f027b0c4531ec10f5623783d4888b11ac2224357869a0d5a1ddc35107750ed61a883b487670d441d949c98402272215ac33b05690ae619d82b885770cec15d43e786a60f9a184c33906110c0e19c830286030ce4180421d83fa08725a9c1ff16a509ce100827284ef080413b43ef86a60fba1f4c35307d10df61a7837c880711b4201440188da10021ffc46d07fd0ace19d82b2856f0cec15b427b840209ea13ac20104e909e61008278847f07fc11f437f869e0dfa1bdc34f06f50dde1a7837686f30d3c1bc43b786a20eda1dcc35107710fb61a983ec87f711b41fd43fd88da0ff223cc46908f11136235844c889311ac224444788d6111a225c46b08953d561a88f549fdf0d3c7f74fed85b63fb231fc46d0c7d06ae10081aa8dbf0cec36f4ff78082191a3a7c19d020919be3a7866e8cff19fc0de46bf8e9e1afa7fac16b03413fce0f781529fe30164032839c9fdf019426b837e9fdb0cec2c18121056d3fae2e284530bd50fae1a983ea9faf048c7eb4fe983b60c3c7f3c15b03013f960ee871d030219ee36e867a9fc705942df84309fc3171c181435d807a0d727efc421083210245004fdd867604841594fdb8c0e18342f343eb8aba0faa7ecc169017a06827ebc46d0b120dc420043eb81f60faa7eac39d07920dfa7e9c9fb016a2492217c15d085d3f461a8851709413f3e23481ef0c6e11e2182c33906093f360df81c702953f2e0f784788d531b3c3544fc981e20fb2268c4d509a21872132c1fb04c93f1e0f5814a9f8b0d4c07883ea9f87171c1824fc186a60faa7a8c4bb009e139403c872d0cb31c4432c46158c2e18547a84e318a961aae71886aa9f7f032412b40078986154c14e8483042e001c393430786720c1a7dec3390b8e0c1a7ddc16b034d3ee622a83e29f6f07e404882389f6b0e741e7837e9f532d1459e8fa9169126f64e089bd1f6a2b9c1688af29f6b0b141648b14937b27044de89a9058e26b27d9c60d0c0a16ba7d8c12307fd3df61a585071efa3eb27d7c1bf038e05327d6c1f9013208e2391c1bf038e054a351c48f0922174a333c1e70c5e118429b833701920b8438987170ebe1d0c33e86ab0eba199c3a08fab04ae037406f85490a9608c425e804d012200cc28084a504721a9c35187110e9a192439186990022120c10b81170af206f430181570b660c1a7d5c537066e032412a4fa98c4616dc29285db0a921d543ab873e9f4f118431784728c9b02f4326805d005d3e96255803510153e8e256850103f2024410582370d3e1a222d2cf830c6a18722d1c5a30b4a187235ac7510d69055625784ab1cd905460a881c102a93e8607d83ee85470cd41514e1d86623872137c02f1eca09bc15b4f9f81420ed27cec16d02d20ed27cdc6d11f331d7c3554f9588c211cc0bf8f938e2a3e463ab86749f1f048c0a94f878a963e1671886f89f07170c2e084a09f0306cc06e4f7f8b8a114c2f64f7582ba10ca7a3c5370a9539fe05083b89cf7114c716c32b0bdd389623081e91c3a11cc711c6d90e331c6c38c4e1d83d20d1a70cc5bf02ca0bc26adc46b0672174430e435b80860d6a0d5c55d01f609da0d4c1a9037e06aa4cdc483133614aa104c4a9041131ae262805306d131a6103807780ee319e34586558ea6195262bc0390181313601f8199021116c61e183dc8b5b16c430385ac94371bbc346499b8e62) (ReplayFast.packedGroup 6 0x440405c4b05861e2c12883c0910175441617191038a023eda880c65f0d1943fe0cd8f40945728b45158311147943f62c882dea1f70b7c87cc60b0c2e169a87bc599074543d61c384bb21e7013c1b450f18112054a877c4cb06f943b62ce83a2a1d703c408350e995d226bc1628b0687330e64259835ca1cf14dc2a450e5866616e438f50e3a1c62c1c1888af8a1c70c5418d8b68a1c318c4817c1e5205d437e36d875ca0e7156c83950dd8b72176a0c1c0b503b2060a86dc1ef024611e43038400a1b3136c83e839ca0ef033483b50d78246053286ac035095e0a2c03c8c670d6d434e0bb85d10891434631c85aaa19f18e4864500da01a0d1a866c15b0b720bc2865c3271f7943260f684788d8f1b1c393467b862e19ea863c427081e2fda862c5350a9119de3a08676a18715d415250c18832105c4f64403825a100a7dfc5b71f7d3c6e0b381a08e9b360c3a68f1aa17f109c7ac40f581f203d40ea50bd872e2cb285dc1e10636189c1658342a1730ce40b581d4a16f05ac18345ed9e9a17b2847c11b211d42d684b8f4aa167010c08350678652419a805c1e9201542c62df902892c705ac7e146ad857e258a17acfab0d5a0bd2857c1e51f5618c47cc86d1068d42b60ae8180a157076431180b510993e060ec86690cf23e02854cf6b01b9212642480dca14f013410b50a583ae0602851c1dd20bd42863068643056d1c5e01d808a824b049415946fd8dfa1c5a84fc3251f754276159858704f1426e12e8e18a1330974178509781de09ca84ac12d0801424e09184009f7f18947df509186a60d44223508f8af60a8a846c01f0201422e33e8700a0fb01a406f50758cf21b2a356c6c70d5919ee0ad85b90cf6060a82ac12318d1403e0ae84309f531cac2414f7f82be0bc25a4c239009a00443534b458b9e08f41834b41867241d259ec03b1efa00ba596c03d06b12c56269837c960705b422881a6909708ec4254af3868a2a5e0c18a3b8cf21b624aec0cb01b9213e3a48432909b1494832484b84d600ba37dc16702d200ba1d1c95d20aa2d1484583a3152d17b6156827687472cb45a28a3b1682257458a83a30bda1bea424cf690d0117b629b80c9066e403c427884b015e02fc05e824b1e52037429286631ed22d247cc86d70c6e3dfc2f68743068e2cf430685b3041a0af4231871f052e410c57946fb968228ec0f68b45165a2c548078fbb160641f45a486f78c6e11e22b4c70b0df50e8e5a2853712ba0cdc5968b4114762134424845108aa2cf45a48fa908c614942db831120ca15243a2873d0dee3e6438f83bf1f561d0c26183a31f6e15a42a78684a11718c458a506782d63ef281bc361078d2d068338b4916822d144ae81e714762a5c0648b15165a40dc057908981ba3da438b8ff8a06f42248078f5b0a6e0cdc31781e708c2403c42688491ff21d4c71187130cce0af47cc8b031f561d0c174820d0e3e15c414b9036a113403c426884908a63fe459e86671606193e0b285bf0c9d421e7d5908584620932841c6070c1a17b2840c23f0499419e5a08b4512ba2a5c58a81e7201e21344248ff91c46199c833507f87421be41e2507d8c6214942dc831120b141ee2c2861ca0f30e8483bc539078941d62e5830520e7155c30e50718a720952837c4e520db1cac345506b8a2a08fa834c5cf060d419e1888b02a0c7171422785ec9477419c5a48b4512ba28ec59680b503b2403c54b80c901ba198c3328f991f223eac1188b1520c62c0c7de815702fd419e5a2895d14762cb405a81d90c46149454b9065819214dc794506382b60c3c0c15021863a4082830c0c901b9417e3128472a07b0c7481e505d83b2388a82dc62720b30d1482bc5db0e961b4a826c0ff01fa00ba807c95d209a0cac5968b4506162d243118525162a0794807505583ca2c52829c07101bd41460f48e22a09b2d14826895ca09f14dc816504d947607641858b1520261b643348679165a02d47c0504b80820d62816c631205941260d9902ea08f03747d58f990cc541162df83a10865410e7b282b8a08303341e3503f9c4a037281ec1db1c4540ee2e8844ca07305640c0503785722bca81ac121056d402629a9008a067032c1e383870a9540c6064902f868a403406e502da0261d6e80185488eb31494311815d0b6e0e842ed8759086519ee2ed867b0eb540ae0c18fe39fc60372814c1650865409e0e181cf0299409609082b89f7f3efc2394f819f02060a811c4b506ad40863138344a03f05b4225501d8a6a0f1280dc4d706f940660ae90178b6e10ca807c3450da61b5c3a58741201d1d663678758a02b082c50dca1b0a5515360bb85d10895151e2a685f70a8d404e0ed90118c620d12807c5db0bfa1522806c6690db1402e31983449c4718cc1a28e2308e5402606583c4a00f1d042a5500583063e4c23950038db61d1a338c6710db140062398fff8e321d127fece2501bd3f9e29c82569fc73da433b4fd5839e054a7dfc5db0e961c527cacff91ed6037a342c6a90d093df602a805703a93dd600886829ea306f43924f2981ba1524712c66b0e8d31a61b584009017032c06f476981f6157413c4767829a1d96009801f02111d8e25585da8ccf0ce4333464d807e19323b0c3511fa909be19d826e800f07dc003475f870e3d423abc1dd1f291d5601a8c68885f118c21747538662))) (q (q (ReplayFast.packedGroup 6 0x46c46d251f5889e112a8f9c3871cc547c625d912e80f700d403d51ef9ea635d28f6cd3d1a660ef466851eb82ee05bc1f64077806a46541c3804f00ed3dae09682b881b33dac06c4215898a085278bc70b0da5061e69683851e2d06160c281ad030d47a630786090bd13e4e8518f93030d2fd65fc8a0f081e2fd24b0c961058625328f3c9df059e2eca8f2c03d0115477e8ef8a0f08362fe28f1c9e108362eba8f0c1770611477e21084191411430620d90c0a3bb16dc38f51db8d361b9463551d999da0e1473151d7877a0f128e8c01523a147562dd83a8a3a70e1c78b4e659cca0ef46ac51d1803a022a8d9c05b06f519360fe864c98cf00d4633468586961a12137c49d04dd40c60f291b2990f14dc64345ed80c217b27efc1e520613d767ef8f5ca113079c8445127866e449a83cc0cd20f141160b29044a0c307948304e2383ce388a8dac129236944b6090912ca19b0c5c866502183b64082581c1ed16053d860f78f8e88d711ac7b051cf82d60c228e6c0910a0208da8e5c435077147260018108a12b163484a51c7898e132430e51c58aea0a8a37ec4730dfa0f1a8e1c025002e065c06051c182da11228dfc06306f146f60e381c1034546ee267837aa373186c309846d025610048dbc05f03a946d610c82b8a3670cfc7cd8742a3630a146e851af850a3762633cc6700e51efe83982788f7b1ef43df84a0a35b076c0f281e112252416477840f120946ae186830f146d46a6186830f14693d767ae8a0b1eba102c5f851a78a2e02ac22983b8a06714d406586d90dae19a437f87412066037a8d2c53b094142260649088a347032c29a83c6a34302a421e83b8a33f182430785e6a33b18d42d3519b8a6a45b28ccc3e92267122489951978912005c0dd5195806a4572604cc090e5d464e01a804d2323319c03c518f807e041a8c6c65b0dcd42fe0fc84a5217d462e019875ea31300940804755809a1d528c3c0ef0201461637a83a6a307051c082518185160e8a604c4a91811422e84583c4a2ff1bfc1e2517d81de09e2237c46908de0f7a8bdc037040d191632291798dda0e9a8bbc4b51ff50eee0558517077545d60778106a0e30334838516ba2d611ca8b9c65f0cad45c6318853503ca45be8038346a2db18bc7fc916b9ffe152a363c5bf0d8e426a8b4c6310681401e80386d680f7319c03d516781e20fa27d0c3531f41459602d8378a09318dc22a90c895e702d40ec8623063a412457951638ba205dc18350598c4e16dc82c501b80ca406a896c2d7057144ae896912a842b014c10a516199ae0a14669515f8b8a11128aec4a9040d456e28b83b8a2b3024c1de80b8a2af115c0b6845ea2ab115c22f915382da11322d8c5b1074f024c27f83a6a2a312ec1c3804f06cd453e25e90a6a29b12ec1c384e4874f0ef41d3514b8c1a181c2f444038b1a100a8a4c487090a0f241bd801d076d3dee04984ff077a3dec1d35147806e00d46655145847605cc1804235846a1a2a8a1c4351f91099e0ed8af2801b003413351418db60d1a89fc62d068d44f61e483dca277124424484f8a27312c427c51378a4a3ca289ac059041a08ba890c017003e022a0fdc4bb070e013c0fd511b8b42139287ec6a70cc2441a86ac13921a930ce1718c7280b330cc11180589f5b125c11f4c1d8122024c6398c0519311a0e37286828d0b141c3428fac80b3016460e8cbb994612a46294c1d80b23074619466d8d7e19b265cc48f0a6132b688d872e992b0ce419d80ef04f5321e87386ab0e85321621a83e699070f0c1ef4c77809e01e2627c59b0745312e09890fc9883004c00f8106983b310460e8c53050a31f2620d121192a328c62984bb0442302c1c380350d6e1a2c39584e50b36087c6454c1d86720cec13a82730922007c10e4c0f891e0872604c693040d301619c87118a2e02ac11f41fb86d201e420a84e480b330cc89083390676310424284a3090e122425984b5043a011c00e801f00b208fc13d8c0518120e0419c833b04f607ec6418c4f190e12ec01a82070d12192c642836883f70e0419c833b04f60744305861703f6154420085a71f8232ec6568599067208fc25d8c7709ca312c3888728841300d414282088e2312ec1a48710981330cc620833b180f121410e801306b11c4632586870e22141c28083c3076e32e2602cc1d181e30646028c07181214041a484bb03ea154414286870d1208127d4cfa909c942fe280868698ef0e1425d84e50e5e1a4c19d80350ebe08240988139050a31da7accf5917be42fc4f95133802e3e2263bc2df18ed3d661f88f59081a10544fb5131891e0eda620cc41186544be254906f04111d4e3198752a25b10542138984a257261c492840f1311319e6338206a253129c2cc875ea24f119c06681bca24b140c3204c41a2420cec7c48013002e010c10e849103a2185c2008fc1188132161f88fc11909448e0088690a2430cec88fc4d700ca08721c7c38f06b9447600e80c0a2371a4c1024a3b9476060288cc4b31ff5445e049869118e3198405d4c6f879211f2619cc711866445c7fd8c6e86c712ec1b15117986612247e28c6f03a2185c02183590716100273fc4351cfd445602d837ca227026428383a8a223024c05d473b802e0094060456f8d1e1cec2b7510f872a0d5a886c4b306ad442e07d855d04f544262868530a203) (ReplayFast.packedGroup 6 0x149e2ec84ab0a4d033606692b8a5e70cec2c1861ca2b702ac8ad4f4980ca4bca758cf4904393ab66d182851b9d33fe7568eb1070e33fa6b8cd5f050a35c28f9cced23e639aa979c4d706f54bc68d7838323614bbe8398274a5db480c90352eb8ab2155430e507584ba41d27f3c0cd1fcd4ba60c092e79f221b4c19f52e58afe15f425052e38c621b747128f46a4cf14b4933500d83ca4032970c58305b6434296fc2db204917c68ac85f1074d403680680dea5bb097c15152d989d64b621d7c3af07a94b6e11585aca5b313c47c152d78c6a179a96ac58108010f961f2844ca47f0ddc91f92d389a61872968d1c709f14af687192bca59f3ebc0d152cd896a06ea965c63908f14b260f2929aa58f18c43118bb4a58b14dc92052c385ae3d5a960c41d07454afe0f28344a57b2e4c1868b7aa5770794318903306891aae29b82570d5649063149240a57314e483b929504ad4ade80680dc829704840a552b58a6a4a6a959c0cb21c149fe100811d024249fa958c04306b14abe28983b2a55b087c15d52ab89e613b47c152a9a0e241dc94ac6ff0d611d6e318875b068149ce0fa804d2246080a2a1c3a10a6a188c29285b70a861d1436786ff086649460d983c4a3eb0f2c23e51bb896a14c238ac71524a117b607985eca117066c94a46218c561882820c1df24e52eb63148bac8cab17148fa42c9859219527dac53920813dae256917a92c716347b543298652258a5e3c46721152f0e5c38fb4920b2f0c5e78405178d239e1e791ba8f871f0c48287ca8f874aa43e1841511cd4aa6213840d0f792f0e20c8bc2a54f10e40bc412d825a18fa952c36b21294a8e01e8f8aa54312d41ae46718ce20cfa5bfc30f16fd4a7e2028a02a00318bc8008548a007400c9455141a2821d1a94ec4cf079e14fa94dd0112007400c940529980a63dd270fc04d009e387a94bc4a9095a3caa94ac03f249d2f0e2048bc298cf013463349e99786102c4f45293861e4a4a8b5c62f22d5499601582011fc205e274fc04f009a3a7a2aec55d24c948a64f28421177d28165029228a00f18c48039012a527056c1335291a5222f9a944c1e105a24a2a8f1d1e308424a22948c42113ed4a3e20d898ea51b03d41f4524189c2152a914d2410842102c5e350c1a18248a44f4841d14154a2e3188346a51310644ee4fff9ffe151a943d22921822772942c4bd225d151631885452507400c80852818c6215225c3c34f069a0e7238ac71506220c745264715970a0c3c53f46f38de61c52541ca8306220c745284a8395060c3c5c3525b8c26496a83ac3131c3241d4856527f84ee12747b1527d838e073c0568f62a4f714441e583b2a00b079c80250459e2e411293cc31516d545fe8bf86d8a00b02d4802497192e20c7c4a6527780a6085a934c31b24d1437629290dca4eb070423c4a5f86260c5452f492d86320c34496501f88a2407a310c62d0c4149ce0f081d7125d49c62848530a4df2c5c1618b54a4db2aec5448315154549ae0b58325060949a618a8b6ea4cf14bc25040d981b211ca92ad25513a5499607d83eca4c7113c2f3525fa4be4986930896f059e2462930c2cb059a249292fc3a3129a0b4448b4a9f859a0b1c5424961857e2a7a356c6ad12c225ba356c6ad059a0b1c4a446ad8d5a0e8a92ec039011524e649c831b063a24aa49cc9390632257a1bac37500cd496e1e79092a4531084914512b826244aa92cc019004e030292bc36f00cd4476009911ca4ab0b3c5834259819a0962310c6211761494e1898b7096d30c4c5b4525194b22db418b8bb0a49f03c4081524d82260a825facbf5249e4934504524f884e10545f7524d881a280a925c4cf06fd296e57b8751161d293e5278b1316de0c4c52d4bad8c5618b45d65249850a376a923c525173948662329218a48b3c041c48d1ca4870c7c5da524193ce10244f64a05883e10742038a04a3cf479c589523f899e0dda90fc485243d09be8da826ea41f48549074a53861a0c6418d8a52a45f0b4416689ae96b30b345ac522da45a10249174fb59f6a133c1ce4b8b884610345c5523d8962131a90fc4870a7d2a5e0ed8319152e487a91dc31906362a0a91cca13063a2a62527ca4f14720c3c5804a4f86320c34527522b86320c6c51346198c36183c30c8609245548de04e809b03a948d6009801501a548ce07b82f704e548c612e908ea37318243099093237211e2917c407172148b65d2841d171546e626791b8a457134410e4f9383ba3e4a914c41b083e2f3a096c12d24260aea913c1ff040222548f08866a44b043415d5223863242b2910d07923ef1bfc36c51b9a3ee46e290fc1db06320d0a90ec491092e14fa90dc2cb074548662b990e4a34b0dac1fd472783fa080415a470b8e161c9a263c4c709f114f629e91a4a367424c8d98f60a42f00fc081521586a60d3c1fd521384020d4c2ae84a0a42313dc2d7520f9ece10028dcd1b306ee0dec86b801f23720634084520d82da0fb2905c0d303a948260ee892ea40f2f5c2b38b22a40b2fb42b38b2e8ad341142b49078a40715842b683a2a4031afc15146c788c61b1a8ffc025003e034a8fec12d05753e4e18f8f92a3f7182430985a68d8f0cd43634fe59fca11ca10ad1db0429343e67b82851a1d47e60e382ba8cab044c8e246418caa19028fbc01306f546be8d78daca363)) (q (ReplayFast.packedGroup 6 0x3a9c16482bd045e3fc41ec8fee85933dac344869f239a440c34886591ee612b403b867f1a0a00cc08c838118f631fc75a821f1d1a12f402690a70eaa094412784e309ca01e408991c501ae15042c982c90d7e0bbc390475f9d923ad409c8c768cff04641c0807707260e6c7648ed1094a12ec1138e371d6a3dac836911a87b3135c10f86df0439046603b8ecf023211dc1f1411980ee0ef47658dcf014a02a400e800b19023b3c0ea81191d920f244738dd706f60fe424783b30876187423a83d8823301dc6858e8d0cfe34141de8ecb1b9e02a4052800b1902075408680ab1d4e046463d859906920134019850103f212943af914d026e1ca434f864b25f247348a8824f04a22f1a685c077023219fc68283bd1d96342c764821f1c6e3ad42d0932a8cff046403b83bd1d96373c05480a5001632040ea8dd50246375c764838302823ad42d08dd3094a139439786930cfd375e1e491be9bab47446e74dd3897a12ec7468d0b1d91373e03b83bd1d963b3c6e984352396125c7e48dce9ba701dc7664dd18a2610ec1dc4d0b87923d2208cc0770232373a61ad2eb07d9046603b81191da118f605283cd0769046631e80771d9e002c64083bd1d9611d461a927b02323b3266bc69300ee19fa61ac0771d9e0ef461a8eca986f463463b463d80ee3b3c1de8ecb0c7a30d621a8ecc8cff3dac71b4647864e117a31ec0771d9e0ef4765863d1d9a44ec8a1463d80ee3b3c22c819d08ae146c31a863d0c1a17a231ec077077a3b2c7678c81001649ec22b863506a2187428983b9004e4aaa08cd2eb228503a621d92ae80ef03a495880e900ee44346ec407781d20ef47c283bd01d2374c958807681d337441de8395072e03a47708d091daa38ea074c397072a191c6ec8cd700ef37546e8804f0066375c61b8c35069210d48ad8d9d1b8607d4048850100ee4bd495c863d01ae035497c90f5023203a433f4647872e0e546e88361077a010c3238d0d1dce3b8c0788f8909124052323c0431ff612248a18647072e374471e8d0b1dab16649954dd1877a41ec1c58dd11db23b547fd848922863b5a83dcdd31dca4ac46e84dd3a562374a772d149079206ec009801522620dea323c6471dc940567e083f1202a3e8c83d8e3ea02b38ec80a8ed4a0f73b6480ad2b921e93ffe95c83c322a13e8e21a83ec9f0b0d5c5968359090e343468480152396342a718c285051a373265dc1ef02420b5c878466d8b064b7a164c1130cda0b22653c1d9016a4192651c5371c623eaa64ec30f202532661629002991b022448b4c8b8966443a522c52b260a1ce2515ca2b14a6297c5224c7d896214c2639c49707d931c612e8eb288db11b483d4c53a0e609ea619c623226d30962448530835f0fe41bf40e180764bfa06dc0db035e038260ec1c503a20532605c62702ba099a2fdc5fb05e12ffe31190dc95cb3ffc7fc48479f0a41e2414c5830b5d209621b83e69043480c90247b9911a222401747b78f721edc01746118c06486c4fd4603859a0b444d84553a43e49c2282c9d5169a0b04584432f89da13cc25042e5891e0eca140c28117c2102c4fd4281881210844f942658932122c2984261891e121c27c420b8b060ada072c583204901ce04481508017314c02c81f717fe0ce4197833b18fa002c0398c8d05022a1c5728af7104a0a4c14e829b041e322c11482271976302c4a58b01040a00d40f280c9251614dc85786310d121b6436881bd0e3e141497c40738016314c1208247049231cc6128ca7001f440c34f86891ed5002e63e8c53001e309401b82850015003e12182471865002e63e8c530672002c1718c730e2209141218c99194e309427f83bd095a082c60e90150d220c5c638400b801e0cec197805917fe314c63e800b191607dc6468241048e09246398c25194e0bb460e820b1f461a2434882510cb2039414e820f0c7a20a411482271946302c423854121be01ca072cc53048e309460e80590676208499d400f86760cbc02c8bff18a631f40058c8b03ee003c1308263150a03946468241048e09246398c25194e08cc256820b0d121a1c25e82291945039663e833b04c22b9c308860b06160b8c1888c7315ea09142f4400b8526080c5428ae70d123dcc35a894915e2079406485370c62154c132800b02be039410b81bd0cfa130c36c875d05ca4afa2a9c0c903ca12042de8553042e180c38f875d00a21b44357867d257e0b9c12a4c7d86720cec63e910b19394cee9398227181530ce6198c8ca6730ce419d8272a66f000c01d91c9020e0634328533583c207944905333a4ce17a2998c5010a554a660fb9298a65f12d4884532d80820302995c4a9232a41b48a6532982da07b422881a4a64f032442453258b020fea991c4cb06ed4c560ba9314a64302941db531f82464c760f5814ca6371b7c2ae863ea63305dc2e88304a62f1604634531582e200ba989cca1086a327a82bd05706854c460e4844ca07705dc81d530f8b9217342505189802a4622986c4c90b0a1282985c36318210eae23384630132141c1d55309833a0422983c5810b4d4c163498f6aa6073dec2b6820aa603140450d436388ce11941b152ff81e200ba97ec64b21e94bee0278364a5f31a7c04a823902be18f2039d2bf068a078403952f7803e086413943a989fe0ea297ac68923294ae637386932329) (ReplayFast.packedGroup 6 0xd4c3ba87b70f76111482485430f4636343e044458046006c01680290f6e1f241a987d104ca1e7c29281031c2103960728ecb088a2294468444581ca122c1a7835307fa071c1a892150c1a11347718ecb0889122e0728ee3069a0d4c249848b04ca12643e487910fa112667658265069a0d4c21089110f22242a245cee32092122c3d144938f5a0392245c34f06a60ff40e38351242a183422687fb08b9111622b87fb0f8a10643e640e581ca23a428387ef20921112201c0b511610b6e1d0901c81cb127424584990926106c20c84170f7a23c44548089112102de20180b701ca1fbc16d844591e60d341a988ed04ca1e4445f42dba09223a422290510932124c245849d209223a420d87bd083223c4222863503d600b4014801b10720c34439832904ee49fc2c182db0cda054c11285ae81cb02dc44687db01ca1e6620288c481cb102444680b70fb60d341a984050816241c3e28445120619d43cc80e50fdb0ef46c040e583ca205c29b8631093a00b46439003041a0af444b80e504ed1f6e1a6835106a61f6c82485430fd21fcc20387e107ae20cc3f647db869a0d441a987db0ffe399420388ff11aa22dc1eb88e310670e8478c47db8fb6203e2b688328fb72f1c1a88353101e117481d844506221f6a407c79f0f5309941a68353080e1e44456479f9cca0d341a983d704ca19d43cf879111ed1e7e1a68353074223743c8c5251e4919d61a6835106a63c6205bc0b7081202dc2018675083223a233ac35106a619d44798543117e239420e88a907ae1e446c688d68ceb19d445f40b7880602dc2834675901e1e4485588ec8a0f22fc45880b50f2102de33a888d10ee111418c87a9088a1e7c18e830f02f60d441a980b710fe40ec22e40b7880e18e418784c50b5a18342f488b1016e13dc45340b7869a0d441a980b71cce3c6438686890d3e09142838eae91630d341a98d808f3f111418e835106a624442a1840711a223ec45883d711be36343cf47a98746102c16e87a890ef22345e346758806223433a8bc702f60d441a98405088a0c3c61588768ceb05ec1a8835311d2111433a830f10e630ae81d84588ceb1114319867511ca057466b467583ba0d441a9903b0cea21ca5e3c34d06a63bf2582ca3b257d294e05a90888807223490a834f06a63b8c1fe81c106a2071c306844d005a006c201845d020e0682452cee3084200b4011802900361eda3d6c3531dc600b41a6801b02f6040c6fe4403869e0d4c1fe81cf06a2485430983d5038e1834226810d1dc63b2c201802d004600a400d87fb0f821eb43e687bb066a10643e290490f921e8c3db87750a6a05741d081d901962f1a3fdc34f06a60ff40e78351242a184c1ea81c70c1a11347718ecb005a006c210841b11f6237c483904902061fec468879f016a0e846a5489f8b0616aa44dc1db2159141e04985070471225e1a683531d992236016834d00360d4c9848dfc839b073430e48698b060ad2406c16b06012026014801b01811f7e5828a528f0300b400d93088ccb14dc406464f8c1a18142d544c58c6a16aa235c4c524ed1116235889b088a3a9c452802900364124060446b888a02bc44f880921121e02222c7811d4e2294235889b0c9e111422a8f84888b193c75388a508d6226c31b8781069e0d44615888d016a09243ef84451e9e0f5430785ea8c9f11ac44d864f069a360a327cea7114a150c44b88090f02032422a87df03b2057406e86651f2205fa235c89f0f02202476490890f023a9c45283530c9e225c2358f848c9f10b4404889f0f023fe43898f991f5608c42388ea7114a223422c864f20ce21a27c2c88d016a1f7a764c89f1856146c7644f1f83ce42a42394ec9901214dc44987809d4f22342ea889f04ca14946c8c34d06a63c922a1c44f0a8530ae1a683510e9a22325c3c4ff2531224e0f39000912313dc5c347b39c7e09fc727454386a20d4c8af4445911a1e04448889f0052006c1a8835307ba150c6c890490fbe03043d988970b8a113c22247b38f0202d429a80cb069e0d441a983a102ba3b246158bc70f66043408a83fd112536464468891113e0d341a888a504ca188c2928d911cca225c1d08f1e9b2322343c0802900360d441a987df018202d433d8d9110d20e847534543869a0d3c0ec81df0fbe1ecc044839d2092136c4528543112e39962288e649dc70d3c1a98ed782460ff276ac1ef25953b2e2c092149d931e04014801b06a20d4c7e78455111a03043ef8d8d874202d46c64ea7a076225a732c16d212138f67938d29070e3c4a71dc525200137660f590b89bab39947364b05863a28aa529ca2b14a62c120c7c017002a063c0bc4dd3851a0a0c6ce4dcf8bc2177430e4d0b864a3fd2682c3d12469335e0ee8fe49903134c2c091148a131424285861c86e348dc905412d86e216340964c7b8b0631be31a85ae938f03ec31f47558eaa271c16282c116252fbe20d8bee96e74a5c73684a51cd5272e4f183151395271e4dd82bf13bd1d7e18f8b728eab2bc44e382cb16a11c86269858106fd19fe5cc840d17290b8e2cc8e50801b0b8c00682388b271da436f45418b020ffa271c58d23f90b2687e9102823308f42e7830880ef335c39780770cfe34140198119070238dc7b586910cb20b24768839104521d7a164c0771c6e19fc08c83bd1d96136c1ce8c6f0792)))) (q (q (q (ReplayFast.packedGroup 6 0x1df43d690a50eed09a61a388070f4a03241a386d9066e1f1c08981bd224e118446d8901201a0f5c03888aa82c71e9419b86010a6e1e6c3e380c9022606f2073c6d10d8a1b5435f87fb035a08a411382bd0f4a08040ff81b102ae0c0407385ff0a6e21e43b787c70622057c0b1823510c20a9440982511c52203c67e4235840207f4271880511d6105448440e7840207fc0ab8301036a06cc3688f990ff6189c0d68229044e1e9419b825704aa1c7c261829d101215ec2b985770f8a039c0dc82eb1a06429c11a856a8373215c402887a81cf08046758e35214e06e417580e704d115ae01a82030ad6081a404c78f100e23aa14ec6d11f3206cc3d28255012a095c10081ff02ae0c0436281fd09c60a743b5877d0ef60c440af82eb102638d44078d02853b08040fe84e30da23e640d987a504ae0cdc31381b50e3e130c0ff815706021b14403886110f21dbc3e38575053a0c4471a8d031d8a204c01a8071225d201e36b87410db219a43d281ff25021ffc83047fb8ada209a0d6c201035a206a3f6c5b30b6e16e491341ad908606b43d2820103fa07fc31387c5100e1de441b884503ca4afc23285370db21b447cc87fb02ae217418082b50fda208a3fdc7a50ef2032419b820103fa20e43fd81bc835b08040fe81ff09c62074423883302ae0c040d6885310ca21f41868808835b08040fe84e3103a211c41981ad0c4e1f141a286d11e9621767cc820103fe055c18087a5066e1de440f884510463eac29b85b905d61c7c3a182971d65211e10081fd10861f1463c8c6d19123144149827d103d210e1008f4b10a520ce40e820103fa138c3d2833703fe20cc429890d0f42219429b863103ca0afc94586d90da22064421871f061a16cc181887c9067207410081fd09c61f1441981db20421b643688f991e9620e2421c7a5066e08040fe81ff057e3acc7478ea90536093c0de48398f4a0cdc1008779103e21140648537037a095c14d82951d6520ce40e87c50c4e08040fe84e30f4a3d2c3bc881f108a1f5495f85370f5a1b4440c90e510451f1618d87c4903b080440dcf4b104d20663688f990db20cdc06481e50e860a7c0de48178c4e4afc810877685e7400444c400785e2001c17948138f4a08040f981fd03fe09747528e351d163b141788d030466083c8ca803525f21a22407c03524e5202615f8c70900f08047a547c58f8a1eb418d831d0fa9201610081fd05b221a2401c6d90dfe41da400c20103fa07fc18183010c1a47e23ffc51b015e0932003c233000d1fee08682b28f8708040fe84e3093e123424d84951fba21a43e147f382464b523f7c41b0f611fb62b890e48fd3152c3f0c06909b608ba3d4c1fd0f511f6e176829b053a3d423e9c0cb20191f463bf877d061e1dda3e6c20103fe473a332c1e50c6219923e4c1e525151f1641388530622208a3e0d01f08a21814864478b8b720e84814475983fe0934185849b004e0edc3ac879b11b622743fb80cb03ca02d406e902f0cc617dc31386f9121a0f143e083a111e91d660ff824d0616126c01383b70eb21f043e2878b0f421ddc3bf85350a4a40b23e2c7c50fd61ff43ee852503ca4ad23e2c0b503b21f1429a80cb256630cc45147c591c22bcc447475986161f3419387590f8a02d40ec87c911c22364605888e8eb31e2c3d087930eb21dda3e6c7cd0f161e4c3bb877f0efa1c3c82290108f9b1f1405a81d90f92223c437863125251f2629a80cb2566037444a907f0cc51f163f587f10fba14d406583a103ca45fc80847c1891a00642278f890e991ede18892be8f6b3f048e047a58f6a1e943e987b72092204a3dbc8070f6e1d4a3dece5d050a3b0a3d2c80710020c640ed88190c621e941a186d90cf21ed43dd8fe910091eee10081ff064e3f823dbc8010f4b201c0fe82cb059a0afc3d2881b0cda200a3dac81d0ada20023d6c20103fe0c9440647a985ba13dc11747a384021e7e6e582851b3d17ee2fd82a28ea305dc3a847998c5a40323cac5350ce91e462cc8eba8f1b12f425484e48f130c6c53a478584820c223c0c317162d1dd60ee81db03b225b23a8c20103fe1744184470f83b607643bf4447889a111c2e2845e8e17006c0e780cf01a2054c070814e8d8746b419f46758c6245ba332d03325151906038900c8a8714dc4239280892714dc24945078d861a2a24ec30b2015126631c92108927083412b448b8b060ae2222c38107c5100e320807886a715cc385875086a318a4653434f83c24a2a1a6c2c71c390cd604f914c85b7032c16d42659b360a146e1425b8dfe1b3c1d09251202d006e00d834d06a63c8205bd2010d9100b618e8c0a8037006c1a68353005a066c6fe402d9012006a014c1eb0342071c0a7402385ba01ca00dc0b7003600a4011802d04ca17945e3828310850396318854a805b1014072402980361e64072401b80360994011880f11a9008e1a683531b221fb433a401b81ca006c01180b704b641242a183d7005222c401687950f1a0e8433a402d869a0d4c05a87db0f0237f2014c465119a1e2446087e9117a19940ec815d0812032c4688fed10ba0cd408d86810cfa3da43a0870f201e17cc1a6834f21b2152a011c0e50046101c453402381ca008c20387848047039420184070fc241243d488b68037006c20584070f69006e20583d7005a008c014801b06a2) (ReplayFast.packedGroup 6 0x19a437f91270dba3ed408a811300e2139a13ec7a50a72119c3ea81d910a601441858337065a209c17087510c4e408441d86d90da216dc82c86cf0dfe3e6438f84ab20323ed483884c10a9e09f224dc49b004e014419583b7064a1e6c46d88c910f2243444e86010db21b3c3e0878b11e9210e35e814c89e3018c8db44eb89e213ac250483f816a3e0241cc1770ba2434c1f58304906f07ac7e681a0906709e47a5482b81a200ba412c1e71f29208e1fd90950b0a09da341c1c300aa3e3a1b3c68306cd096629c825884b714d412d481f81be03740278033012601e48b980ba903b3ff492044e9808643aa273d1db08d511ee274847b09cd133e26792d28037006c93340e180360382197c01b065d206e00d93329027006c987480f80364c32403c01b26291bee00d86fa9003006c96c47ff80364b923fdc01b20851a7600d869c8fdf006c93e47d98036212a29ec01b0a791f4600d904c8f8b006c59e464d803619322d2c01b0b491f0e00d8f828f6f006c7b246bd80363d8a35dc01b1ecd00be00d802e8943006c25045fb8daa1b4435f85fa851f056c12e828f0d761af42fdc6c50bf51ebe02887bb06561f623d4c02b0032041a3d3c20103fa1f1442c4797821205420e6c1cb03991dae311884c8d0b07941a346018c4e1eda072c53701c90f6603283d8822f045c96e429b83de0a6a137c49f04dd06be26981ae8ad71564412446983d24cd2229c0a126590f960b883e4869b15f48ce42f387163b92176c0ef267103660f380d88537496c8dc426f8b0e09ba13ec1f90d0909461868a5e82c7034492b40e783b6488a028c27d00a21dfc1a690510f2d014602880e7069a09f4828890081cf079413e816280a30944073889d00a2079c824889880a31e9429b81ff00a2093428d834d05e5014644487a50192039c057824b01ba198c36286010a460a6c028846108c622643fd8894853711a413e825101ce080470c889508a63b0a028c7a50a6e3e643a18fab0d8a1db4064846904fa0cdc17582ed0c92014414d800710b21c7c2b5862f113118063d28537019203743318f990e863eac234827d066e08046498ec71e520bac314864911420a6c30045ff9da601dc6b6456b8f4a032412880e7066e08040fe845521064894424427d84fa0d36128904901cd09f613e87a508d20c3441f8779108a07a429b880725160af43e1881f058a0d343d383a3053a105c415446984fa08040ff80e71fc21e943be88791046079429b880725160b3415f81b884fb039c1289049113209f420c84171142220c14ec0890f5109f63f7889884a309443bb827d0f4a1fdc29b87dd03ca15aa13ec20103fe039c7f082510fb21f5418687dc84a3094410081ff01ce3f843be879b0efe327436887a50c621f4429b829d02b61dac3bc85f908d237346d0822704fa37722fcc02b00320422234c6c50f4a0cdc10081fd03fe371461c8dcd1b6a36846fb8cdb05da12a402680070e3d0a762ff87a504a21e6c29b84db200e1dfa128c5f90bfe039c1288637053a1ffc407429d840207f414e84e306761e942fc85ff03b20324073825108d207fc7f083370042009c216846302ba499440085370c62404436c86d1037a043415d85710b061c7c2df887b10e2045420887af10d607bc1eb920a90031e94064820103fa200495f833f0c5a0af44348908900308040fe84e311d6118c3d283370db206f4086811505660b5c3e3456b900e404214ec5f90bfe039c12886370ad6146c14e8801101f23d4404c5c5089e17aa400d04f0f490a762b5851b0f4a17e42ff904f10c2057423185ff03b2496446480b505391ffe0ec81628ff718dc8314163a022058c3d245f98bfe039c10081ff1fc215cc44e925903b21e940ff824d0a36222465380b50bf218a414e88a10c03201442c45ff840207fc0738fe10c0217fc4334601861e1fea128c6010fba094410081ff01ce3f8443387fb8626209a3e2cfdd0f611806128820103fe039c7f086010fb20c343ea4601840207fc0738fe104a20c3c2ffc319104515ae0ff9259049909a68058f9b04ad09462b587970ad622643fa88c3040207fc0738fe110ea09a43d281fd016a49646b282511202201c64e456b8ad608040ff80e71fc241442b9c86702b61f722b5d0510fba2274444862f200a1dfa152c53725350a763d280c9066e08040fe8d651ad60a6c424426984d20a7444c87f50f4a1e5c4808fab1f36327214ec2690f4a07fc14e877f0fba227406481d90c5e3eac3588f990cd21cf406e87ff21cd0a763d281ff03d20a743bb87f7019214dc7d586b11f3219a439e80dd0ffe4a0214ec30f20a109a610081ff01ce3f843d288750efa21e411acfab0d6206b638c8ff881cf1e940d682bd01ce228c48687a10a6e18c40f2826881cf06b43fd80e703ca07843b982dd0549039e3fd8627035a0af410081ff068e039c2d985fd0b720c0c43c88070ef9039e3fd8627035a0af41a380e705ba08d414e82a58ef2158c3ce42358f4a14dc11a429d900e08d648485631089058e29b880681cf1fec31381ad057a0d1c36887a501ce058c11a8537057a09a64038346846b1f1c11a886082c71e9410081fd0f361dec29b84e3100220143c7877d24321e72073c7fb0c4e06b415e834701ce1b640b182690ee61dac36886c50db219e43fd81ad0452089c3e287791026)) (q (ReplayFast.packedGroup 6 0x3f7c964900d217e149403782338cba441a0f9c7a5066e08040ff857b0e3e48c42d9830910f5057e3d2853710c61dc4028830b048e228416f9169215e40c436a8211041e1afc0af887b03731d443d688f902ba1fe20afc09503621e9410081f304ba057c11982a31c6635a42bc84af006e3dd2086c1bb0ace1e9405980c9000e0f0c028830b066e08040fe84e3100a06e448488ef114214dc23281e50c6245a485786d90da204340de82ef0e3e15c4896840b0f9504360fe820109c62014477810d022a0acc16b87ca83730a44028830b0f4a20140dc890911421d443d687bb22d242bc47c87f9121e1b640ae90ab0b6e1b3c42741bb8ace08040fe82bd037621a47ee87cb059622820ddc1bb05820b2c42c41bb84fa0af42b380b300a20c2c3d2849b053a139c29b81bb065614e442c88a304ba188c3f685ad09b63d1c39e8f990d8a1d0c1788297036a439229cc7a50a6e0af40598051061607f40f2863120221b6436b86690e821fa436e44e7913a0afc430429d8f620afc3d541bb8ace126c100802b091a006414e81bb02123ab224dc863057e228213ec27d057e219c3dd84318ada228a1d2c5810b5509f62b381b90ea2217c15e80b300a20c2c100828b04fe09243d687bb1c861e9c3eb88650bae07940ae8b04849f465401a86890d221a2c7b986590e56453c14886d2846b0a1475e8d69035b01dc9808f6a826f08040ff8ea3050a389a059c20103fa06b409b879d01661dec2718fdd0f1e10543b940b381661e4c3cd81370f3a18a43d2853700a20c2c2ba86c70efa1eec2b187a0816704dc3ce81ad0ea21df410081fd049e1dcc11a80b30ef5093e10081fd02623f743bd82c304ba3a2471987910aca08ac6338d00826f06b40158019100a1dec09b87510efa08d432785ad04560544084815100a2127c01581eb033a3e3c3da423584ba01441008773058210c43d1819d1d7104de0d68793046a118c402877b00a20c2c3d28337040207fc32785ad0f9a13dc115877d0f06097484d81650d921b2c35f827d0ee60b04089924d1a023a8c1278137037909f60f58f8f080e1e3a11ac8050ef606b411a822b04fa10c432783a4886300ac00c81010f450e9610081fd03fe04c439183090efa09746808e891c6612bc633427d900a1dec015801905821e5c3b942358b5a06b63cd805106160af43bf91690db219e42b3879d100a0b743bd8773035a1df43a883250f261ddc0ae90a4835b1dcc0898051061609742fd815b0eee0cac2b687a08167138c20a878e80a71494801400780a20c2c24d80b304fa014c828800680a7079c31786f90e2611ca003c49b000e09f444780b303ce1e9429b90092346014c83c90010f4a08d41d2834b019207cc7fc88252112466c3898033009e129425d87090a56266c39885bb25f210c2029c27d0936001c447900901661e943178537035a1ac43a28fab21ce152c2528053077a422213ec27d0efd014e88986f51c5d001e05980510616001c828877e800f126c059862f0f4a14dc028830b0192079c71d827d000e15248328fbf0e8a1cf433486ff1f32037c01987a50a72223a003c88f0f4a032402988250a6e428c3898f9904ae013436281e70c5e1c64290846100a20c2c19b86fd06921fb439285db02b6001a029c88f0f4a032429b81e71c76139c35882571f561474290862f08c2014c380866b01be0374026876d0b71014e3d280c90a6e079c71d84e70d62095c7d5851d0a4218bc230900923460d2c029865b0b72422232dc7a50c03032441245b98d96014418587a5066e07cc01982c9220e16e432e872525f2001a273c1e70e32417a13ec4e7016702cc24d827d098215b43d280c90a6e014418588e11146234c31892c921c24afc1de880289831e9429b80510616214c413882f0a4a4b22059c0b300a2130419587ea89831e9413e80c9093602cc29b8051061613043ee86312592438495f86d90dfe40241de87e484fb02cc24d80510eee09f419587a084fb1dfc31187a50a6e1de413e86d70e824a04292878684fb0144185820103fa0d0485d82bd057e1dcc7ee877a8167126c13e80b30efa056c028830b0e1e1dfc318849594760d12059c7a50192126c29b80510616080401081fd092a18042ea865b200e18c496490e1257e136c25280b501661b6436886691f321b747d5825700d201342809331097a08bc39887370e721ccc34f8f730cb21a4c3958fb7042e3dac14886d307024aec1c3837b106a097471c46d389ca312c03c465b80a2091c124817b00560084013801911321d643dc460184fa05ec196805084fb05ec24d80510616180432d87bb04fa153c4518631257e1b6433c80e68cb7014419387a08c0315b43bc856d0baa05ec13ec27d1069176e028830b10ce1d443dd8895114605743128cd68a9f1d443dd88fc8a7341dc7da90711fce0e1488986f10dd6196c2818c77081e31aa273c05106164142260c32b00a1126e24d890100a20c2c828889c8937126c46d84c1121a1e6c3fb81d90f4a14e4233876f00a20c2c19b832d113a1d44313881711ea3f7c36c86d10da616dc05880b30cf21b3c37f8f990e961c7c2ed90390ec640647da8fe70986153c5c344c18c6e236c24d87f700a20c9c43c8845113a056c2608fcb0bca49643ac88c889831e6c3fb81d90f4a14e4028830b0f8e0b2c36190310db2) (ReplayFast.packedGroup 6 0xc123afc78115ed0946128875e8d771aec1ff4869814e08fa433ca2f160e0c74591486581ea1c3a236c46d0a8902a605483b490c7076c1a344d180b21342430c4cf1031217e0e380ad0f6d21761f58dfc90b70c1c0b787870605216619c81d490af00fc2eb42ab80c6048c1bf412f855604ba429c6bd005e000c0a7484f909e35e241dc33905f620ea427c3bd1df51fb6264858e8b9f010c96645cb87e61512275c5cf0b9613aa184c3090b961fb2426ca5d145a0b0c51f484b938e1b7a424c61703a21002423c5cb061121163ff85a69077075441ac0f30f0d20be2e891e0904f11bc1bf48258c3a3f02411cfef0b27164c31f481988de0df240bc02501a5178e2ef85e2900b183417c82b6900735fc6c2838719951ff60d5802a8b13142c2e584a088db11b42c484a08f431e845d747f9929a245c16289488fef398c1c18e6a8983130420d840b17451fd61c38f1087eb0fd40ea47f183c62462037c4a70b3601ba3f6c5cf09411f3e24787ce8fd7456c3a647e981ea3f022f1c5e30a891f962cc8d768fbb133c1bd458b8b16161c250428fa2560a3a225c813100e112a3ebc5130a891f562368fd08f9f125c2c747cd87120e0c66647cb8b6627223e3cb4b05862e421fcc06307f11f1605180d28f7716743dd47c183d606823dfcf2b23a634b22d4c7ff0b511eee2cc8eea8f7313643e147b58f6218346374447888e11623d8c6350bd109c613884a08f5f1ffc2a747ad87aa0f7a0a4c149028207523d5c5cb06091e9e37d81d48f4b03bc01747a38f86179a39ac6bd0e691e861618b4e8f3b0b1c1d1479b815a00ba3cbc48f047d1e4e58689b5058a2bb23c8c6bb07f91e3e05480a50b751e2e17b82fb04991e1e2d982768887110c0e647858ed215347d0417382e605bc01747838b5615f413b43f987f22c523bbc03f027a050c3268777018206242b9477f896244223bec33b024207523bdc0cf07c11de67188da08b9b0eb42e6931107a91dde003864d007e1f4406047738c6e113c23c477187e610dc21c854508de239a3b7c1ef0246053a030c06100ba07523b6c4a71edd1d8e01281068eb3175c3a8c18903a91d2605381d48e73076c165813a8e6f0b740a8473387261002398ccd30272367a278c4ad040911be23784f0899f11bc267472f88de4bba1b8c46f06e1142623785088e1f11bc61a46d388de3762365c46f1b9d1b262378c528d8f11bc99b469588de4a3232dc46f0f7d194623792d08c9b11bc91b461d88de4baa308c46f247d17e62378eb08bb711bc97945d788de47222ddc46f0ca116e623791c68b6711bc83945a588de42e207ac46f01e9168e23787c48af711bc5a0457388de3df2268c46f09a115c6237864c8acb11bc2d1454f88de16922a4c46f0d29000e23780028a8b11bc30e41d588de075229cc1db06324b9c07344e783d646f40a744c193ba10144ec449b8ffe16aa23dc46f09e20dea218c639260d0cd620c840916690bd64f482f1880a106c4f342ef89de128214fc40513690a760779308851f248448f840d124909f6009908c846b00ec044918683ff1a7c88141f3807604220ddc03b020106e63c2832c836f18445ce89d5059e2c220d8c405083627ca0d6c3ed026f17042f541278c2618242d5410da49236ba059c41908362692037c33521e900ae411812707f9009e29b8544800f001c3bc8007004e0144429832b104e1f5442281b1105d009e0138007108a175400384c0804f001c3bc40219aaa0a146b440078166008401387f703b20434430806f0376159c00383c300a20c2c100889d0492091c19f86d90da21b3c362802b026e06b412e90cd1c6612bc11a41ad90f21d443dd88f5121a00b480c80b50e9100ae3fb80510616080401581ff0032089c11482dd0f8e04040899161235e0994038847b0e521cbc34f8693232a36bc69f828f2205009e0108051065615b44864021821a02cc3d280510402092412381b705c200842f986310c462164451825d065615cc2fc82f51bb6350c6ce84ab035900860db8051016600ac0108027003206e43dc81f3065610c20f9c2e10f4a0324028830b0ae61f740ec80b5205506e60db80510f4a0924037810d03760c2c8b486d10dae1b143a081b903e609f443281b510b509f602881b7016606ec086806f04920c2c8b486d10d8a06e40f986d70e82097413e856d11a509f6028830b0f4a080487380771fbd07ce028830b065618d43eb909b0fe217142f3844f0ea61fd20dcc1bb00a20c2c8b486d90cf202cc0f2815b00a20c2c0c041b780a202cc0db83270f5e219c0d8886c836f1e9429b806f021a06ec05980c900a20c2c19b820103fe15b4451886510fa079431891690f5a153c36c86d10ffa118c0ae8819037a1c7c08985b30f9e0c2416e92db0e4506d6311852521cd01be08681bb0ace02cc028830b0f4a0cdc48488630a6e01bc0da887b0ea223e423188a10f7618c48b4890f0da220648ee41b580de04342b38863121206ec059825d0f4a14dc028830b114218c48b490310da217ec0db829f21ca243c19587f9119e06c6318805106161e940afc0b51fbd01be3d28567121214dc08688630ee206ec05980c9000e014418581b1036a055c0af88a10c6245a485790310daa1b4436b82110d7e1d040f988ef037221ec12e815b05461fe42b885790656415448788af1e8e))) (q (q (ReplayFast.packedGroup 6 0x1ef4649c4190745112e82483e2888706a42218b032092324a221c39d1eb606a402884430c7625246924443873a14bc1ef836d02c60dac1e4844b22cd0fd67e48f2087e70fd430983f310490fd6284929d104a110c1fa4d7787be0dac7ae4d6b8ab642da577cb1115de2a4c4dc8835167d1ee6028852f0f7134960d480f11a4a22947e24d69914a0f741e88b3c85ff075417f89109a931edc15d47b98bd6183c3dc430386060c0430281bf08f12e1630e8fc48c87190c8e043159a920c5418d830d1709339e09183ff0c0e339a6a5c9ab137e0c444d64d4992162c42692cfeb035915668b1855d06060c042ac91ea99fb14dc801436d86da0e72673c60d0c2611b265cc1a702d21f421b6c36d07bd32764e48277023a0532644cc890ab932660d48fbb22f9324e4528fc88b9b27242e6814c9913458c3b447bd91221ef2638c28319cd31b619b932681b702d406d4c67945e253c5918b2121562a2a629cc510bba314c13a921d0e5d314e183885b0392487459e4c51914a11748b1827498970fa4412844f0aa530d64528c3508b930e630686130c2e11b242cc85904ed30d68b18278986747ec3c3877896ff2e645bf8a6e93670e8c4d982d116152ba65448ab9059e266241bcae9106d30ae409844c984b49bc5da4c0b8392074c4304c0997122efc1668b18925f079c4974b638f420e8c58882c715dd282613f8dcc8af715ec5418a08875b0eb422c47c38f8617a25b0cb61057e2e9223dc46f03aa11ec067802e8f431e8415f82cd16c530162c5902497f32efc2048bb697df0b1c5754ae9817e02f435e8fc68f8f1f1c574487d973a21f4584474981461d22574c3a315d20b1c5834a098af628225e3c0ef0cb52ebe2c085ae96970bdc159417986fa206400e8178949b332c1c48d8493a7107c20e89fa92e3007c069887490ef15fc52642c1a1d221dc4e982c1169514561e681d486eb0bf428a412b82560dd243fcbaf245e21fc1d1437581a20dd249cc93912e224ba433c90710cd2ebe92a8b9090bf073c42f4a0d941a281e5d78a0713b92ebe16782cb175d2ec685b9163255d2e8e1418dca941b0e8c58882d11371281e1668a0a8fab30143ea440d940e28342068a10970f27c47da899c97034a4420d841913f52d6639d92168ff702fc05e87fa9313193406049878c3a0f9a4c2c987130a10244c44b4f84fe38da5a0c28b04fe339a38aceb5050a391a2e9c7150832174a541c23d094121e643c8d12930f10642028986866b0cd41d148ef8746106421089b88fd3034c00145d3950623ba283c59d23010b5616a85070d6d145628a85d287ef0fdc3f443779e920dda59ec87504ed2cd602185d6962b0e246924b0585560e7257fc0430d392bde1fc83d495db07140e8815294ff070c7ea4a7589962062134c53704d1297e2c582b886ef258c1bb91bf09a60ae2526c58106f9282683484a093db007400f92a708dd27a626591d893cf06748c444c58f62183426249d997f610545f949c7a54a3d724e1c4210745266e7f7839c92930dac1ef491190ea09e2487cbad17f1243693c8b9e92172bfc1888b4292130c3418d8b8091df23bc5b883171769241e4838b93063e2952483c31b063229a2476c8ed06f9240e417824126310c565b683151761240687192bd164523fe2848c7c91fb101420d8a0691f72fcc2058a0c91ef23dc73448f991f2102420589e091f32e9421089d891ef0a1476747898f122c24518831d165d23d615382f703a923ce14285fe91e30a0c6a947799ba61de23c4c789173e0c7c52b478986321e220d8c1b117be102c4fb48ef95062972476c6a3099d22660e3889891d709e490e865a90eb03cc43a48e98006041a472c2851d7520a631c882891c7352470183bd1bf523864ac8917081e255246fc4a920de081a46ec4970765236e8e584971f45110e221886490b303dc079885904e9144628883b88faf18c43e945118a221f5a46cc43507d11e36604878c91af0b4490d48d58676160c28448d3890a32e2468c8d11de916a629785a891a30e0c77648cf8bfa416a466c6390b4d232631a85ea918b212423648c3869a006a460cfc11bf909ee17d8fad04f522fe6e883d4917b22f494f8a08917b102c5f748b7806e3522458c60d0c0a169a1ddc3bb0e2122be8ad93190e210eee98c83ba915b18d442248ab8c1a183c26c48a997da2e7418e8a72914f29c45f5831d1735229624b8c24913307040d0470b83861c2a41ac1e1113117360e888348b9314ec2e641af80c606ba1f2c5c907c9228e21a84870772009424483ec810f021c04088a1800e00ba268c20d09a122760ec8b04913314dc64c489783f24be2096c12d212922560f592ce8fb308043ec4271973a15845cf416f82de09c2446d1631f4119fe33f8b9c91132224446831b063a28da448c28d050638fa178c41705e11c9e15b87270f6d1bce02887d10f810efe1df86f308e5223e9218a5c911b2c4418f8a58911329fc5d883191685220e7e2844c8ff71c9c3fd487f859627b23e3c7c7057e2d6243ec2cd05862d3243dcbe716520b345cc4879870a3bb243bd0e9057e0b2c4e1427180a209c4183487581ee0752439c87310ea2c441898b6c90eb46ac18c8afe90e729648d58a4c90e3158c5e0486f82de0c02436c1e10636189c82b486ba4a60e8a3c0c41708322e42138c23d04e2) (ReplayFast.packedGroup 6 0x4b61f1812b025a4cbc1228249096a0e2c8dd83df24e20f540e490690492092c25a8ffb136a22b41288a9095fb089c60e4a91849237d251ac16901590efe285833907820efc42d48ad936a117a1dfc33b05521422096c007025612d42968229115a04b214fc41908122f7a096c249053e089c122824b0256386409682d71f5e3ef41df4845961a2a4459b8afd209e28d21dfc1a9096a146c7c4801704e61de41a8c3a308320d42096c21f02560b7c25a852d025a3d7214fc52d0256178442285dd0bc204ac8bb82270a5a0914124824b096a146c15e838b1c3a307416b8faf204e3ef43e0829f0c26424c1df48c5907e1b621dfd1771f16005c139877906690a7e00388c50e5e2eb43bc829f073e0efc1a84e1d85be2f947ae4e19a2ee04aa422c007096a0f8c1ca88449af312d4003852d0c6a322c4224bad9af20f8a1dfc3bf0ea62eb4701c62f176524be0f78874877f0efc3a9892e9bf71664253914c9b9707bc0a64afd95fa46a45864be587164252430c007071621841ef406797ca3d3c0334d7987161eb23c8c0f10f2135de15482f90a8935a619c827291cf016c1c988e691ff23fc51c4cb98aa20a142b7c56f040923fe5098a2d131620d4514480f901e424a3f6c8a50fda23fa61cc2730ab60c1a4f6c6291945058e4f686bd02c5302e36d87c897e314dc5494be580a232e444a4b7f9c820a0c72f499f9406439c4cf4aef8d961ee21a8c3a3152628dc59f8b2906a2256240bc7650bae205c08444378c3a10da55fc639108921a60d38fbb10d1298e23a85090a611bce8ab86f308bd291e05e80bf005d28ae05e80bf13db07ac3e8884293a32be4583830f145d272e80d863f223d24be3ba892e936b07240e181a085ff0f441ce42a78ec6041c3db80ef0575073615382a905fe07340ea499b971e2f5418e8a64911f48ec44748c387ae266a3afc9cb061a0c6c4e842518ebe28ac3ef82508ebf1f7c3af8a2a90c320ac1ea47258a6e1c92310c6210c4a18bc5fe482b819e20aa3cdc509253a1512364cb0914ae0c4c5b5467f861a291a236c26d1fc10a7e33f875316fe0a7a1f9c88d0ed10f9643a86c886df2e2418c8a60853f2f94564904f14dd05e620e840717e104ae1b7829f0256089c124817904520b74922800b07c60f7431c8477119a16041f983e508850fce1e883f90aa60fcc6fe4443880e107c4da43f39b9e04120bcc3f305be04ac1b7829f044e09141248229248a0f8c1ee81ef08ea4b041f283cf001605e44528d691d5a10dc6fd417983de0144297852d0bba1154227846d10c2133c42d8faf01da05e21f2c28d23e50dbe1f2829f02560924122851b057a11d411484430f36169c2be858106de37ea3cdc2bd0a360a7c2218229043e089c12282491b960fcc16f82bd053e04ac1f2813f25da146c221847504920144297852d08aa113c3cd8615245a230c29c83191792413c55f48c394ce10245314515a34214523cdc44f1f92459c2c2829b00161b2a221ca8b1642253c2218b068eb714dc3ad461598720ffa2a9c56b1816218421c869487cb0a7c1f1436f99123f143bc436d9b9e053214fc229043e0e041f9812b044e0924028824504960e741f2829f0396071487c81a105be03fc07e879b07be114482488a51f92380a14fc3e5044e08a41ce812b043e0e041f9824904960a7c23a83d708ee114482488d3114a154c70c88cd05ba160439089870026007c6bc810718650a7e1f2822704520e7409583f3048a0924125851b06da0f7c1b783d107920dac1e7861508ae22948ab916304ea02b437982df1162454c7e28779053e2bba30ac22907e604ac1248051048a178483386cb11861cbc16f861506690f961138229073a04ac10f83810492092c1f2847507ae11dc005812b0452087c1f9822704920144122824b1aee38742d382dd13da1c8270ec553114a234c70cc2df0556053421b8e029aef14bc2968d77115a0b7a1f2c39d070201441b683df08be11641e4836b079e178400d83e51c06002c4124e039bf635e26e5c7791912372a6fdce671bb70a3477e4d778a5e14b42ee929d1aee133c23681af0ece0dfa6ecc13f03a90a7e20d829e8c2b1de409f861487e70fcc1228249043e0b6416b8dd31409373e0ca818d03a935de2ee86cb099e14fa1f9c2d907020cec0958227048a09246e788d304520e746bb821f08ea0f5c23b82d71ba60dfc00f805f00260fcc0838dca93db1174082916313da372a6e9c4e31ba3322431f4d77873a0b5c6bb4dcf8676089c12480510a5e14b42ee85e10b16151494e8dcd84520e723b1c0150ec5372e6de8e0f19ba399c6e2c4bd1b870134127c4af049d172e26486ca886f3f2421b85cb170930ae4699109185535e673391471d323c8c692c599250933f61ef879b86de0f441e4879a8887079467e412b849235e41148245057a3c8477f8559191204ac16e90cf1162232418a87bd08361d4c4d6412b8496092410f8d791e4209146448d25035208a4113805105be07ac07f81a7088605b437d91671f9204ac1f09049114934967ad84e30576181c6924d799af20b746c1c1051bfd35e66c1821f048a09247908ded1af232246e982df1b6b138c6c8c3a31b1b102421089b49b0704146bcc2450492146c7908eff0ab232245278d791f9e3f2c51587df12721e2430f8ca724d935e61248eff10e6)) (q (ReplayFast.packedGroup 6 0x92c12283a3114a146c4de925f077e166c31481ed1606223c64390e7041a1d143a386cf0db623fc7ad8c9910dd23fe1df8629031a1d8c0438a5b05a24afc4df83111355021e406826b20d2021c63e822e911f223c1d1485f8056142c452875b1e9645f40b58c95139203bc122824b22c641a463e885f03da069c3b18107010e08bc46ac2ad1b9e0f5c91a485f88ae0a241458e5c8eb700ac1258899106a142c452851b10be07b46858f1b04f221bc3ad48ad965e2c241888afa8eb70e8c21089ad132a26ec4df89ab06221d6a437c3a3137a497c1df82b30c520834643888e90bf23bc41ac83505160a246d048359bba1ee61468d9e8b370e8c506925f077e166c572450b8256142a3c2c1eb106e3f6478d8615810a162e03f802e8a1700ac824802b0a16162c0f580891f1e0cd22c5c50b11dd16260f3894c8a1700ac1229067000e142c85a83df254a3d7404492c28a1709148338f4b0ed2092c297852d035222642f0861500e63d721f7c72307dd05be1ef812d87220f52015c12d02de00ac25ac9c707bd0d460f39208825b00ac0448f4506a205bc0968f4b048a0cec2858487091213d425a852f22fa0e7431d916307be4a741b58b8508b23c82285c02b01123d141a8816f025a3d2c46a8723000e162404488d51e9614b4909863f000e301412287231f7a4bdc2854589914a18ec938857b22f9142e0448f4522ee0cec296858b180a088c5e186cb1e410e3e2c4830686a305bc28d8350871b02d4830402b8a1604140b7812d0a361e1425a8f890026005c1a88779035609dc1398f5d00563d341c6838f045d1e1608283510dbf1de42c7c1ab1bf9142e0b7812d0112054439191770a1622944e4845f048a0c041288efe8a1705bc096808902a21c8c28d8245219642d41a8446d9cd2451c10186910cb201e469a43ef800e33f41ce43c1816a2862181ca091bb905be1f783c102de0e5c6c1416f88da142c1e0812b106a05bc181824511a608bc10c87b9265e247c3c28e0c8a1705bc1e0812b106a088c28582b50566143e30392748a17258c1ca885c82df0f04095883507de11b445289bd02de0914181827704ea03dc8348531096a3bca1e0c12b106a11b4285850f078208844b1858f072e21722c7c58f024a021a1e0c46d025620d4287850b048a234c117821910be1de436f83a311061eec8dd83c104a1217e285850f025608bc10c846d048a0cec157885f096a298a42fc8d30f73247c441450f845611b463e850f0efe142c0958835000e092c11187b90566217c1ca80448f7331f428784f50f7209ac61a47b9800e229413c876901ee30ac22e450b825620d41f7846d137a142c115824518a21de42c783a3010e1eec43782508a1704ac469816f045e447c10e839d00263e2a0b7c12b114a234c27a8c7d0a16143c0b783c104a237720b7c27702de09d2181c12b1e9609141d183030f71220e1ce83d706fd20d61f781048fdb088c4b1450983de0f5c284458f9e9645142c747b984a21eea2c7c2510f760e8a284cb0502a50fbe65d808903de11b4452812b02a23d8453f8aed0e46000c13b85090c0a0c14128808914fe2bb40a88003114a09dc3918153000e3d2c1d187bb09ea31f4884850f11060fbc12587ef00863bf2284c8a51976234c0448f610b1e07bc0a98aed0a120f5c3f691bb160911b63dc846d1f9e04ac31b8f4b048a07bc1eb808919762bb462947b9848a0e8c236812b0a3602247b087231f7a1ee2236c51b0a5a14bc0958245049622b441a8f4b020a11b46ef8f890026005c01e827704e63d341ca822e88db04146ee8f4b1912001c48f88f906320c347788f89007a2354250846d14a2102452548358746146c0828d8d123e23fc6a28835016a108448b491f9ba21b7a456c1b724be22b47a589bd020a322431f88f905960b344c98fd30632351a46ac4ef043608ba456c3a3077e18a422a8ca7111f2ba4168899488ab28b4168898a877f2c4c16889ba839721d4139412b825a0efc0f6824904962c0c09584b506ae0e040e585910c7241247fd8f89072a46ec93888d3136a3c6c009803121f223544328c33043a383c6de92851b51072e09683bf03da0924125812b22ee06a44da88991a16068422a81cb114a4a8c6e582df1222087c3bc8db4877f0efc811812a906b26c45758b09151a20d45954845911e0e8a2cfc1d9016a3ca21dfc3bf05ba167a361cec1050a39622cfc6c3025a0efc0f788a5025612d429882450492146c7fd8f8915fa00f47d790d7204e41a4488891e877f1b0c452812b096a14c49388381025a0914124824b0a360af4456863911aa0efc1288275044e087c11485a70b023fec7c48f3f0ef2005c7e088451c1e102c74a89ad097a167a456c12b0d86091412482df043e12d44528ffb1f12374c00b8fc1115a30d470646c3825a0914124812b096a146c7fd8f89002e00f436181ef204e3ebc86b8d790efa3ef4139891f8ef20e8c3dcc40910891b0e09584b5025a14b400386c304522afa361c12b096a3e2401880171ff614b409682450492001c15e82df043e08a419d858b1ba60e2c31b852d0702146c57787b90a660f5c625921d0a7e12e448f90cb02ae23e48d690030b3e264418c8a3b0d8526464c8840b14f1247e13c88ad8ef236422cfce0f0b3e44bc6d4459f8842102448f81e50b3e10842049141133d) (ReplayFast.packedGroup 6 0x3fc07e81eb000e09ec41585a50d7a45140ce833904ee142c09384910912155c05582fc84f7001c0ce833904f60c1413b850b024e1244244855705fb153c17e430582d6001c1828fb309d60f7217ec1ab04ee0bf42ab90d122a92ba641583e094b703b452d4a49850a34020e6c5b30399201e40383ec939f0a14692491f806e44047b545bf806e1e32231c83507450d4e0b98fbc8553181c154878686670ccc2df846306a51b263188331058e15d486f87c8861b1b2448f8a49061a28c248fc30f06322bea477c32f1f65223e05790848f87070c0e7814e87b30f6480d47b58716412a1c3c4a9070e0c5e0278c98817702447b8865f0dde440c05d831726611a963b484e286431a9436683208f5b1444012870e8d77065c6ec812d01460cac82485ef1cf6452c6378f5d11de478c5c087ad0d7647bc77491a7061a419c3a98b830842273a35dc051017e02f40cd86bb03562e8c18147ada6363d720cbcdd901460cac0cb87b513790ca61e4839c84b3223c57482cd059626920cbc0a318f60cac8248a0d21823d7420c841b254a247c4b1909513fe2694118820d06c2096494a8fb4825b04b40b7c99f204504b6195904923d217bc096824d234e05bc7fd92b1090e0e2c3d6804320922d4c19480ef10c105be19591e9025a09344da85ef234e41243d6832b0bde0e2c7dc412d825a0cac82580bd017e452c051805120920e2c907919d1eb904b619585ef032e066c05e80bf00a242f442140a3865637642f780a3032e066c05e80bf01a2452c02890491f720e441cd8843241e3d72051c32b1bb2028c068c0510c6a13b427987c281470cac6ec85ef049a469c8f49049014626d41ef812d1f71028e19580511bb209340b780a3209217bc1ef80d1039e452c7dc8c691b0505be1958dd90bde3ee41958dd90bde09348d391e9209205ba634cc6907bd37661959049104e0f8a6e5c5e71b9637426e9d2ad05bd37467d985e69b97170c2e0832e9b6b00dc88b917a9ad314d46b44af7839e2bda6c8ce1b050a3a2a1fbc3f703a90b8e2ce82e29b1b3f04790433b867643ea2f6c177105e17b40ea41cd839a21626c1c7d11eb935fe645843086bb061c53c83851e1e0ef46bf410b82160d7444a44998b0612626bcc6230a4a4312029c53500a535a606581df05a24a246add0030db219a437f91d701b934c691086849a1f412408242398a0208e2686d28301c915be257856e9a0f0b141658aea976343bc5d84aff82a207bc57f4cfd88a24322397c54505521cba5b0c3a3080e2d82482c07d0e4505e6482841702f1326601a91908dc31b8437490c88feb34d43fa8f2682ff076405a817e957f2afc64c8cf699973ed494a907083c7078c4dc81e11621078e0f181e9135932b61c28f3299330e1473943758b660dd42a24217897a085a64ac7d1029d31c60c58dd898a741445844c5196462c842928b18989708a40a84a45895a29122e9c3070ba530e62e38c378c6e17a25b4c4cf06f927464e8867f96d20c6433f4c3580a212dc3e147ef827e1fba3cbc0511f861e5c3e147118e221d323d8c5c70f610dbe1b78b189867024c1d44b3d83fa0194017438f80a20e3a3f7c0450fdd21d643a8b3c96d32da452a4c2b851a31c25b2c2bf059a2d923cec79d15e12cf659e921d0f0d141e8f785071ba9307621e80a897e70ef478e4bdf99da0e24735484f909e3c0a5d8d01b045d2e1625384ab1d0d2c165828d0f070a2e125d7c03322512e1673982851db52c161c18389157e0a146834afd9d060a147734aef9db20a147384ae59872327255fc389070633ba548c383071234c2053c1d510ea029a3f8c4690fe1277623489dd03be25b2390c72104fa0634237490d9ab60aa498c4909921224324eec4690fe2277253ccd2d1a4e0ef466547fda12a1ff253bc40917e51fc60f387f08f0f35a43c34a5b83160402528c09b01a5292e05a898a947746b44c64a09850a3ad24e3cc3722a126ae67a82851a19267e1248826932301fc42144d189a208722c4c589162113662a284d9102523fe22a83a288af03f422b45699276255c4a5856912a5235629687ae90df206c3698f4b067216ca413c12b104d21b620c840914ed217e2548cad09c9209e01587e989ee16b2081d1890fd2040a2d4c52d0bc216a240dd0b5106909ee23e8bb0814f029c13d462188e218823d2c639175d080610087a48fb70ccc3ed480983b240aa1b3c34906cd1d6601f87588f0b014440d477f859621b23adc28b1dd11d1e2c28fc88da720d44e48f4a8ae31bec0d3450b81de27246b582728a1330747d7839d21ae209a07bc27704ea03dc7de446d8c6e20221f7c2d70295021e8be89c902421b4a015c12b0a16234c0158007010e0fbc2369177000e11b407f8245049602247f985090efe1fba236c1eb0f0a3f6405f873488af083402c857087df092c01580870a1622943a3875b22ee03f407f81eb0702001c1f781a702da1bec1f6807f008e04c423643ef8496091407e80ff03d6063422b9177114a001c0448f8f1f8230ac25883ee8eb7001c12587848e8f07ac0038f4b106a45f407789c901fe05ac3be859b90560f7a043c24b0056021c581859b0eb6142c4529177096b3f24778408791de142c452875b1e9645f4015824502d6092c64a89c901de12d40f68c990ec6041c46a80868b371d6c285802b10be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ce00585728acb002c2b2454f8016153a001c00b00051516005854483ab002c0ea42f585ea107c2038a008a5347cc4018cff0a521efa30ec00b243a1872456c00b11d600944b848a383be414a07bc0f71fc1218e00a8f8c90b700ec7bc484b83ca14d40658d5b0f911fc60058c4101a623a21bac00b01de0aa43e58bc7121a0dd23edc1d903b625aa3ebc9b1057e27123d6cd070a091e9e005874910a51c9e00581eb0f4d09ae00b826b0e4d1c9691c8a888d9b2c245958b250fae2542347cef9070a3472322cded0c8a322c6fb46459bea36843668cdb006a37b43228d4722ba1c9482546459bda36843228df91ed61a2437a87250b621a3c6f847258d161cac34886590d12192c6d086cd19b600d43228df9095a37b41c581fb1bdd1b3685e8dec8d6b4614344468f819a37ca322c99f204637b2310c043230d0c7e310831f15ce0c7457a431f863e0c645aa4621947e28a418d8a428c2f071c5a5433b864e30e20e8c3370e490716005892f2241001625e8004814301f4041817280b3212c59e400b8016016459680a1226a071402c8359001507160058043007a02840e881c5029a0cea176c34b01261912050c00b221a0166050800b072a0e5c02c820d067608ba050c61700160e2c0e88401072a0e5c1c08059038a04c4576814d05ba02841768ffb0946122434785991f8a0e8c31085bf18b91a3e02c8c192326318a0ebc1d7208228ea321c07d010600ba310cc23050a3082294c5011489149e2dc85ae897f18c443143f38ffa0fca23fc3bd0a5110d621a915a888315ac6fe43678c4211ca0b3c167088231cc7aa4323886a49ec3d6400d8d3e1ad42a8800c853b13fc1b342578a6e095a11bcfdb2339078e25d838309c9021e0438d60819b228c7c48015002e236a046c0a510560eda043c0991aa2023417982851ae61ff407780431ff6078c7bc810707d61224321863d010d02361798d89095a42f4046804f19a102361798d89053a0e7c85e8ffb256233442438381006a1adc344869f0c960d946358369078611fc23e83b71ace02340668236853b0fc46c98fc509123fea04cc7db077a02646c2885b1aa24ac485e8381071633446c4804f00863344256829d0262326214ed0eb1b25078e142828d1ae60a746bd40998132380418b819b0e7643fa04cc7b5062e1fc404c90bd19c5026642d83170fe2381c3ed804f03c6038c01a81f50696090c1238dc91bee02648918fa483c70c5c1af885b0fe2381c027838521aa01a43ed84ff115a05ec0cf8df71f4a0a342ec86890d1e1a3432586cd0dde0c8c2938e0f1f820fb41f8845106d212fc98f81e30ce922b618b8f43090a0d7c42d84ad0fe2381c1c28041115a0fc484a8035040e0304344801d0c9631ac10e8dbe915b3f0470747f180821fc218bc7db1e4e0ef46ca80411c2642f469c8317026243ac79d43178fb63c9c42d83bd1b2a12b445687b5062e3cc2456c3812095216e7418e6b0fb60ef46b080410fe236b23edc85b1b1e3cdc5f987db1c164ac40218ffb217a1d3c1c0838b091239e46998f071e5a3e9402786890c963cd49278fc91f8a11441f88c8306c91f6e42d8d8f17e642f4098885b1b1e2fcc6998e0b25623fec1c0838b09461f6c73c485b9e3a010479b8e0b0fe3066c7cb47db862e3cb23acc0a10eb11f2e17687ca86a701441a9477781421dda2a4c0a10a910f1631b83c48553184c15447a98c262bda0cbc2bd032d0ebe06783ae8ea3277423887f08e370644050875086a307a41a8406783d6019a175c2eb0fb50a9e3d482a68af701442bd43398672216a2b8c0510ae117f62578cb88b8b242445643c58b8a498a06cc0af01b105fe065815d074205fc33986f90e120f142fe871a97770b742d64809819202d40ad8808957b010c7b642ef89ea0bba0ebc1d703b2076c48c47399e9a128410d8276804f0794013444b933e1ce45c48bbd0896298428d904f15791ce65c48bbd0a360dbc8248bbb03d22af429b900086f70ffc1fe84d306f519c60f083190ce21ce25c1c089263918ae5c1862b0c5a2e325c1cbcf0c662e425a9cb530c62189c5f54b539736188c5cf4a2b97362fa41638b5e909339fc21a84970c7a0fb48e180f48ebf08ac625461b844e1dba20ac04f006a3264103932b0d12105497e450d8a1a10d48e5927b004a0fb438784890bc24422305c04f224a43d22e5c4b1247a13e42e588d2891b1d7c6a5412982520aca0e9c0f121fd02860058a2b044e2e0c1c5884916a60164106861b03a600fc7fd848d0c162eb47ae83df08a602840b1460b8c16071423c86e10336084a5c1c03f06b12d4e515860b0c2e08a42d34a2b94562bee1cb92b0945701641068ff7045d1f16607823e800b00148a745bd962e0cac51642638b7a098c7bf461587462bd41638b168b47086c602458b8ffa0faa285c007145506a60f580070f823c6c30a8fae834b07ac00381a503523ebc04e81670072162a182cc53165101860f5806105ba053c0f58007064a342c7ec80bf0d790bf698e811f03d6001c5158d0a80c30b7407f80fd02d60ce40f5806101560bf42dd809b064a3d3a17ec2fd1eae0c9411242fd83d60ce40b580fd01fe08ec055c0070b461a72030c19d00c202aa112c16b0a160c02030c0ff01fa05ac19c81eb000e19b47ab877d00c220ac3e2822504f73ecc85b40ab833a) (ReplayFast.packedGroup 6 0x4c7c02383252092017c08f83d708ea06bc92582ab0d46151202fc02f008e32ec044808d263e4c7408f850b112a07ac228847b064a409c0e580891e7e054401181310452033c02f83a2811b00bc0448cbb008e267c1c081eb026203fc0ce818b08f218141eb808d1f120e541c584850946121c24490db1f8a11241d981a9031217e41128ea11a763a1479e8e9f097a093a112c3171cfa34d48c983871d3906a60c5819901fe03f40f58a7f0156090451a4189a092011c0ce8ed5104102360178047033a07ac76a8cbb031606640449049133e001c046839d08de1f4488f822f131202941b641638f9247dc8d1408d8452011c0ce802f064a32ec84b8ed51de6167447b83a280cf0ef478c4047805e41240f58007008e02bc05f80bd0d7a058c07e819b0eee06243708759015620ac76a82250c3e181406182bd21b632ec03390b715ca139c7c48487011a407c50d818d0f7a15a44a8418d83ca4ada0b1c007008e02fc05e86bd170600ba033c243008f00bc0f580471fb206a2023c02f133e09340f580ff00ce063404482871f1244642428401008e0ebc3a44047826200bc1c09049133e07ac12680ff00ce06340448283050e3e242518485080215c488c8b0322b6001c34e87d102c60b740238475243e0dd441080990d060ef46ab8c9919911a0e36190f68ae3348c73091931d2d0a1e141802f2092267c0f5824d01fe0224581915b000e213c143869d05ba2082143c749027e1fa44104283805e41244cf81eb049a019c0c680891606456c14184e70e9208ec09f85c523de375414387e921d9139e07f802f03d6001c34e87d1045212d6237839c850707ac017899f049a019c0c680ff1f12121420080fd160612241f684a32232456c118802f2092267c1c081eb000e32ec5dd822f13920af409f87490fa2011c410813105063a041468c99074616648f642838506176425a828d11e10a0e03b8283240612d658b8b47153242bc4af4401997617e2033c0ff160600bc824899f049a456c0f58fbb0ae2019c2e2874d1f12121c4344067805e01fc0f581a70e463d6c76a8b03005e41244cf824d22b6087c17e838b00cd0bf6427882082171f040b481a8819f45848d791292361017e2cc8e0e805f017c113805f005e033c1ee402f80be00bc17e83f503d6042c228868314750bf60038013003a047c4868734805f017c03e805f03d60f7417e80cf000e0fd40a784e7023a00e405e802e87eb001c07f813d0e4d033e0f58007039e01540678c9485fb089c02f4167800e020c03e872682172cb402fc1eb00be059c17e92b1263e3ebc08584850fb90bf602f82fd07ea3c9c1c48d2887eb017c0b382251daa22540f584790c0a0f741e4901f22760fd21d7c13f045d0bf602f83dd02ce0f2476a9049044a0bf41b6c74d10410bf602f8ed502ce089482481eb07ba0f2423c8605203e225496187c7114a04ac25a422583d6001c28580bd017e11bc0c4884282cf017c0b38895263a047c285416780be436c0f583dd08f218249588f2101fe001c07e882b07aa07ac8b38167075e1af40ea405f88a20894091805f0801089622881eb08f6290c1b6816b14c608940a882fd0d8f08a41d8422583d60db400380ff033a1b1c7ab82250d390ec61d88385070634aa1d8cb151e290db60f58007147e03f407f836d147e4ac407f8a4308a241240f5800714fe054c7ab869d023e11d446d887914ea0ec41ee4a75883a2d821d8c1270b5a0ec41ea4a3f948607ac228847b1f5e28fc531c357221a12143ee8a911e5e0e1469b4a3f83d6114451f4a4394860b74521904900c207ac228847b02a2067495889011df9290e82492ec844b08ec11242fda63a047c23a845120920bf446d4a3f88f637f2363c0fd01fe001c0f5836d827e1b1c1b6474788de0de223dd167204e1a52200c4011dae1d1c98f405f8246001c0f5931d06da03f407f818d00be20ac23d837b09223f2251dc6951bf90ec61d8832f0afa16aa363c82b07b91a0e228800703d6048c7c7876f01fa03fc363868310560dec7e484910b0a46ca50dca1b08122e9c2b18b0c8e67048c3998f8e94370e8c2b68bb48a130f5c1c883930a1119ee311867a9403095c7cd84be93bb12b450d82068647089c79f400b80160c8a293c00b0a4d212600588488293002c0a4450d80161432474c00b11d102ae00580aa8b97002c2e5478f80161e3a1fbc00b07ed1d2600587488bdb002c2f6472f80161cba4e2c00b16d1073600581cc91eb002c47a4989801631c24c3c00b166921d6005887490af002c42b436d80160db20e5c00b03951c86005872092e3002c6bb40a78016029a081c00b0205136600584d891ab002c46a492f801626222a9c00b0aa524460058a62886f002c21b490d8016373a484c00b19cd205e005881687cb002c1f2479b80161e6a28ac00b0a2923b60058bc691d7002c4c3447b801611ea46dc00b11d92096005882490cb002c4884853801629d2288c00b0a21206600588649007002c42945e38016178a3eec00b10311efe00587dc8ee3002c3b847af80161eba237c00b08dd133e00584ce86e3002c1b8470f80161c3a365c00b0d951b1e00586c68d2b002c34a465b8016196a328c00b0ca11936005864c8c23002c30845f9801617e22ebc00b0bad16ee00585ba8b73002c2dc45b3801616ca07ac00b01e9)) (q (ReplayFast.packedGroup 6 0x377c85e8cd9232a0ff434486f50b62378c0668de48727322c6ef41a38726068a1fec381072a0e2c6f484151bc10d3e12482a08547001c242848f0b450a8641a8de90b5a43da12fccd305163362127c2cf1741085618890508277001c1fe4097812e04ec2048a6c8277025c09d8a610cba295c04b85f7131e04ec2148a608277025c09d8a6f0c9a109c4c7413b94ae19348d680970c5a263c16883470dae1d0436c86ff12660f5c53580cb07e21f8c3f38a71027614d4862901d22e2468c0c684ff09ba137c1b090f501264254371850314821bb424191d5094d025e04b928f042a0b745394215812e11c41f187e914e504ee4998a710c621f4c535409794e229cc5378a570c6219244c787e30fce24cc33e8a610d020af416c834f14821b5436c86d702261afc37f8741012e423c15182a1098615e41eb8a6b22e240248d190c50fa613fc10a84a5049d025e5398a6f0c92263c5388a570d020af41a786d90dfe1b5433782d91482044c51889330cfa29840f083310fc61f9c12f840b027601b41eb8a6b019645c480491a3037a025c305468194e619f43f48a608cfb192420f898e8c93295c324866585ba1fa41ee465d884629ba326ca570cba1934539465d94ae17dc20c8a6e8bef17dc1668a308bef19747b08069126617dc3328a6a8cbb1974332c3d7083a298232ec93314e20af43e486d90dfe19a40f781e5024629ac06591a30bee45c4332836100d2298486c8ed7157a0532326c93314e216043f983610cba07bc50e86490a6e032453583dd0c9a0f1a32ec12312661fcc1b08a6f0cba29ac98b841714c119760f28631019614d437e464d8e661c0415e8c0a8c934b845208a31057e0f5c5308a7112661f2436c86d70cd21d0450e86dd071203922fbc1e501961f4c40587990bee198c53986f9206e1fca14fc29f17c210145f3464187d6258c0d545f1933e093202ec05d14a1169679583891a5915c630685811389157e3e68d89070a33422aac9d32451022e00a801d0f1e022a287c54510261442286cd3f1b5e0ef46d340c1807e03045ac44e7806a33721b8c6fb06e112ae4c9898d059a262a207d2a52181074620784271749027e04f81d0894f027c364449f813e31b2175c09f05d511ee04f8f5088cf027c34041bd813e06f2232c09f0c91118604f867c886b027c3ae442b813e1c7a200cb8b17190ff631a8dca87f7015c38b43d39c9e0a1475c437b86f60de21d9c13f028a1d621d7c901101a219a1d5c2d90f0d0db60e6877886cb0b1432043638e920932141c58105050aae3b2802f18810a761fd850f07f90a1e64085ae83470f2402d82aa82db11440b681ed034508261eb84510769074e07484750a89027e1b28209183e074c1b28209013e2bec600409f86ca08240e99119185a0a1c61784ab25620e041c585991852078c04f83628413074c143846700823fdc10490bd06b23e241c0838b094631146018c470b3231246218c31187a21240fa803523e212ec0278c3f0abe0a72060c0c1027e0514326420983a642f47fb836d0c964ac41c0838b04124c2c60d420983a60db432583ab256201047c484891f8a2f941c583811fee0a1c1b18cb5041232ca1b1c46708ca4bea104c0f108ca11841b18c590b3208243488707085604c48458cb08757074c85e8ff708ca305465e90f5195e0e6e1c592b086db074c85e8ff70d120db460a8cbd232a317a1b6c7290e061a240e990bd1fee010414380f125623e241c0838b094612247e28be506da0e6c1048cc106ea32d21cdc1d300823e2425192b107163fdc6328c5906eb16640f1436d88ca118460d8599085604c48458c1684133e946268c911392082463c41d3994230ec64f81d3184e0d961b2836d188a4ac4650436d86ea0d941cd83ab256203c41d78c9b22860db446c84970aaa472c8498762875f119c62a83a70de21a4c25593028757119c61d8c8b019a30c45968c47187e300c35a91948737327c9588c4286eb0a1c6548365050e4ac46244365850e0d946548381050e0e2c1ca8cb5075633021b2c38106ea0e2c1ca839706ca32bc60a8cbd0b324cac62f436588ce0ebc1cd8365074e1bb438243af88ce304460d8c1706c60334371917918250d96255846708ca1184019839b074e3dec2f886eb0ac2140c215806b06ca30f402183ae8737119c232839b0d12192c97d8cab019a32c21d7c4ab08ce119423083bd074e3dec37a8561085604c432e924f02f644421cdc39b197e4654630439b819a32dc8ca8c5a86eb0e04233846506ea0e6c1c88c0d192e013c1b286e70dc61aa437683a719364c4c61d8c9f194215748b38fc9086a31fc24b8489093e31d488291cb101e279c6474375994a12ac1c083af181a0e4c64b837506c50ebe1d7919518a90ebe1c084670d12192c37a8363074e325c64d8c3b193e0db465043ab86c6129c1bac5990c961ca40f1436d87924c4c46e9142850f267c1259023184e0db44cf902318aa00dc1248245050e143464f436d933e408c650428798ea326c64782870e190c5e31c83a485570f6c07484750f7d0a1e34b83aa85073ec484981ef0c721dc476a424f890614dc281872b21e613947c38fb4844b267c11e824c8397169443241a984e644cc13a4189a3320f9a046c69511d6017e1e983dc808f004c00e8990805f00bc044808d263a047c285889508a2) (ReplayFast.packedGroup 6 0x86c021803f002e005400986f30c7611a485083e3133e17c41fb874d096e47d43ea883888d3010c01f83e3133e1fac2f8446385aa11a4069c0d3032e04121fbc99f0e2217c2069c0d3014600ec01f82bd045e083416a82b1020a128458183f708c6123a250d25f04b203243a88a0d06ce1c4c7cc825723bd123e15e8043007e0fdc4cf850687ef0af401d8043002621fc2c9839b97620ec2069c0a30076010c00a82bd045e0b5415881050436004c0b58b45073612dc122899f0602156443f82ad1e42243406983d107610e6e00c80170026128439c87aa85630fdc18582bd007608bc16a821b0146123c31d83050492010c25b8241057a00fc00c8015056203fc22f874d1e4e0f7c1cd82af07a6313a158c1050e9e1d341ef83cd07360ac40c5448f87ee092416a82bd007608bc0518043007e208423481050e9e0c943a6848f0792208a247ce3d073a21fa234c2bd0076110e0908ff287ef0c2c16a80a3057a00ec193832b020a04847f98119860a0fdc221811908d21b6433c848f030a3fa405a8966891f29f41668a3688d30d14808890e88872db452c8ab7101225b21fbc30507ee414420c8a5c87ef41441fb815b0832380c66b43f792ca2a8c5298b6e860b21ec182905110f50c1620c8b9c85ab0af401d822f0146010c009821d0c32123c24884d505aa27241fb83050bc63c9c32e8c4e860b092418589bd01fe010c01f80150886117c481865d060a0ee43a643f781460b545b18013057a00ec117821d09221b4c64942d5857a00ec1178013043a1354247911f0c32028c021803f002e00541fb87c508d2420416a85f10d9618dc236870f0fea1f1a234c48f0076010c01f80150492110c1ce83c50baa178c3e383b90e9a14a2221c68113790fde10e8491091e121488f82bd07ee14c416a824113920c9441789bd1f920ee422e8f61073a1d343fa8bf887ef18dc2e384d085ab12444e482bd1e960b0690186148233076c0f481e508d203fc49b40a3857a16b415e84f707c618e444f84f707c618e41ee84f301460af40218019002e004c08c81270b560e9424d88250ae217247908e6708ba0a2c07f8443160d046600b84f707c618e40218119057a049c1d288250d51046600b82bd09ee0f8c31c878309b6028c08c8505151a2cac07f8537012e1e248034119866213dc1f1863909e613b405182bd023203fc86484510eaa0b043fc8631083e0ff44df8995136e26a464390e70b6e14dc14b842b0e79046601d80430032004c08287231ec23b545d8845d1026240c0dc82510d1e319a051c591057a00ec021803f0062006431a8693091e121c24b852d0b5a136c27b80a307ba0f8c082853b1f9e07bc22792e102621c8c53f854f0b9a0fdc08c914b02aa0c2c16a86a90d6a140c34b86a28d6b076c0f2892a8d530a2c73346a39472256c05a8d808d2f404468686d90da21b147338697051624ea34bc83f0af2285c50a909b14410b56733828b05a91a4e31a85ab0ffe13cc2d645058a0a1eb43eb468393260b2c52e468181fe0cb2337c9490361187613f8d528bc3183440288ed056d143e91a881687370f2c28740098d06002401a8d5d001200d434183230bc21a04337861d006203c48fd92b110c203346af40098bc20c8c34086830b2218741cd8cc5095e33441e18ccd0f9a0022341c32307861784340861d006600dc67b868307020e2c4cf8cef19f238ac37186ed074e33c467980cd19e91a0e2f0832325621872340d1190c3919f609f814503a919be2f0861d06460f5c958461da28e33b40198d588bc3089c96d43fb827a0fea191c5e11e7e0e6419185ac8bcb079419f86d90cd2202c36e8a8e8bc322dc6d143d38cba0f4a02cc96300b2483a2eec61d07d916a68ff80f48a8f056c84c451788fa145c28a4463a2b617c222ac7bb0b5a118a01cc07d100500a60a88051005200e439a408587121db203fc07f010a05ca1dfc02b07f2179402885e10a5a14bc24d89bc805716a42f285dd00560fe40cb851b036e21fc92f866f00d244840dd883507460efc22a84e10a8e389406d466f8b520fe42f285dd005621fc92f85cb032e041412c822f106a032410683a30d560efa2eec5e10bba049c2ed45a98a5e16a409085e500a214b460282211fe60f8a2d4c5e5005613e627b8c7a87f3267c1fc844b09f2179402885a91f72408c122866f0f763bc42ac89d08cdf25dc5e98b9114ce18c405a92931de215645bc4651820a0a8227cc99f09f116161a8877514b113e62f085dd0b7212c433784f887f317842ee83810cfa0fe4258865087f319f41c083f9204623421fcc3e30bba17942f084cf0f0a11dc3408585222a0fe2340c5e10bba1e6a1fcc3f90b0a054c502467d8bca01442d485e10bba12c42dc866f8bca014409388d48cbb0af414587b28c9b181c3068613216e196a0e9c3d703a519261c090ef10f1182e5248ce883171c6c126818b032607520d0cf9d03da4ca47cf81a08bef26f416f82a08b4718b43138bfc8af328b45098a390a8b0794686450396562c246868a8c86f70f441bd40f981f24832261c2731ad609da17cc54505f2196a199c62906650db61b68834894f0af4117448381121c8a20ac2a705bd0ff64dd8525137d0e4e2568db4869f394c72583bd1aa90a861c982a1069e37aa150cd9f07260ff46a2824705410ff66f484a51bce))) (q (q (ReplayFast.packedGroup 6 0xaf4055819b0332014401f918f01fa064447480c322ea02bc26088bd0c6206343de88e0834f066c0c880ab007e433c23c8607082905a693483f481ff0f7c95283e281fb00943c84047800e011a07cd09d204902ae07c80ff01fa02ac09f802f121a001c2cd40f9815604ac17c80ab01fa03fc01781eb000e03e42cd83b281f33eec0d3824d02d208fc24384971ff603e479042f9815603f407f82f9000e20ac01783de8233046415c40ab81562eec18043f596260c4458043358bf2241410e4301a4060fd419a8301005e07ac2948f8f14ed14a620c83f5866a0c0401781eb17f63e3c2028bf687a7185461282bf059a2d9a19ac02f0112001c03e87d10ef60fd2180c0fd01fe00bc0038301011201f457483f486033d5c180802f03d63e3c0bc4301815608bc096911f073902ae29381eb011208a47c78a7f0e4603f407f80ab258600bc27b8335212e2164192823b06010cd619a8f4b033a0f4c19a4527805e0f8a216c42d1865140e79085cf1c19115e16e87e886270c4c2a342d588ae0b521c9c3bd072513e616c84f889db15fc29344d585122e8a268c2890f7112fe31885a284d7009413542a385ae0a8a180d0b702d6156c18041fd83fa1ce2250c86107c505060a087ee820709f408144938b661732247c83b07c911a61458a0888c70b2c33843f78c6a374217cc14513110abe3c382af05f109fe13f8d9c87b7092441a402180420a2c30e43b7836a1dac39e80af1f32421a1ccc525067b233c94d42fd8af601fe03f872285df12ec7d442d5817e064447440e781ce27f42b689b0858f275448d817b058e27e407389fd0c4607944ce80c913620c6c95f86d90cd21bfc16a89f1170e207c80442d5858e0f5c4f242c7858e0af44ea891b03ca27e407389fd0c46267429b82d51a1a152c971830b06220c743a2873d00d2273404b86691f3205ac83087431f562d14057820d046208bc63e824c85ab0b1c15e89f909b613844fd87a5080e27ca163c9f91236275407389fd0c461f2436c86d70cd21d044ce86dd07123d1a073c9d501ce1aec48d89f9012e26c418c90130dae1d043688f990db219a4318899d0a6e1d0c7a386dd041a1f82073c2c71362275415e89f92092025c25f86d90cf204ac07383c513e90b1e4ea82bd0ea627da160c1050c890ac60a883990b5903a61e483db183a03a423b847508de1efa149c8d714220b344df42598a4a19ea0a4d0bd18ae026c04e82590eee05246ef4259844e2d64150423d851636ba112cb910632299a0cbc31b20a1034e06481e50c624afc68686d109b63e64249822e8147479c46b89bb059a283a00cc2bd007e028c06984db0446006407f819724be26f412c8963044a08f4192816b168a31f41268231194627b4963423d91f2079468688d7091908968f388d7141e102450140f78a6e03243b580dd0cd21d14072854b0c522ed200cc01901a6088c15e810501ee409408ccfdd0b0e45f207bc0d309b6028c35682c301ee0c2c08c8185844a0bf208cc0c90a8a213443e81d9016a3f8c0c240f78146006400b80f7057a00fc00a81190f8e267c2f8908120d6125c61b883319262d8a08cc0a305861ab40648019002e09cc069822309b60af4021803f002a0e04130913b210220cc28d83a302320c3452785370c52167c51482c7109904667498ebf0b2e0a4c2bc8aeb194e2bc207bc2bd065a206c160401981a6088c05182bd0076010c01f801501ee0c2c1248241064e041408c86ad058608f43e38019092e0ac43208f2108ba117c81d83d7076d0ac624b8903108e11741dc81570e9a025c5a9889d10f9006606980a301ee00fc021803b044609241208327020a046400a830b058608f43e384f509de0af400c89c90e460c2211ec4db0702098489d89c9120611741dc874d012e1f6c1584119857a3f7413682bd0242258c00b82bd02a607bc22f8d8c81ef034c11180a3057a010c01f8119020a08f407b8245109e22bc3208efc81ef09342f8833d11a644ec15180f6847b0464069822301460af401f801905aa409415186070c1a161c3c28845067a08f4177841d10cd0cf612685f122710b5626d86ad05860b54118824d0be244e4469913b01ed0b5616a833d03b22132161c2c3153e25841d142c395362a241618ab8867b032416a884d016a411c17ecb5116260b0c5d942d5867a328c112cb650f390466069822301460af401f8019012e04141fb87db023230242f8822509ea08c4602887d14561ab43188fab1f321b441a2831917de0e8a08cc0970146034c11181050fb60fdc26d82bd00320e0413081190562301481284b122962082158c87d1a1a28aa08cc38104461e2408c86070c6e44b420b8b62823344ec3c485c70b721e12069c2bd00760b5408c844301a6028c0db411981a6028c5c080d305620b5415e803b045e028c021803f0032005c00980ff05fa118c22f802b049a128408c446385fa034c158803b0146010c01f83e30be204642a6832908f9046607f830d02310bf605180d305620f8c07f8459008600fc4cf85f122b617bc3c482fc87ef2b2c55a82cd1519034e15880d301fe118c1fb845908d10fde15e80a305aa0ac4069846307ee00ec117848f133e134401f80152102125c8be914b2069134601f85f1133e010c00c80170026128611e8903096e1ce2247c46307c50fde090803b045e) (ReplayFast.packedGroup 6 0x66c0b78d228337347404d8d1d0716347c675819b1992084c01f8203050a07fa0cdc64503363444060c0510181084e6458d1c840700dc25686b70d161cac1ba41ff8c8a11ec681419b99d60a2c68e824b0336348c345872b095a4ac41ca838b007e347c2d081e2833713c41018d23006e092c6644149834e1aea08dc11b13d6084c180819b062e102c5e2411b842600bc5328975171e046c5ea899b2042052436c411b842600bc532897503b20c0476a844f177a2f2405a815d03fe2f149708b570236127c5614213979a084c1808215171d084e20d89ea83370d7c5c782130752299418582bd03b6066c19f43a9a0922f542b68b2086032f4c2b38b208427084c5328301005e0d7e5e682bd0ea62e3a180c21314ca2c844f583010ada2f52180d0490b99084e590821306322e3a109c975042602d45de421382f619148c1810502620d7c180821286bf05ec0608644860333240958d7d094a355c8c9821f1ac9084e1148212805b076c0168301063a0ef482c419b8db225d40a4c83f177902760cd814880df01bc0b78e6080df01bc04dd2b10c8901be1ca838b1cae01bc396803f217a37ec675406f9cba42f41ca838b1cae01bc6ab803f19d61b947bb90f507e2396c0668e5903120ef4216406f872a0e2c72b8e5d0c8a0d7c01f90bd19d6066c3748b59013a026c33e8e4500de0fc47e28e5a807f00fc3224213842635ea0d0c3d70341084e1d48eeb1e021914028821326590ea601f82bd08a900fe1d4824b007e3c2a102c7bb0a5100fe1d38e5f1e1a3c04256847f1d8a0a1410286910cb2066c01f90bd1a420d6401a838116b21ed40988c771e0911fe07790ff07530e9c8bb8f00874f35ec72f8f0d074e3c0478580cd1e110e9e7b5868d0dde1a4433086890dea12b401b8f070132024c27f915922220e9c23f852b075207640ae8535030219dc35c4039810607bc01c447b8086151a10acbbd179a11ec532806105d62ddc10a8bd488f718cc4ba80b51e3e032456143f58c6e0fd221ac0b512b904460f280c902210a56064843508f61acc14a87428897146c653844a8af31d8c3f844d5816a12aa157c0ef055d12ce248821b13910c0e1248f4a8563135418141118af24afa087c2dd0b5a13dc2d684b306b60ac2008c10f0222004230ec78b03a918660098a5a8c2b48ac39245fb864e1ec22fac38101d20ec22f9c823223d17769238bb48b9b106c5e6440d881a431c4ec45cb91fa23ea006cc8b001917262c190d08b53026479540679b02019c7924531808616a2258c605037108fe11f8a8304f10c8625e83891b850b26048832105910fe634d90a687cb0b344ff4353960242c459d424f849e26ca133c26711a100366ba83811de600347a980e910f10036689803307023bcc1fc84b10b960924122853124e23ba47238eab10f213ec14684af040e0f8c1ee868908ee244423a83d10d3e00342c18fb71d6a0b841f240fd81fa1c5a159c3cb07b903f60a1803b028e001c3c783cd100503860708fcf07c503861f192b101c2091c1a98147045616b4110813d028600ec055800701fa113c7bc85d7102e459c1e682b30a0e2fe453a8ef081c30d4c115807d256212dc2f7813d028600ec0a380ab000e24bc12687490f4e080407081c9115e111c31b879686a7051c11585ad044201f409e803b0156001c124852f0a5a091452f835310360e8c3dd841d13a10ff61fe80e68ab30a3466944ab91fe12ac1678682837b06f4358825685eb0324342818d0ab21b42178c2f105e916e66c68f2101e237fa275c4eb1f65096e12d874521890c4e22e8ed484cf08ac43c40fd8246020c133837b01f9042e055810a84bb0efc2f540b782b60b2c0ed8319022609742fd83430be617d405b83128b6725c43e540fb81f6196a2d4c0ab1ef113a627480ab157902162cc80848a474124233cfcf02090bae233812b05d5119e0038fb908ce0cac46444678b86170447742eb9f7238b20ffc63505ba0e9208ac63103fe0b1429186d7257e04540f283310192119c17382ea8a4703243188f690d5e1d0445186dd04ae439c072852300090bae0ff85a90cd21d1417545a982721b72190c525064208e2175c33103ca032408a81ff05960bac23280951f32095c31890e701ca148c11c84bd0d421cac20984e485d718c433186d10e7a418495f90e7036a02d4190910283ff0324318853703ca1f2480190af031a403433a86d50da2148c03886bf1f32095c25e800509ca423c39482eb03fd168e1eb86648b3f02ac98f459b83de435a1bdc7650bae0424078837a8b2f445439187dc8b0f02ac39b4029815607ac7ec80288af706ac3b48963111910ce4cf85ca84cf02ac0f9418382ba02d40c182670ce617cc38484328af31b64069866920f915c62428ffa81ef076405a80f68ab33e644478254858f00bc163426d9ef202ac8ba423f892e09b411f41f1828a07c22a7c86d14fa101453d40f583aa03d4403454d860e22ac1c7454b899644e2264c4c92271021e0438d968a8f03bc85980ab021114a62d683a285370a6c21b441584521fb21fac5e907f217aa1d9c581234909fe3cf828b04fd0dc62d485dc84b3076405a82588603408478b901885f31d0c5a48254834f02ac41b4199800e0dc20c8c0ab0045036606180d91369014610f8191015600fc0d3805111d20f441ef4051834e)) (q (ReplayFast.packedGroup 6 0x16b408e85a3004601dc2b6821b93c6102c5d3407789ee04742d18105034a267c1c08639004603441a6844f1162091c8fd83e7064636a4142821f00ee0c9c3974077821a01dc1fd41a58b46039c08e840b172904762c0863909ee169a011c023023a2c42011c94d004628b40ec8b1301b214d4065862f08321bf420d840507460d844d687f31619047606c83c3004e047458b83c5021504764a68023023a28b2011c023135a069420d8b10834b03641e1810b08a2433c01189c31359036658580d9034a0f5c589894d1622162454485371612294c71d8b170b7a03420d2c1a5129a008c5168b07045a2c5c08ecb13023a2c220d2cb07083e26b206ccb0b074603640d289ad084e2c420d2cb0b07ae069206cc1a507ae2c440118a2d16122c4c06c894c834b06941d14023805e008a0d2c41d160d04768558a8882172c244a68b13161e2c2c16d86f90e7a042c6bc8b16821725345878b1316122c2c16d86f90e263fe458887010cd641241df8a2c81b3294c544402384362c1c01180d9048e069206cc0231622067c06c80d119250366011821b160e02ac0f580471622253458b8625033e02ac29e80bf0a160474295806901b1008e10d8b0702160cac58b80ab0046480a1fdcd431aa235044e78d3e84fb004c00e827d03de093a1d2cf2513ba399a1aec8eb1bf908b622283fb074a107c1c082eb01a204141168b2d221a0d640738247233a004c00b88770552157c9788a4a845b0e04175810502560f1406886351bfe37f42ef865b08ee023407384310b0208b42b2800b07ba0f3c1ae43fb85ba0e961fd840f0c6a16ac2be85ad004e193c2f38127074a0e041758105221a05c631a8dfd1182321447581710caa0f8a207c0690c6a16ac1d2838105d6043c0a88a7f0eca21dc13c83e303de103a1fdc0270c6a193c2f383fb021e16ac2d683a507020bac115815114fe1d9443b83e308ee09e4207c0190bad0fee2d6838105d604141c0822b221a33721fbc6350bce0c041fb40d187f604ac8a580d123390fee01384c487eb18c42e643eb8cce11ca07cc12101f10f6e0e1850e877f076421a43af85b212621c7c5b311d90d46095824c84cf181413341a58156069219cc0511e81001e19580068607267c89e4299804e141a14bc66f07c509e632483b084cf183c2f0425d9682182a125c40f1eb909162208dfe80b3163402c421b8702149a102c0ab02a107fe1c48a78837b0cdc14b82990379071e3ba81c6839727a45ef41c786a218cc2c241c5802e006446040f3a4be1942015c12b077d009e33880f309b600ac095899f049209147a580270c9e049c2e490d10c720ce42be857f0036071408d8b071516253c4808544838b03cc4cf8027025643442be816f062e0714877801f055623020e2c0f3025605bc115887901e6009c09590d10afe08ac2be801b048a18e412485c9024e193c19c831700563d2c347825100521e4c209848c804f03cc4cf8223005604ac89c854b09920ad401388d302de10cc1338fcf1379009e079899f005604ac1248f4b0746091426d851b02362c1c545894f038e009a079c99f049219c40798245005604ac10285ad074607140e3c11b1516253c1d786290896412451741c581e604ac2d692c0829f087430c85f881e704ac181802b8ce2053c01580f304ee124409581c503de0cd20a7c02b01e609dc2488489039609141398249029e267c0d58557071e071c1ff82f08397053c0e2c02b01e609dc2ad812b0aae43444de812b114a09241fa414f805603cc13b85570912125c2488273035604ac23f8671133e43440f791390b2e08bc0508489048a09242a640f3933e005c96680ef0b1e00ae4cf8671005607bc0f682450492408c6448676805704ac33880f30c6e00aa079c14f025619c407982ad041a133441488a5038a04ac124824b03fe0f6c22a867310ce1e2449c8725016a03243558a38838b072c124824b1369053e0958671029e110c07984cd1052086c12481c5114a170431b825c838b092412285cf01de006c13c916325da0ec47e489ca829f0884079c0f307d622940958671099a06fc0e081c30572183411781c504f20914124830681e704ac33884cd045e04ac1f588a512c64a840a780f307f623020a7d2a10ce204ac15c812b0c82053c33b9121048a0924326414f805e053a015c02b08f10fae095896300560fac281414f90b6053a266c12b0b9204ac89c84c904c2133415c81c118fa10cc37b4677820a37f2339c59d0fc919c64cf83e28ccb1d5c0d98f1e8cc30a2c6d1465d80de3952230c337019211820c1cb19145e2c745838183129d196e12390490e76113c31b91e90e1e412c39d8f411bf9190e43382c0896b12d4441463383ca24da2e6c53705e9139e2738da287070e241c18cde829302646568d3c800f001c0a44039800e00e211fc007047d151e003864280ff001c03f44eb800e13aa07ac00701e90166003805885fb001c17e449b800e126a29ec007148d069e00381a68a57001c39340a1800e02820b9c00702e513fe0038d4889e3001c57f44d9800e1e8a0a0c0070281127e00384d888ff001c4844309800e0c22216c00718090fc600387ae8753001c421435f800e1c2a00dc00700350cbe003832e8603001c400424f800e1a7210ac0070a79084e00387b6840726cc165824e83ff0f6c1d1419b9a3a) (ReplayFast.packedGroup 6 0x45c201804b009a430a027c01f007200bc04b83d7008e051c15e80770fb61b3418c833f0db219e43348d27012633b448f80df03660602023c21f028e007c114899f070204c47369297008e464c74d4047933e34b201cc0c1003e011c01c804f0452267c1c085a91baa017c10f8e9a80bf16642df404f803e030401c8047077a013c787899f0722017a027c01f0072051c1b08dcc807300e4023802f003e043c02783bd070204c488c8ffb0132128c0338599014213a4298808681430e2c7374087877a01ec05a8a810a4a17f476f4067813200cc0989128809f010c0238039005e007c4cf8381026244640438f391d0e0d2c049838b1e66013c0fa803300cd021e0878033133e04c42cc9129074614c41c58e75050a3b72033c40301c60422023c039008e019c88c801f133e030409880871ac600d4894838b1b15019e0608047003e267c6c34047803e0304023899f0452051c1ce805f8e9a11d42d485990e9a019c21b91fb1baa0b5c1d181ab11e5011e88c8099021e03042cc84e90a620e8c6b782851ab900e600f80c1028e267c53c803909d2333a01cc01f133e03040a38a79070200e488c91ed19f2166401b878d043e33ea01cc147133e030453c8381077a44641c591ed1a5e33c42cc84bb006e237a00fc0390006007c023805f01824ac409582290141017e001813f008e00e495880fd03de03d402f83dd1a520f241c28f1281eb3b542fa82b30ac9017e2fa82610115011e001812b03de00bc023805f01ea3f3c3b9863d0cfa175c19d818e81fb07bc302851301163f2a02fc0f5000607bc3b985d52562007c060812b0e9a11d4023802f01fa017c33e85d7064e063a07ec12b1baa08a41c785a90b3217f42ff40f58006038616e92ec818714ec28c4047a562000c00f80c1027e04ac0f7802f008e04ac4278eff0a2e0932045d1a10a2a4c840ea404793a230e4433401f803e011c0178097000600e41ee92b10d8e0f4433e815725820af403b87db06324ba200fc047005e07bc00f809716322efc0ae8bb90ee621c2023c2dd0005007e03b8097023625cc1b786311139003676a863925aa0a6c2a04003801a00bc001803907ba3d8495888211daa007c189400d800607bc01c8153023e29fc7b0802f0ee64ac42eb9167001a16b41cd8bf8801b18dc2ea8031002a009c1ee8ef1074a13ec1dc87a90b5644ec0e2400383de00e453f8003004e3d840178131008e18e4087815b1e82175c2d68155003200340454047a56207bc01c8a7f0006110c7b0802f008e18dc3b98f410bae005414c809b8a221f3c1dc404783de00e40a9811f08863d8402380c301361f1c77940c383de00e453f802702a63d840178dd710ae1d32023c1ef0072054c08f84431ec2011c5d8809a814307fc2d4409b804e09e40c381850a4a0f4a023c47503de00e453f8003004e110c1ee802f008d022e6898e4723263a441118ef5070e3bb2023c7c710ce011c8f78ee9073e0f2c120832d0f0e20bc38a8182808f091c7744039807216ec0a3804707ba0d7c9588f20808f00e42dd814704561ddc95883dd008e16b41e68298808f00e42dd802f028e08ac1ee83d103e603c4958802701861ddc0348097008e11742ea85ad1e4a36047788e67051629144a88b2b16320e8c27e81d9103900e60a381c9007205d40458fcb005e038422e408b81da072430483dd01360f540458546813700ec02d81ef027a051c1ee80a1079211d431b86070c3e07240ab8777005e4ac404d874d012e01dc18687db0929026e46988a50b2e03d41ff40478b76011c1ee860506be11d422440478b76017c0f7857304560f7407e835f089a183401384b70442127a00fc01f008e11d40f78a7f02a61c8c1ea87a90c1e11347e284890b56131c1d88bf8808f07bc3b98b5308ea00bc04b87db00ee10f421d83cb079a1df42dd84930f120d1436c86791fd2011c0dc868e808f240c5ba401f803e0f5c04d804706fa0694242835708ea37fa0d2c04706fa1244242809b06b611d42dc404783de004c00e805b05560ea200fc1ef005e007c1bc91bf22ca1d9a00fc1a5002607bc023801f005e04220d2c1a507160dfc10dc4910b71069623a809b805e07bc3b98fcb013606941c5821b099e17442b5830d065a3bf210dc1ef1f96026c0d2838b0a120aac1bf41a58c2210fc3a3409b805e07bc3b98fcb07ae0f242a9903b061a0cb404d8efc82b7165c26584d30b5d01de0ad8b9d00ee10245ca415b84362e240d2815a843725ac1168b9f0ada008a03bc15b00ee0b1c10d84211739086e0ad821b023a2e2210dc15b00ee107c163407784c6056c03b8b9d04e2086c1eb823284e31084073407782b625ac116807684c7056c13886390506098c03bc0771711098e22e8fcb04c50a0e0ad807717120a0c131c41f01cd08ce20e8b888437056c10d83dc82b72ad45cc815b0836039a0f3c897046602ee06480ba82b704c45cd853712d603245cc862f03ce221c445815b07c60e042398f1f22da224c38984a51f321b147d58743097a013403c415b973625ac3008b988177056c0ac82f880f31404048803300f2100c32986570d3e1a1c05d82630471086e0f7877307ae042c017809703de1dcc5cb899f0fb632ec5a6907506762daa03bc99f00ee086c96b83011161086e03b85a3020a008c6ff83950ada10c410d407789ee)))) (q (q (q (ReplayFast.packedGroup 6 0x113c01280b90bc611dc0a680cf07ba1ea486b863702a20484813869505ba026c00a83591bf9033e012801b02a2091c79f8477029a435c22790270d2a18dc05c81cd0bc60c2c824838107ae06bc067810f191636a42578e0502a20af4098810b01f64582085c3a300461adc35a862d06861a4436c86590d9e31dc366810b12ae254c49583a1085d042e35a83430db220fc3e98a32819f006c23b814d004a02e42f183d7035e37340a840b9803602c401284770172033c0a8814d048e09040a040cf8172184c47390930036113c23b86371bfa023434a83e907ae47fa05cc01b08ee42f486b814d023e02e41e7924a8173006c85e810f02a2009423b814d02420c9c0d482471e7e435c22790270d2a0af464580b10a660c2c0989049019e008c6d48e05095e081c348865901720e041eb8c770d9a17942b440b9804e02e40918383029103ee89491ae81b30dc46fe40b982360e8c58d8b1d06662be2012c01b08ee009485e90d7089e409c34a8faf004e18dc82485e923d230e41b680d907020f5c1c58e051b5212bc32290bd02a20af409880fb015e042c1868a4f0c6215a40c680c9017103ee6d48f3f0d6e1a4432c8c7719c1036600d847707ba0d5c1ac8485002a1f7445f40258ebe009c31b8c35004e452c0128fd721260dcc1ee4025804e18dc12285e8803703642f780d901a218dc413852d01f6006c18183b9004a06b47e5829d1409006e29780d9104e0f7409b82150c6e006c1ea81c308f1006e06c882707ba04dc00d837301f618dc29780d9104e0f7409b821511d6140a09bc0d90c6e04da07dc46d01b3092406c821f01f64b5c2e185c1065e08da07dc0d90c6e3f2c29182df08f207047ed85e7233e0aec2e380fb1c1904d60438a048247025c5fc8077026a048a06ccfcf01b2057485e815282bb343c6ff4153991608ba06cc15301b20fdc31b8fcb209204142fb40d98276088c06c413ba092007c08240d982a618dc2f385c70b8205840ae84d704ea04ec13f83a307ba0f0c18580d90c5a058c11083b082c7046c5458111129d0586603835682a718dc93a815282bb18dc25b84d882a718dc7ed82b70bce0f14133855d1c1904d629c83a308222c9a097d13f25162fa2091cbdd08122f8a08bd049036e194207ec0fd16e22ecc4b78b9d022e297412c8bb5089e02d443584671a9e091c322411792de00bc4f081df176641245da8b9d01fa2dc455c81b50ed61cfc057874b16060c2c5ff40fd976603f45da8b9d02ee17444b78ab90a6e032485581b514ba1cf47cc825504620c9418340fd8ba218dc22783270bd5036e29b80c9066e06f414a40c7818e0e5c6d140c781ea031c1cb85a11c01031e07a828b0a5103162ce82a081770a1475b409585ba0252006c123001a166a04ad2db000501b606f8bd100da27bc5c98095240e4b845ad82bf164502565c9897902361f2436c8669012a037c5e8806d13de00bc534801f1782036c0348150800302d406d818d018a031c0008402812b2b145c9897902360af43e486d90cd2037c5e8806d13de00bc534838d178101b60368b9305962c8a036c09500da2dea04ac0bb022e0b645ad811312f2046c5c987c90da2077c1988ac50192119459180df17a218e405b816514d233f45e5406d82362b1429b8b930c6202ec095897905c201b4534832505e901b608d897917262b1485780bb022e0b645ad81130f921b440ef83310192119404a853716463e6431888b51166118c0ac806d05f214046538bc0817725e408d8b930f921b5c3a086d11f3218c419881df116a22cc07a804900da04d407e8a69158a14dc06490af08ca025405d850121cd03f607e82a101be2f440ce90cf022f10845eb40fd92f2077c07a8049026a03f4170806d02362e4c3e486d70e821b447cc8631066222d44598ac5178214dc06490af21ce147c2328231012a0be48b18161179503f6480811b172618c44bc8111158903d6034804a81bf11c41f140d7805e2fb403b80e713022fac0f082d107ae2f6c0b1879506c2136c1ce40d5875a0f7a05cca1325262a1a058c3cb24f6113c1ef40a59686149459f40a1879a47fa04ec2411b35024e19580d08007000c0a8408f9856066a00ec01d004a029409781d4810f1a9431f4075840626cc1f289d680cf135492f402d930616dc1ef802d123a1dfc4a9402d805e00b449a404f838e08143a8404b806e08ac02440378542012c024803702f607cc0788ef0806f012c02480371aea3bcc04e82a0806f012c0248ef31c8e00dc0138ef5009e068c4688eed0976166446f404f9dee0e4c777404ba17a0126689804902de346a024cce91a260124663804b1a321664123819b051a17642b7848120960e0442f4049809634642568d131ed61a2434586f50e56012468b85990b62078c1c58d148097322c68940499a260bcc68a8f6b0d161cac2568374808f00e40a382bd003e0e741eb8361009e011c4bd896b003e25f429a8033005e025c1c0813103b64a2c36c86ff078e023c02480750cae197c05c4047809e00cc0a3801f073a0d840178039012e0af41c080d70162011c03b8163057a04c416e82d70095011e01c80770072007c1eb8bd9005e025c0278047133e0e0415e87c90da21b1445d88b901aa04c416b8b5d16e62b1c50090af0422083c03c404b918e232c5958be916be44fc2ba86d50d7e) (ReplayFast.packedGroup 6 0x834253809f0746235c2118c8d129d027e1858011004607a4015853701a2257c71d895080673e9c3898f990e321c7429b900122d618bc84486011f561d0c01982c905ce0ba4230809f01b604cc2ca82d30d82453a04dc09b0746029400881dd00563e9c0bd802320a240f418580d11272215442886670fbd029604d83a3002207740158fa70e3a1b6c05280d1093a008a052c011153240f4011409b88320042015c0230056324c008402b805626ec008905100f30c2c0688b47063a05a40308a388057106c008cb2900220af459f8959004607940158b1f018a26e404d830b00f20e8c2708029152628dc06480e5016a40fa04dc02b163e256401181e5167e18c41a286d70e82026c11680d90745026e011895903ca2cfc5948399168500ae4ac802303ca2cfc3188b2900560d1436b874101362d0c0da8a928137008c4ac81e5167e18c401583450db22ca404d832b107e28da04dcb3f004618c45948011057a25640688a0d00522a4c0af8a368057256401181e500220af459f830b014a03445b18a0d090600a40398a9310e6006404d802b1f7a08643ec40a58616222400882bd005226e409c80b8813701cc04481210546046489686070c2608bc26d84f51a1a0c2c17e40798616034444480610629004654980e912b22cfc01187c90dae1d0436886c51f321b6433481e50662026c1c080cf107a210429b80c90dba42bc072874320c200cc11880910a02129425e804d015e0d44052807901e61194089801107f103ce3a1804d012200cc0f340a592b2029405a832b146d03a64ac8b3f00461f2436b87410c62439c549409b81d22cfc4ac80230c62026c80640e9963e033c59f895900e226e416e80e90745033e15080cf137203cc3f489c2819f03cc1c080f500922cfc41e884112b204c405580cf146e0e8c31480230f921b6436886d70cd23e643628741152614dc07290af0e86418487384df09ba013405a807881e7256407a8049163e01c44dc80cf0746256459f80e980461f2436b874101b34b1454940cf804616b44ac8b3f09b602ac51b81d917e219d2062ca9312b22c7c59f802308520e8c116807103be1b743318f691f321b5c7d5901104620c2c444890b0c9e42da05cc023167e25640ef81310096283427b80b90cc63da47cc86d720220c2c068888912162a4c7d5823104f502e601189590dba2a4a04dc0c91525026618580d080bf002c65d83d2805b008c31c800b00be026449c895f19fa14941eb89570a8600b204cc0230a6e079404c852520060af43f440998046002c4df83af15ea0b14425808c80bf008c318800b0a6e017c06492bf2592438436c8525077a1bfc804808d87ae2cca02fc91712be078429282a4807300e404a83e28073032429b8039004a017c6288425014a2ca202fc02303be02349648b1f16320c2c71d80d100d9009601c81df019214dc00580270046017c0468b23004a2c62046c8a31c4a4a0202fc0230c62002c01c85910192314403888a306ca403433182bd1f320c5c7d5805f0b922baa02fc525022a2ce201cc9af01ce14dc011822d03ca009c4df83fd004b4b2418583b680371ad40f2802f122d002e0058d0f00be0af4012800b0036113c824801f07ae01fc01c809705ba01dc3ed812f06761b64186867911363fa45be407f8c7a307433e405f8016006c23b904900be4ac402183d70206006c005805f1ff6121485e8c8b045e4ac423b8cbb0669017e005801b089e11dc824813b10c60414044824f1f1e29fc34a80191de100ae03f8fc2804b002c00d899f003e00aa00ec0991d0d002e046805f0542006c00e8c8b004a009c31b8dfd0b56002c04d80b191c606da04dc01b004e113c824873b06760fa42c989bc811b017c00d801d19160094013844f08ee18dc82486131bfa23ac40c870f062e18f439d88e3022d017e114801d804a006c013801d00be196c04d808d140a02c447180e9212a0b7a058c01b089e0d5c1ac84870912005400b83b907da38246a683bd1c21023600d801d089e11dc31b8431011a383c00d8477003a18dc2278431011a0d348fd80b1071205c485e8ce08163006c1a68431003a47ec04d802700be196c00d84770c6e113c046859102e20d5c1ac8d4d1c2236a42438015077a16fc10f83b91b75026e00d801d004a113c23b863701ce026c8fd8431069a02340b890bd19c2383c2058389176d026e012801d0aa9017e01285ad054206dc012801d054216b482480c5074603cc25580a300be18c418c88c5257d017e012887f083e278200ec025209200742d6805f0582009482480f307ae006c227809b07460a840db84ab00ea0c640bf8ba88137009482480f307ae006c22782a1036e12ac03a817f0136008c16789da81370b3416889b680bf006c00e85ad07ae11dc31b832700be03141d1405f915a09fa00ec3d70036113c23b863701b2006c067824701720e2c04d83d707020094227847705be42540c4805f0162074c60e801d0769017e013821f00be1432067c0b90716006c04d82bd07ae0094013844f20920b7c84a864511f203ec52780cf125a15a207dc0270675033e42583f515a2102456740b98136009405c8be505bd02e601282808137006c0688247089e18dc8fd843111d60e046d4821f00bf36f4707805f1a990096012861b0036009485e80b9089e18dc1ae40258036)) (q (ReplayFast.packedGroup 6 0x2de0998093003204ba049c99f001613e422b80930bf62a744d08a23001a02dc06d412f823218c418592bf0da21b140998add0c720ebc5508137025e2b3209bc30b064a33f406d800d21362b5a099c30b1c46115c20d8010825f046431892bf0dae1d040978a271af20f5c50f412f823218c495f86d90cd22bcc1df80f2824704640f28399144d047e20c810a82330064570800b15b2250c08c89a308322b7c11682dd0fd2046a08cc01915c2002c20d8ad8822f006406d8abb022e289c089841700da064420d89a6822f251c187905c822b106c4cc41138832044a06dc0db155e10645558115142e00bc4cb8aad127a2a8c2148aa5154e35a41eb8aa8822b24f4556811515620464551411581b62abc00584191555036e08b80db1562045400640db81b6024c50b411780162ac408f8a17022e003208fcaa3155a24f408ccaf3154d036e551893d0016036c5554117822e04540498ab0822f002c2b68ab0822b2aac0cb8aa28227040c571410b81a203ee0858adf01f62894565862f016a199207dcab9016602ac3a982bd05861f0c07d410b88322512081c4191572065c00640fb815607ac0908167029503de20c8ab881e70f5c56940e98c8a0a346d440e58dbe003206dc0d10616417206ccc8b0cc20a8206bc52500d9035627b82230456105424580631761033e144828b0cb9032e18d80d6818b12bc10340b9849a130c32687fa814b004c00a823f0439027e006865d0ace237a04dc947063624fa04cc0d50115009600f83e2802f02641c0835706b2008c244801705ae09dc012409987024ac2046c28d1b5901e614582a080d70f0449f4061976a17745d48ba10c46096a02fc46f06fd014e1458dac808b1c542348b4e807345841c491ae80673d2c006402d847a0a82015c27f001900963bc800c804720d4006401b9422002c50540119246008c49389150036244c48c831d0022413a011c00b12422464012809920a1006e01180930035008e0118921004b106449240238016006e49380198ada0032008c52501cd00360118025008a18c400c803900360034008800b0f924afc46b82c5075e0c7a012c0450072006c00c8025074600ac04b8d69005900ae36c86690066009400c80450022002c01540338022002c00d8019147a2cbc05a9061153100b600d800d00660042012c0110016006c0228039026200340128789005a1852012c6d90cd2006400d800d0022002c0128a3d165e0efc0464025801a004436b8741008a006c01280971af200ca012c04500322bcc0068011007204c401283d71649011600d80190022002c5a38a39063a0114008800b168e006c51c831d0c4e4afc00c4039801a004400580390746014c2d189be80a7014c01c83a30036006402f898b15e6039a02fc00d0b460042029c01100720e8c00d801900162d1c4dd8a3900f24084022c8c5165500e600d800d003200440058039168e28e41eb902116621b6433483bf165500e62c8800d003200440058561137e017c1eb8b3310962cba019c3d7146500ae57988208037003400883d7002200bc005801b137e00e4599401b8036189c0198011005e003400c81e50c7233f4022802516562cec1d083af0eaa0d0c36c86cf06a60c9401540258b22003400c81e500220cf40128525057a12642824045803207945988399164900ce008802f001a002c0198b3116662c942928045005a2a3a022c0191662079403a90030a6e2a3a019c011005e002c01989bf00732cbc008800b168e00646b4884b07460af416285c915e900ce188801906160044017800d001600ac2468b010b8a35a442583a3058a00b41d78a848057189c00c801103da00bc006801b0b2218e467e802b057a00945958b3b1a622a52015c16b168a13ac93590b709da14fc2ed878723fe123a012c019001a0e043e4884b22e220b4418802b01cd006e2b083a2801b004400d83a3001a002c0198095004a2a62019c01b07460034008800b003200cc01c8019151a2bcc5094033801a006c1d18011005e00cc012c019004a0042019c011005e00cc20f89948067006c1d18019001a00440058039151500ae06585350c62079419886d90da21b5c33486ff0e82202c1e390c500d612ec290851d1f5213942da87290856192c2bb83688037164400c800d0022002c00d806d085213844df802f147a00ac30a80f7165d00ae008800b0036003400c806d09c207946868a988037107400680190022006c0178a2f15e62c6200dc421135d003600692c102350036008800b168e046c00c801b005e28e48108a950db219a436e8069001a101c59b401b8236107c4dd4019802200ac00c801b062e102c4aa402b80560af4008802300360784005895f12b625441eb805312a500ae4a7841f003700440058917005e24e4011801b12b6257c1cc895080330044005920312bd00460088c93003200cc49d40198136024c008802b004607a47d3871d0db600cc3388e230f920c2c15e8a9906222a1c0308995058a2a142c1826b236a14f4126830b0b060af413591b50a7a05ac5a2823b1142006444c82b9041608840fe804506aa0f8a04dc09b142600ce01585370136004401181e90ea641448b58fa7057a0c2c26d87131f3200cc495809f04a608c405280d112be0c4413d894a814b0af400883a324be108c0d38089129d027e26d80110046) (ReplayFast.packedGroup 6 0x2cc6ce8da503f214042a8834905dd02d600785991b5902ce0078d9a814b003c6d74093801e36aa047c0930361021622e800b08b100d604f80d70235004e19a814e801f00340098035001e011201ac00d1916004c01a800f0516239201ac013001a003c059825d002602cc645822f001a4654345872b0d221964344864b006a12a4007828b03f602ec1c583d880f7002c2588fca80270034146821f0452003c059801300f6091c047803f1b2249146e2407b801a04ac11480130166451c10f80c50d121bd4042800d001e01ea042c0b3001e0e0458285a5149a0f742d8828507923b841c48d0880f70a1406d80b680270034146821f0452003c0598013048e023c03d803e80270034146812b0452087c00780b300260e9c047807b86423642009c30b0452087c00984e90086003c03d874f010a02940c980b5219e1d441ef83e3076606c426085cb073222f205ac229043e004c021800f05be138c7ae84790c0e0a9a052ca5b045204040dc80eb0c1a22c46e9408582560cac11b8fdb231213fc16f407b8452087c009800f015601ec481832708ba08a410f801301560514021800d004a0e2c042809b87ae205a042c00f01660f7c4d58afd1ffe2bba03dc013015604fc0a282dd09d202cc196800b00f600647fd8447090e022a03dc01301560cb4005813109d204ac257800d001e02cc7ed8fb125620e044d58d7100f601e62a780b5053d004e006800f016645848d782851b6600e46e2400f8026091c0078013802611ec006828d0c89003e009847b048201e410f80850522026c0098c8b01663cfc06286891ee6003c6df846b0716381a007c12b002602cc79f80c50d161cac3448f730206037c052876905c2003a052c5990149026e03c808505b20a440958013191602cc79f80c50d161cac3448f730136090410f80e50ed20b84079810301be003e0078db106423352072c63f1409021603c80130136087c0d582df0b220214052c381191602cc79f838b01ca383a042c0790026322c0598f3f018a090410f80f705c21a2c395812b016603cc0528103001e330c0428d40820702cc67280851b8102966d883210149026e009809b08f602cc03c82d703de327424481ab204e040c1eb887508ea3832081c357002503ee1eb847510e9026e009847b00f20b5c120812b01f60b84193832508be026a07dc1a9002503de139919704e903ce6a88dc9001e385a06fc0b301be330a072c78d11be12ec6dc40dfa29e350203cc00d002611ec03c403180623d62052c0b319a9027e00583e2809b12fc1a34031881a0a3c1db8bf4802b322c2d64013801a004c00a81ab1bb50056026826d0062005405280ef0672037c114800d0256004c1a884b7047e12e4146809f007d037e0528229001a004c059828d24890296009800d051a1d6a009c04d014a272424892330356425c009822901de0aa40598325064e04143b2867d17763ec41ed82ff06fa0ec497640a580260b5c02681050e9e0c943b48f208027004c1118641001a0a2c7784013809a02cc11780131fe212cc10e804d04da091c0068027096e02cc11780131fe20e7425980df01de0ab40528d05031604147f980f305c20392079c0b30b261d8414c829e81cb0a2c0724013809a09b400980b3045e12cc10e80f301be03dc19392ec81ef01343b480f7033a3c8207bc59301660414221817881e70034059828b00920e2477a40df801a16b406f81ab0d523bc2072ceab1dee003c6ba40df89ee088c4b185c90cda0bc2026c0df0452037c10f8e010166139c0958155040e1a240728db71ee6013410b82910b1d03960598cdc81bf01e400640db8b323b4205bced11ada16fc746409b9a9e38540078dc68077026c0a3803b001a01f41008f4a8167089c006828b01e9026e2a48362812b01dc04a8b5312fe2fa44548110812b180c03b40938b96149445e402b8ede2174015406b975a0e7200cc1bf0392261c7d74001801a000400c800b0ada2aea00cc001012603dc000893f012a0b7400c8abb0fd208b455940198126000400c85d5022e0c9450c800d1f2601ac03b40958002045404940198032024c000811f1575024e55b8001813602cc00580930002078408c809515c60e64565409b8166002c049800111ae003408c831b01362b8c2148ac5159a212c07940b38126000421080b2812b1084000c095000202dc00586151252048c04b40b7812a00040058615001a02dc06d8acd0016251c08c8631059a23141a040db812a00040068563016f002c0498119128a28945718af3159500060498001016703ec56d40018832003404a841d059a071c08c8941102a20445118ac90f921b643348631000205643e486d90cf20c6405a817c812b024c04a802f016602dc19580df088a036a06fc10b15b5036e017800d059a036c3a98ac081b7024c01780b3016e0cac0f580ab025a02241f780e4816f044c56e40b3805e003404981030ac62b6a04ac00d0126269405989a10016158c4d34093812a024c06f4095801a15b40498095001625041168ac0812b024c56e806d012a107c4d3409389ee024c3a982bd0b59024e08c80b70126034406d81910b462b745118af31591036e04980d101b600644d340db8126034400680db0ada2b7206dc00d0816024c068811d0ada2b5205bc09301a2036a049c0b70266024c06dc019128d))) (q (q (ReplayFast.packedGroup 6 0x3c72384e91c9900260048011800a16b2004c013001a0c2c0028009000200b4007822f041a0b8c00880250596478a016c005001208bc1ce911f00ca004c31d8151040a1c8c1968121100a06e415780ff178500261c5800f0026091c006830b000a0024117820d000200b427482e3002200d44e08a0d059642540e8402d801e0c2c39882e3002300440648a0b141e09a44f04009801e04c41028b8505c6002200dc00f009239446aa8baf1c91004e002800d045e11c4009839d1186447c2c98f61064a0414007801a8027003c002830b048e0904117800107ae004c01684e905c600d40db80a324be034c07e8060806b003c726402d801e00140068247048208bc009847100371cc4073800f05c600b450785250035004e1eb8073090629fc10281ef09e232ec00980ad065a17b41724025801e391a00bc22f223e08742b8839c8013117c0078cf51abe3a0c8c58e70800b089c0048025000a00340078bdf256200d2004c017000a00241758039801a15b40364017800a005c860800b25d900960218009004a005c867874f033e02946bf8046804b005c10f82df001200141928134802f00142938009802e00240068039002e00940688009000a190a012c017001200140068025007300d4007865d17be18845bf8389185500d6007865d0ab20e240464025857a0b04483800b000202dc18c9286802f00240828017001e36b4007838919a5005e0078005002e16446d78dad013e003c08d84a5048e0cb40368d3f05c2027428e8fb70d421cac10f84e5097a366200bc00f000a002416f821f0522334c6d78dad1b32453c25286990dde00d497685d526620272004c00f0012009400b8bde804b0b7415e8005023600340048025038e18ac00080b7017619fc18c8969110222141f58b8c804b002c07040198f022e32004c005004a003c00c8bdf00320b5c002800d00a2002401c832701ed002622f800880a3006416b8005001a166c0f7800f1f5e2afc01c87dd0922327200cc0a50032010e00283e280330014005810f25d900260078cf507123a0a002c227000a00240288247001a090c3bc8c8901d100260078009073a006402183df0652375414b404380860064004839d000a07b41eb90cf014a1c844664043801e087c00c8009000a003416f8043001602943b1805f0e9e082405d8dd5019601da02fc2df014a31040f6805f213e021a02fc21b1105010e12583de8033003c0048005005e167c1ef83290b0e01ba004c38b0032087c002807f00be0f7c1e1800900d6010c27487631ff6041c458848701c603ac04281950e9e022c0689154810b003c8e083b919ea38847428d5f1cee387c0fb82ec80d7017c002801900fe021499292d5039e46f48fd80cd00d50216006808f01a20212047c32b010b003c6d4858b011e043202fc005003201fc0f683d70862017a03fc2df17ca3d7416f8be503da0f5c02fc047008615e2023c00f02da06246d44019800a00340558f3f0716003c055802f026236a42c580d6800b00140608005020a017c00280ef0552011c00c813f028a0b5c64e81ab212e12441a88fb105f612d404880a680bf0014082800f05ba011c1ce836100320af41a880010462332c02f832906d60f5c037cdd5053d017e00780010776375403b897b07ea2f62023c00f0032001402184e900de011c0828109027e0514076805f001601fa02fc04304da094498c845c808f0014021826d00320034007889100dd006600280470032041416b8327212d006600281050032001402f8097010a003c21c8e66812f19f417f83da80bf003c7348019800a041400284e9008e002c0f8813f00be006403fc099088d017e02380050086002c0f881090bae003c0028b85008e175400683db01420f0c6b88e851ef639da023c005020a0cb4002814505ae011c07789c903560bdc15484910cfa3ec423d839d05fe017a023c32d048220bc04d804708b601ee0078e68808f003c00283d700f601fc0238d5880f7003c00682bd00f63f2c0ab80a90c3e37540238077152e025a04dc00f001a00141968241105e0514098838b0136116c7418d7119ea2ebc738409b8086026a059c61d10c902960078da2800b003c0028da281230bfc1ef4005801a00143bc80910486003c1c583f31b5102460028001001a1de404882bd07161ff405980c51eb90016048821f0482024c052838b016a0014062c2d901b500161c580b507020b7c148845f064e1da400280c4816b0e0405a40a5871611d41eb847701be164416c91fb014a0eac8ff8874814b0e0405240df88ee0f5c23a838b00160cb41c082df016a23d44b89235243e3e22002c00f170a001467940b5816a0292002c00f016a00146cc40c5801e36b2048cf45001a024c06f8131048e090404880c50c8e06a2062d02703de03ea048c00f1e7e2e148d7810d22c234fc132809105c20cb400580c4812302448b091af04721a9c350838b0dca196439581fb2361037e3bc81ab01d1036e0d5800f1b51035e8d79161018b0e041c583df23620f0c4e3404d80ee25fc8578be8803b003c07380110342013400e81e50b32278205dc00f0cb902de08d893107ea2952020c73b0082114c250404d8022039c06480dd1ed21b5c02689e3076e277a059c5f100160f5c23e800f0c8a143403b88a7012e0fd418e8980814b003c5c28dad014a) (ReplayFast.packedGroup 5 0xd4221801c806b001c0008005001a0124055804b007e00d4112404b800e0014000862b00670c2c01a8032809300140a84045823614dc686916b171900fe315803f002e1684019404183de3d84429401da5620072019c11b172204444bb401d845e447c1d8801c80630014150401d8f8e0092008c00707c500263e3804a800b04ac1148004800f00241158006801300740088009000e267c0188033044603bc02082430172485a020c00d003a001c00484f7133e322c0088031004a270401980ef09ea13bc1268763047d00c60088009004500760048011000e1c8c011803301de13d4111801d01f22d14216401d801200cc0038c8b002706ac0244011803a001c0088c8b0026041200ec00d000e088c0088c8b00120074193803101e20122018cc8b01f209cc022401d800e322c00482230e46081427a84ef04820cb41848641009100460038c8b014900261148007800e267c008400780c20074000899f000a002435d8007008202fc05e800d13820164109804d00a21d44018405183da0f5c0cc404d84320204117404180c20074000899f000a002435d8007049a08c40208751001a49840518a071f561ac438c83668083267c003824d0462018400e8001000a002435d83d71606003493080a300ea06dc7d592a91f320e8439e81b505262eaa00ec99f000a03d400e804f000e003400480610d7600044cf83df00620dac3fe8f4a803b267c00280f50012018435d800707ae0134057822f0002017416a8041003901364cf800500c2001c1268b03046200048ad8051006a0132030c99f001a00240eb8007000a0184034839701ea270493080a3000208840648f5f0a6e198c7cc8255046201940dd823502490196158857b1bf901864cf800d0012075c002822f0002083403092610146032412b86b10cd2037403381b680c3267c00280090ca1003e0078abe80bf003c0e54051801e0d3a024c00f1ccd011e0078bde8087003c3fb4041801e1cc201ac00f05c500b60078dd48043003c8ec401b801e394200bc00f1c8900260038009019e0032004c005004a002400280f5000e069c39180170036090c0078e450082183c8f485d28037001409880f50716006a00bc44304fa005a004c00501ea0542003c0050b5a001c00280f5044202244de89631eba002c06383970012004e0ce807a8013088411a832d0c2e0ad430681b8800f00241938005000e091c00585ad002600844de85931eb900860078e470716041400787310035004e0078005001216b41938007048e002c1858151045e004c010839d0be60f246ea830480430544274838b1dae16b4006800b0a62008403c89848027)) (q (ReplayFast.packedGroup 4 0x27041bb83c901610026004911d0059004e31c82868013002c04a4003800a001c00b8003002e001c0098009001a161c00c80d1120e02ea00cc30b002e0024002804f0002004c0038bbb09b6011200bc00525b60022009c009000a001c009863903de0c5c0ad810f008608ac01040138012001496d8009001a0014003810f004a00841f083c9019e0024002810f008e049c01080d509e6017c2c387230c9e009c120851907e2004c0dc4009803a001c0068029001600bc48380190442001400480170c8a00ac3e340098032020c03e8029005e07bc005801d00d2001c002832d02e6007c3e1877d001100ae017885b1fb900a600e8007003208ac006800500020884019802b007e00a411280310f8e0b344b18400806700640038027028604f401d802b80320074003862b000208ac0028032803b001c00c8005003a00d4596802a806b001400c8069000e08ac01b8221001a00d4025401d800e0064055813d0286020c11592b106f6010a00cc00d0092007464580190042001c0028723008202ac1118c8b004200943b290ef12c6012e20b87a08033001c0028003003a001c111913b000a003400c86d3006b258c0bc4019809202ac003801d038e000408d84db0616343400c401d80920014003801d008e003c27489cb045d00760248007000a) (ReplayFast.packedGroup 3 0x1c0008011001600e2000c0010006001400380091916003400a8017001e08bc4e584e909a2097c1c480130035005e0038009256200140118003000e088400491e5000a00440068015191601a401b89c1025200f48e8826f00ae01540138247016611dc049401384be028c930805309c2034c03889e0801300440008003000a001c00680270026011c010802500be005c4e0841506ee0df41e883c900c606dc06c80090e3600b200bc007004e004400286390b920c5c327812709e64c8c437849b079209040614013804e01a411580370086016c009925d0e2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28170 : (runProg 6 (evenMask 217) (s28170,get4 s28170 0) p28170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h58 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u41 := (R u58 (R u44 (R u42 Z2139 42) 44) 58)
  have u46 := (R u58 (R u44 (R u42 Z2148 42) 44) 58)
  have u34 := (R u58 (R u44 (R u42 Z2150 42) 44) 58)
  have u10 := (R u58 (R u44 (R u42 Z2152 42) 44) 58)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4314 u87 87) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5043,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2240 u108 108),Z5955,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3244 63),(R (R Z7134 u10 10) u34 34),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4513 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1293,(R Z5190 u120 120),Z1293,Z1293⟩,⟨(R u49 Z2515 49),(R Z6412 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,(R (R Z7281 u41 41) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R Z506 u90 90),(R Z4710 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1494,(R (R Z5529 u90 90) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2707 49),Z6806,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3688,(R Z7694 u34 34),Z3688,Z3688⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4875 u72 72) u102 102),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1818,(R Z5679 u102 102),Z1818,Z1818⟩,⟨(R u127 Z3050 127),(R (R Z6995 u34 34) u41 41),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4371 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5097 u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z6034 u82 82),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u63 Z3265 63),(R (R Z7184 u46 46) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4546 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,(R Z5442 u87 87),Z1362,Z1362⟩,⟨(R u113 Z2540 113),(R (R Z6555 u34 34) u46 46),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z7393 u46 46),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z544 79),(R Z4747 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1525 u22 22),(R (R Z5548 u90 90) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2764,Z6836,Z2764,Z2764⟩,⟨Z3767,(R (R (R Z7755 u34 34) u41 41) u46 46),Z3767,Z3767⟩⟩,⟨⟨Z718,(R Z4962 u87 87),Z718,Z718⟩,⟨Z1873,(R Z5730 u96 96),Z1873,Z1873⟩,⟨(R u44 Z3091 44),(R (R Z7042 u10 10) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4407 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5118 u102 102),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2339,(R (R Z6146 u10 10) u41 41),Z2339,Z2339⟩,⟨Z3319,(R Z7224 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4604 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1397,(R Z5469 u87 87),Z1397,Z1397⟩,⟨(R u49 Z2608 49),Z6703,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3581,Z7580,Z3581,Z3581⟩⟩,⟨⟨Z599,(R (R Z4809 u72 72) u87 87),Z599,Z599⟩,⟨(R Z1628 u24 24),(R Z5582 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2870,(R Z6885 u10 10),Z2870,Z2870⟩,Z3829⟩,⟨⟨(R u79 Z743 79),(R Z4980 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1950 u34 34) u40 40) u46 46),(R Z5760 u102 102),(R (R (R Z1950 u34 34) u40 40) u46 46),(R (R (R Z1950 u34 34) u40 40) u46 46)⟩,⟨(R u127 Z3151 127),(R Z7066 u10 10),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4458 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1247,(R Z5148 u102 102),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6219 u46 46) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z7246 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4646,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,(R (R Z5507 u87 87) u120 120),Z1447,Z1447⟩,⟨Z2664,(R (R Z6742 u10 10) u41 41),Z2664,Z2664⟩,⟨Z3644,Z7609,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4827 u72 72) u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z6914 u82 82),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩,Z3882⟩,⟨⟨(R u15 Z764 15),(R Z5010 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5805 u102 102),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3217,(R Z7109 u10 10),Z3217,Z3217⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4328 u87 87) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z5051 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5978,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3250 127),(R (R Z7146 u10 10) u41 41),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4518 u96 96) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u58 Z1301 58),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R u113 Z2527 113),Z6451,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4722 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1499,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2727 113),Z6810,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3733,(R Z7720 u41 41),Z3733,Z3733⟩⟩,⟨⟨Z702,(R Z4899 u72 72),Z702,Z702⟩,⟨(R u44 Z1838 44),(R (R Z5708 u96 96) u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u127 Z3061 127),Z7006,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4379 u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5102 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u44 Z2262 44),Z6067,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3269 63),(R Z7191 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4568,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,(R Z5446 u87 87),Z1371,Z1371⟩,⟨(R u49 Z2545 49),(R Z6563 u34 34),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,Z7423,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4753 u72 72) u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5555 u90 90) u102 102),Z1536,Z1536⟩,⟨(R Z2776 u22 22),(R (R Z6844 u34 34) u46 46),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3793,(R (R Z7764 u34 34) u46 46),Z3793,Z3793⟩⟩,⟨⟨Z722,(R Z4966 u90 90),Z722,Z722⟩,⟨Z1896,(R Z5745 u96 96),Z1896,Z1896⟩,⟨(R Z3119 u122 122),(R (R (R Z7047 u10 10) u41 41) u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4068 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4413 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5129 u102 102),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2344,(R Z6163 u10 10),Z2344,Z2344⟩,⟨Z3325,(R Z7229 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4610 u102 102) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,(R (R Z5477 u87 87) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2622 113),Z6720,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3593,(R Z7588 u34 34),Z3593,Z3593⟩⟩,⟨⟨Z608,(R (R Z4813 u72 72) u90 90),Z608,Z608⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5586 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6891 u10 10) u34 34),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3842⟩,⟨⟨(R u79 Z748 79),Z4989,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2004 104),(R Z5780 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3162 127),(R Z7079 u10 10),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4472 u96 96),Z141,Z141⟩,⟨Z1261,Z5156,Z1261,Z1261⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6226 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R (R (R Z7253 u34 34) u46 46) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R (R Z429 u10 10) u41 41),Z4680,(R (R Z429 u10 10) u41 41),(R (R Z429 u10 10) u41 41)⟩,⟨Z1456,(R Z5511 u90 90),Z1456,Z1456⟩,⟨(R Z2673 u20 20),(R Z6752 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3661,(R Z7633 u34 34),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4849 u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R Z5653 u96 96),Z1789,Z1789⟩,⟨(R u58 (R u42 Z2982 42) 58),Z6959,(R u58 (R u42 Z2982 42) 58),(R u58 (R u42 Z2982 42) 58)⟩,Z3886⟩,⟨⟨(R u15 Z768 15),Z5017,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R (R Z5814 u102 102) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3225 u122 122),(R Z7115 u10 10),(R Z3225 u122 122),(R Z3225 u122 122)⟩,(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4353 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5056,Z935,Z935⟩,⟨(R u44 Z2250 44),Z5995,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3256 127),(R (R Z7161 u10 10) u41 41),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4524 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z5425 u87 87) u90 90),Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z6523,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R Z7333 u34 34),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z517 15),Z4732,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1504,(R (R Z5538 u90 90) u96 96),Z1504,Z1504⟩,⟨(R u113 Z2738 113),Z6818,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3756,(R (R Z7735 u34 34) u41 41),Z3756,Z3756⟩⟩,⟨⟨Z708,(R Z4918 u120 120),Z708,Z708⟩,⟨(R u104 Z1850 104),(R Z5715 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z3071,Z7014,Z3071,Z3071⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4387 u90 90) u102 102),Z35,Z35⟩,⟨Z1023,(R (R Z5106 u90 90) u102 102),Z1023,Z1023⟩,⟨(R (R Z2318 u41 41) u46 46),(R (R Z6103 u10 10) u82 82),(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,⟨(R u63 Z3273 63),(R Z7200 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z249,Z4584,Z249,Z249⟩,⟨Z1387,(R Z5453 u87 87),Z1387,Z1387⟩,⟨(R u113 Z2568 113),(R Z6587 u46 46),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3542,(R Z7450 u34 34),Z3542,Z3542⟩⟩,⟨⟨Z565,(R Z4758 u72 72),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5563 u90 90) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6850 u41 41),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3810,(R Z7791 u46 46),Z3810,Z3810⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4970 u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,(R Z5749 u96 96),Z1913,Z1913⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7053 u10 10),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4417 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨Z2378,(R Z6191 u82 82),Z2378,Z2378⟩,⟨Z3341,(R Z7235 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z344 79),(R Z4616 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,(R Z5486 u87 87),Z1413,Z1413⟩,⟨(R u113 Z2633 113),Z6728,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R Z7594 u34 34),Z3614,Z3614⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5605 u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6898 u10 10),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,Z3866⟩,⟨⟨(R u79 Z752 79),Z5001,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2010 104),Z5785,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3166 127),(R Z7098 u10 10),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4120⟩⟩,⟨⟨⟨Z159,Z4490,Z159,Z159⟩,⟨Z1280,(R (R Z5162 u102 102) u120 120),Z1280,Z1280⟩,⟨Z2454,(R Z6270 u41 41),Z2454,Z2454⟩,⟨Z3437,(R (R Z7261 u46 46) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z441 65),Z4688,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R (R Z5518 u90 90) u120 120),Z1470,Z1470⟩,⟨Z2687,(R Z6756 u82 82),Z2687,Z2687⟩,⟨Z3670,(R (R Z7646 u34 34) u41 41),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4858 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R Z5661 u96 96),Z1799,Z1799⟩,⟨Z3018,(R Z6967 u46 46),Z3018,Z3018⟩,Z3967⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5021 u102 102),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R Z3229 u122 122),(R Z7120 u10 10),(R Z3229 u122 122),(R Z3229 u122 122)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4358 u87 87) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),(R (R Z5091 u87 87) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6018,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3260 127),(R Z7173 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4538 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1351,(R (R Z5430 u87 87) u90 90),Z1351,Z1351⟩,⟨(R u113 Z2535 113),(R Z6538 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R Z7356 u34 34) u41 41),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4740 u72 72) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,(R (R Z5542 u90 90) u102 102),Z1512,Z1512⟩,⟨Z2750,Z6826,Z2750,Z2750⟩,⟨Z3762,(R (R Z7742 u34 34) u41 41),Z3762,Z3762⟩⟩,⟨⟨Z714,(R (R Z4955 u87 87) u96 96),Z714,Z714⟩,⟨Z1860,(R (R Z5721 u96 96) u102 102),Z1860,Z1860⟩,⟨(R u58 (R u44 Z3085 44) 58),(R (R Z7037 u10 10) u82 82),(R u58 (R u44 Z3085 44) 58),(R u58 (R u44 Z3085 44) 58)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4400 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1048 u22 22),(R (R Z5112 u90 90) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2328,(R Z6127 u10 10),Z2328,Z2328⟩,⟨(R u127 Z3296 127),(R Z7218 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4589 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1392,(R (R Z5462 u87 87) u96 96),Z1392,Z1392⟩,⟨Z2594,Z6622,Z2594,Z2594⟩,⟨Z3557,(R Z7574 u46 46),Z3557,Z3557⟩⟩,⟨⟨(R u44 Z585 44),(R Z4767 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6878 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3817,Z7815,Z3817,Z3817⟩⟩,⟨⟨(R u15 Z738 15),(R Z4975 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1922 u102 102),(R Z5756 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3128 63),(R Z7059 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4426 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z5144 u96 96),Z1155,Z1155⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6199 u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3357,(R Z7240 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z375 u40 40),Z4630,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u84 Z1429 84),(R (R Z5503 u87 87) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2645,(R Z6736 u10 10),Z2645,Z2645⟩,⟨Z3618,(R Z7601 u46 46),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4822 u72 72) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5615,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6907 u34 34) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨(R u15 Z760 15),(R Z5006 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5793 u102 102) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u58 Z3195 58),(R Z7104 u10 10),(R u58 Z3195 58),(R u58 Z3195 58)⟩,Z4142⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4502 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1286 u90 90),(R Z5180 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2503 u108 108),Z6407,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R Z7269 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z450 65),Z4702,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R Z5522 u90 90),Z1480,Z1480⟩,⟨(R Z2694 u120 120),(R Z6762 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3680,(R Z7688 u34 34),Z3680,Z3680⟩⟩,⟨⟨Z669,(R Z4867 u72 72),Z669,Z669⟩,⟨Z1813,Z5670,Z1813,Z1813⟩,⟨(R u63 Z3031 63),(R Z6982 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5026 u102 102) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2235,(R Z5869 u120 120),Z2235,Z2235⟩,⟨(R u63 Z3235 63),(R Z7126 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4318 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5044 u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2241,(R Z5959 u10 10),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R (R Z7135 u10 10) u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4514 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u58 Z1295 58),Z5192,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R u49 Z2524 49),Z6414,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7287 u46 46) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z507 u106 106),(R Z4712 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1495,(R Z5530 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2713 49),Z6807,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3725,(R Z7695 u34 34),Z3725,Z3725⟩⟩,⟨⟨(R Z695 u46 46),(R Z4878 u72 72),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u44 Z1826 44),Z5703,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z3051 127),(R (R Z6997 u34 34) u46 46),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4374 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5098 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u44 Z2259 44),Z6050,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3266 63),(R Z7185 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4550 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R (R Z5443 u87 87) u96 96),Z1364,Z1364⟩,⟨Z2541,(R Z6558 u34 34),Z2541,Z2541⟩,⟨Z3521,Z7411,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4748 u72 72) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1526 u22 22),(R Z5550 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2765,Z6837,Z2765,Z2765⟩,⟨Z3769,(R (R Z7756 u34 34) u41 41),Z3769,Z3769⟩⟩,⟨⟨Z719,(R (R Z4963 u87 87) u120 120),Z719,Z719⟩,⟨Z1879,(R Z5739 u96 96),Z1879,Z1879⟩,⟨Z3106,(R (R (R Z7043 u10 10) u34 34) u82 82),Z3106,Z3106⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5126,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2340,(R (R Z6147 u10 10) u41 41),Z2340,Z2340⟩,⟨Z3320,(R Z7225 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z300,(R Z4606 u102 102),Z300,Z300⟩,⟨Z1398,(R (R Z5470 u87 87) u120 120),Z1398,Z1398⟩,⟨(R u49 Z2609 49),(R Z6713 u10 10),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3582,(R Z7584 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z602,(R (R (R Z4810 u72 72) u87 87) u120 120),Z602,Z602⟩,⟨Z1629,(R Z5583 u90 90),Z1629,Z1629⟩,⟨(R Z2880 u40 40),(R Z6888 u10 10),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3830⟩,⟨⟨(R u79 Z744 79),Z4981,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨(R u127 Z3152 127),(R Z7069 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R (R Z7248 u34 34) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z406,Z4648,Z406,Z406⟩,⟨Z1452,(R Z5508 u87 87),Z1452,Z1452⟩,⟨(R Z2670 u20 20),(R Z6745 u10 10),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3645,(R (R Z7619 u41 41) u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z632 15),(R Z4836 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1786,Z5648,Z1786,Z1786⟩,⟨(R u58 Z2978 58),(R Z6915 u82 82),(R u58 Z2978 58),(R u58 Z2978 58)⟩,Z3883⟩,⟨⟨(R u15 Z765 15),(R Z5011 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5809 u102 102),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z3219,(R Z7110 u10 10),Z3219,Z3219⟩,(R Z4153 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4330 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z889 u22 22),Z5052,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z5990 u34 34),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3252 127),(R Z7149 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4519 u96 96) u102 102),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u58 Z1303 58),(R (R Z5421 u87 87) u90 90),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R u113 Z2528 113),(R Z6454 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z7321,Z3489,Z3489⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4724 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1500,(R (R Z5534 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2731 113),(R Z6812 u41 41),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3735,(R Z7727 u46 46),Z3735,Z3735⟩⟩,⟨⟨Z703,(R Z4907 u90 90),Z703,Z703⟩,⟨(R u104 Z1845 104),(R Z5711 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z3062 127),Z7007,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4382 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 Z2267 44),Z6069,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u63 Z3270 63),(R (R Z7192 u34 34) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4578 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1377,(R Z5450 u87 87),Z1377,Z1377⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6571,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3536,(R Z7424 u34 34),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4754 u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2778 u22 22),(R Z6845 u34 34),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3794,(R Z7766 u34 34),Z3794,Z3794⟩⟩,⟨⟨Z723,(R Z4967 u90 90),Z723,Z723⟩,⟨Z1897,(R Z5746 u96 96),Z1897,Z1897⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R (R Z7049 u10 10) u46 46) u82 82),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4414 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5132,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2345,(R Z6174 u82 82),Z2345,Z2345⟩,⟨Z3326,(R Z7230 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4611 u102 102) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1406,(R (R Z5479 u87 87) u102 102),Z1406,Z1406⟩,⟨(R u113 Z2623 113),(R Z6721 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,(R Z7589 u34 34),Z3595,Z3595⟩⟩,⟨⟨Z612,(R (R Z4814 u72 72) u90 90),Z612,Z612⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6893 u10 10),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3847⟩,⟨⟨(R u79 Z749 79),(R Z4991 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2006 104),Z5782,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3163 127),(R Z7095 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4114⟩⟩,⟨⟨⟨Z146,Z4474,Z146,Z146⟩,⟨Z1273,(R Z5157 u102 102),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6228 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R (R Z7254 u34 34) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z434 65),(R Z4682 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R (R Z5512 u90 90) u102 102),Z1464,Z1464⟩,⟨Z2681,(R Z6753 u82 82),Z2681,Z2681⟩,⟨Z3663,Z7640,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R (R Z5654 u96 96) u102 102),Z1796,Z1796⟩,⟨(R u58 Z2983 58),Z6960,(R u58 Z2983 58),(R u58 Z2983 58)⟩,(R Z3895 u72 72)⟩,⟨⟨(R u79 Z785 79),(R Z5018 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2133 u106 106),(R (R Z5815 u102 102) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3226 u122 122),(R Z7116 u10 10),(R Z3226 u122 122),(R Z3226 u122 122)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4354 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R Z5088 u87 87) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z2251 44),Z5999,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3257 127),(R (R Z7167 u10 10) u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4532 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z5427 u87 87) u90 90),Z1343,Z1343⟩,⟨(R u113 Z2532 113),Z6527,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7343 u34 34),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z518 15),(R Z4733 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1506,Z1506⟩,⟨(R u113 Z2743 113),(R Z6819 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3758,(R (R Z7737 u34 34) u46 46),Z3758,Z3758⟩⟩,⟨⟨Z709,Z4919,Z709,Z709⟩,⟨(R u104 Z1851 104),(R Z5716 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u44 Z3079 44),(R Z7024 u41 41),(R u44 Z3079 44),(R u44 Z3079 44)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4388 u90 90) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5107 u90 90),Z1038,Z1038⟩,⟨(R Z2319 u46 46),(R Z6106 u10 10),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3274 63),(R Z7215 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z258,Z4585,Z258,Z258⟩,⟨Z1388,(R (R Z5454 u87 87) u96 96),Z1388,Z1388⟩,⟨(R u113 Z2570 113),Z6591,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,Z7567,Z3543,Z3543⟩⟩,⟨⟨Z573,(R (R Z4759 u72 72) u102 102),Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,Z6860,Z2806,Z2806⟩,⟨Z3811,Z7794,Z3811,Z3811⟩⟩,⟨⟨(R u15 Z732 15),(R Z4971 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R (R Z5750 u96 96) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3124,(R Z7055 u10 10),Z3124,Z3124⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4418 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z5137,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2384,(R (R Z6194 u34 34) u82 82),Z2384,Z2384⟩,⟨Z3351,(R Z7236 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4618 u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1418 u20 20),(R Z5487 u87 87),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2634 113),(R (R Z6731 u10 10) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R Z7595 u34 34),Z3615,Z3615⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4818 u72 72) u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2927 49),(R Z6904 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3868⟩,⟨⟨(R u79 Z754 79),(R Z5002 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2013 104),(R Z5786 u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3175,(R Z7099 u10 10),Z3175,Z3175⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4492,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1282 u90 90),(R Z5163 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6310 u34 34),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3451,(R Z7262 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z5519 u90 90),Z1471,Z1471⟩,⟨(R u84 Z2688 84),(R (R Z6758 u41 41) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3672,(R (R Z7648 u34 34) u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4859 u72 72) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R Z5662 u96 96),Z1808,Z1808⟩,⟨(R u63 Z3024 63),Z6968,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3974 u72 72)⟩,⟨⟨Z811,(R Z5023 u102 102),Z811,Z811⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨(R u63 Z3232 63),(R (R Z7122 u10 10) u41 41),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4362 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z5092 u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6019,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3261 127),(R Z7177 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4540 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R Z5432 u87 87) u96 96),Z1355,Z1355⟩,⟨(R u113 Z2536 113),(R Z6539 u34 34),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7360 u34 34),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4742 u72 72) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,(R Z5545 u90 90),Z1513,Z1513⟩,⟨Z2753,Z6827,Z2753,Z2753⟩,⟨Z3763,(R (R Z7744 u34 34) u46 46),Z3763,Z3763⟩⟩,⟨⟨Z715,(R Z4956 u87 87),Z715,Z715⟩,⟨(R u104 Z1863 104),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u58 Z3086 58),(R (R Z7038 u10 10) u82 82),(R u58 Z3086 58),(R u58 Z3086 58)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4402 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R Z5113 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2329,(R (R Z6131 u10 10) u34 34),Z2329,Z2329⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7219 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4591 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1393,(R (R Z5463 u87 87) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R Z6662 u41 41),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,Z7575,Z3563,Z3563⟩⟩,⟨⟨(R Z586 u10 10),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5578 u90 90) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2846 127),(R Z6879 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3823,(R (R Z7837 u41 41) u46 46),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4976 u90 90) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,(R Z5757 u102 102),Z1923,Z1923⟩,⟨(R u63 Z3136 63),(R Z7060 u10 10),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4434 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5145 u96 96) u120 120),Z1235,Z1235⟩,⟨(R Z2397 u106 106),(R Z6203 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3359,(R (R Z7242 u41 41) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4638 u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1430,(R Z5504 u87 87),Z1430,Z1430⟩,⟨Z2647,(R Z6737 u10 10),Z2647,Z2647⟩,⟨Z3619,Z7602,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1761 u102 102),Z5616,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6908 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨(R u15 Z761 15),(R Z5007 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5795 u102 102),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R Z3201 u46 46),(R Z7105 u10 10),(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4144⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4506,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1287,Z5181,Z1287,Z1287⟩,⟨(R u49 Z2509 49),(R Z6409 u34 34),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z7270 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z452 65),Z4704,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z5523 u90 90) u102 102),Z1490,Z1490⟩,⟨Z2700,Z6777,Z2700,Z2700⟩,⟨Z3682,(R Z7689 u34 34),Z3682,Z3682⟩⟩,⟨⟨Z671,(R (R Z4868 u72 72) u102 102),Z671,Z671⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨(R u63 Z3037 63),Z6989,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5027 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2236 u108 108),Z5871,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z7129 u10 10) u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4322 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z5045,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z5962 u82 82),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3248 127),(R (R Z7139 u10 10) u41 41),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z182,(R Z4515 u96 96),Z182,Z182⟩,⟨(R u58 Z1297 58),(R (R Z5418 u87 87) u90 90),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R u113 Z2525 113),(R Z6426 u41 41),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R (R Z7288 u46 46) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4714,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1496,(R Z5531 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2718 49),(R Z6808 u34 34),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3727,Z7702,Z3727,Z3727⟩⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R Z4890 u72 72),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u44 Z1827 44),Z5704,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z3056 127),(R Z6998 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4375 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),(R Z5100 u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u44 Z2260 44),(R Z6062 u34 34),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3267 63),(R Z7186 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4552 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R Z5444 u87 87),Z1366,Z1366⟩,⟨(R u49 Z2542 49),(R Z6559 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3522,Z7412,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z550 79),(R Z4749 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),(R (R Z5551 u90 90) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2767,(R Z6839 u34 34),Z2767,Z2767⟩,⟨Z3773,(R (R Z7757 u34 34) u41 41),Z3773,Z3773⟩⟩,⟨⟨Z720,(R Z4964 u87 87),Z720,Z720⟩,⟨Z1885,(R Z5741 u96 96),Z1885,Z1885⟩,⟨Z3115,(R (R Z7044 u10 10) u82 82),Z3115,Z3115⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4410 u90 90) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5127 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2342,(R (R Z6155 u10 10) u46 46),Z2342,Z2342⟩,⟨Z3321,(R Z7227 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z302 15),(R Z4608 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1400,(R Z5472 u87 87),Z1400,Z1400⟩,⟨(R u49 Z2610 49),(R Z6714 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z7585,Z3589,Z3589⟩⟩,⟨⟨Z603,(R (R Z4811 u72 72) u87 87),Z603,Z603⟩,⟨(R Z1630 u24 24),(R (R Z5584 u90 90) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2881 u24 24),(R Z6889 u10 10),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3831⟩,⟨⟨(R u79 Z745 79),(R Z4982 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R Z5776 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3153 127),(R Z7071 u10 10),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4466,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,(R Z5154 u120 120),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3393,(R (R Z7249 u34 34) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u1 Z420 1),Z4676,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1454,(R Z5509 u90 90),Z1454,Z1454⟩,⟨(R Z2671 u20 20),(R Z6746 u10 10),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3649,(R Z7620 u41 41),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4838 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,(R Z5650 u120 120),Z1787,Z1787⟩,⟨(R u58 Z2980 58),Z6921,(R u58 Z2980 58),(R u58 Z2980 58)⟩,Z3884⟩,⟨⟨(R u15 Z766 15),(R Z5012 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,(R (R Z5811 u102 102) u120 120),Z2128,Z2128⟩,⟨Z3223,(R (R Z7112 u10 10) u41 41),Z3223,Z3223⟩,(R Z4154 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4336 u87 87) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨(R u44 Z2248 44),(R Z5991 u34 34),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3253 127),(R (R (R Z7159 u10 10) u41 41) u46 46),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z194,(R (R Z4520 u96 96) u102 102),Z194,Z194⟩,⟨(R u58 Z1306 58),(R (R (R Z5422 u87 87) u90 90) u102 102),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R u113 Z2529 113),(R Z6494 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R Z7322 u34 34),Z3491,Z3491⟩⟩,⟨⟨Z512,(R Z4726 u120 120),Z512,Z512⟩,⟨Z1501,(R (R Z5536 u90 90) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2732 113),(R Z6814 u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3739,Z7730,Z3739,Z3739⟩⟩,⟨⟨Z704,(R Z4910 u96 96),Z704,Z704⟩,⟨Z1847,(R Z5713 u96 96),Z1847,Z1847⟩,⟨(R u127 Z3063 127),(R Z7010 u41 41),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4385 u90 90) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),(R (R Z5104 u90 90) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2295,Z6091,Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z7193 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z244,(R Z4580 u120 120),Z244,Z244⟩,⟨Z1381,(R (R Z5451 u87 87) u120 120),Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R Z6578 u41 41),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3538,(R Z7444 u34 34),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z557 79),(R Z4756 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5557 u90 90) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u86 Z2788 86),(R Z6846 u34 34),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3799,Z7773,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4968 u90 90) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R (R Z5747 u96 96) u120 120),Z1911,Z1911⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7050 u10 10) u82 82),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4415 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5134,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2347,(R Z6176 u82 82),Z2347,Z2347⟩,⟨Z3328,(R (R Z7232 u41 41) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4612 u102 102) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,(R (R Z5480 u87 87) u102 102),Z1407,Z1407⟩,⟨(R u113 Z2624 113),Z6722,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3602,(R (R Z7591 u34 34) u41 41),Z3602,Z3602⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4815 u72 72) u90 90) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5599 u96 96) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6895 u10 10) u41 41),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3854⟩,⟨⟨(R u79 Z750 79),(R Z4993 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2007 104),(R Z5783 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3164 127),(R Z7096 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4116⟩⟩,⟨⟨⟨Z152,(R Z4478 u102 102),Z152,Z152⟩,⟨Z1274,(R Z5159 u102 102),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6251,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3403,(R (R Z7255 u34 34) u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u65 Z437 65),(R Z4684 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R Z5515 u90 90),Z1465,Z1465⟩,⟨(R u84 Z2682 84),(R (R Z6754 u34 34) u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3665,(R Z7643 u34 34),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4855 u72 72) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,(R Z5659 u96 96),Z1797,Z1797⟩,⟨(R u58 (R u42 Z2984 42) 58),(R Z6961 u34 34),(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u79 Z788 79),Z5019,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2134 u106 106),(R Z5816 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3227,(R (R Z7118 u10 10) u34 34),Z3227,Z3227⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4355 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z5089 u87 87),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2252 44),(R Z6007 u41 41),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3258 127),(R (R Z7168 u10 10) u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4534 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1349,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1349,Z1349⟩,⟨(R u113 Z2533 113),(R Z6534 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7347 u41 41),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4736 u72 72) u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,(R (R Z5540 u90 90) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2744 113),Z6820,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3759,(R Z7738 u34 34),Z3759,Z3759⟩⟩,⟨⟨Z710,(R (R Z4952 u87 87) u90 90),Z710,Z710⟩,⟨(R u104 Z1856 104),(R (R Z5719 u96 96) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z3080,(R Z7031 u46 46),Z3080,Z3080⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4390 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u22 22),(R Z5109 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2326,(R Z6117 u10 10),Z2326,Z2326⟩,⟨(R u127 Z3291 127),(R Z7216 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z262,Z4587,Z262,Z262⟩,⟨Z1389,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1389,Z1389⟩,⟨(R u113 Z2573 113),Z6595,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3553,(R Z7568 u34 34),Z3553,Z3553⟩⟩,⟨⟨(R u44 Z574 44),(R Z4760 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2814 63),(R (R Z6870 u41 41) u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3813,(R Z7805 u41 41),Z3813,Z3813⟩⟩,⟨⟨(R u15 Z734 15),(R Z4973 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1919 u102 102),(R Z5752 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3125 63),(R Z7057 u10 10),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4419 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R Z5138 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2390,(R (R Z6195 u34 34) u82 82),Z2390,Z2390⟩,⟨Z3352,(R (R Z7238 u34 34) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z354,(R Z4620 u102 102),Z354,Z354⟩,⟨(R Z1420 u20 20),(R Z5498 u87 87),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2635 113),(R Z6733 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z7597,Z3616,Z3616⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4820 u72 72) u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1754,(R Z5607 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2952 113),(R Z6905 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨(R u79 Z757 79),(R (R Z5003 u96 96) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z5787 u120 120),Z2029,Z2029⟩,⟨Z3177,(R (R Z7101 u10 10) u41 41),Z3177,Z3177⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z163,Z4498,Z163,Z163⟩,⟨(R Z1283 u90 90),(R Z5164 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u104 Z2494 104),(R Z6311 u34 34),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3452,(R Z7263 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z447 65),(R Z4698 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1473,(R Z5520 u90 90),Z1473,Z1473⟩,⟨(R u84 Z2689 84),(R (R Z6760 u46 46) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3675,(R Z7649 u34 34),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4865 u72 72) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,(R Z5663 u102 102),Z1809,Z1809⟩,⟨(R u63 Z3025 63),(R Z6972 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5024 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2230,(R Z5860 u120 120),Z2230,Z2230⟩,⟨(R u63 Z3233 63),(R (R Z7124 u10 10) u46 46),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4366 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R (R Z5093 u87 87) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6022,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u127 Z3263 127),(R (R Z7178 u34 34) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4542 u96 96) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1356,(R Z5439 u87 87),Z1356,Z1356⟩,⟨(R u113 Z2537 113),(R (R Z6546 u34 34) u41 41),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R Z7366 u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z539 79),(R Z4743 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,(R Z5546 u90 90),Z1516,Z1516⟩,⟨Z2755,(R Z6829 u34 34),Z2755,Z2755⟩,⟨Z3764,(R Z7745 u34 34),Z3764,Z3764⟩⟩,⟨⟨Z716,(R (R Z4957 u87 87) u102 102),Z716,Z716⟩,⟨(R Z1868 u108 108),(R (R Z5723 u96 96) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u58 (R u44 Z3087 44) 58),(R (R Z7040 u10 10) u82 82),(R u58 (R u44 Z3087 44) 58),(R u58 (R u44 Z3087 44) 58)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4405 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R Z5114 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2330,(R Z6135 u10 10),Z2330,Z2330⟩,⟨Z3317,(R (R Z7221 u41 41) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u86 Z281 86),(R Z4592 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1394,(R (R Z5464 u87 87) u102 102),Z1394,Z1394⟩,⟨(R u49 Z2598 49),(R Z6663 u41 41),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,Z7576,Z3572,Z3572⟩⟩,⟨⟨Z593,(R (R Z4801 u72 72) u87 87),Z593,Z593⟩,⟨Z1619,(R Z5579 u90 90),Z1619,Z1619⟩,⟨(R u127 Z2849 127),Z6881,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3826,(R Z7849 u46 46),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z741 15),(R Z4977 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1934,(R (R Z5758 u102 102) u120 120),Z1934,Z1934⟩,⟨(R u63 Z3137 63),(R (R Z7062 u10 10) u41 41),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4436 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z5146 u96 96),Z1236,Z1236⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6210 u41 41) u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3372,(R (R Z7244 u46 46) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4640 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u84 Z1440 84),(R Z5505 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2652,(R (R Z6738 u10 10) u34 34),Z2652,Z2652⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4824 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),(R Z5617 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z6911 u41 41) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩,⟨⟨(R u15 Z762 15),(R Z5008 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5802 u102 102),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z3211,(R Z7107 u10 10),Z3211,Z3211⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4510,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1290,Z5188,Z1290,Z1290⟩,⟨(R u49 Z2510 49),(R Z6410 u34 34),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R (R (R Z7279 u41 41) u46 46) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z486,Z4706,Z486,Z486⟩,⟨Z1491,(R Z5526 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2701 49),Z6782,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3684,(R (R Z7691 u34 34) u41 41),Z3684,Z3684⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R Z4873 u72 72) u102 102) u120 120),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1815,(R Z5675 u102 102),Z1815,Z1815⟩,⟨(R u127 Z3045 127),Z6990,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2237 u108 108),(R Z5872 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3238 63),(R (R (R Z7131 u10 10) u34 34) u41 41),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4326 u87 87) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5046,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5970,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3249 127),(R Z7142 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4517 u96 96) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1299,(R (R Z5419 u87 87) u90 90),Z1299,Z1299⟩,⟨(R u113 Z2526 113),Z6438,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R Z7290 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4716,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1497,(R (R Z5532 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2719 49),Z6809,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3730,Z7709,Z3730,Z3730⟩⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R Z4892 u72 72),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1828,Z5707,Z1828,Z1828⟩,⟨(R u127 Z3057 127),(R Z6999 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4378 u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5101 u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u44 Z2261 44),(R Z6063 u34 34),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3268 63),(R Z7190 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4556 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1370,(R (R Z5445 u87 87) u102 102),Z1370,Z1370⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6562 u34 34),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3524,(R Z7413 u34 34),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z551 79),(R Z4750 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R (R Z5553 u90 90) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2775 u22 22),(R Z6840 u34 34),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3774,(R (R Z7763 u34 34) u46 46),Z3774,Z3774⟩⟩,⟨⟨Z721,(R Z4965 u87 87),Z721,Z721⟩,⟨Z1894,(R Z5742 u96 96),Z1894,Z1894⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7045 u10 10) u82 82),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4411 u90 90) u120 120),Z88,Z88⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5128,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2343,(R Z6159 u10 10),Z2343,Z2343⟩,⟨Z3322,(R (R Z7228 u34 34) u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4609 u102 102) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1401,(R (R Z5473 u87 87) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2621 113),Z6719,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,Z7586,Z3591,Z3591⟩⟩,⟨⟨Z605,(R (R Z4812 u72 72) u87 87),Z605,Z605⟩,⟨(R Z1631 u24 24),(R (R Z5585 u90 90) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6890 u10 10),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3832⟩,⟨⟨(R u79 Z747 79),(R Z4988 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),Z5777,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3154 127),(R (R Z7078 u10 10) u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4470 u96 96),Z139,Z139⟩,⟨Z1260,Z5155,Z1260,Z1260⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6224 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R (R (R Z7251 u34 34) u41 41) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z423 1),Z4678,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1455,(R (R Z5510 u90 90) u96 96),Z1455,Z1455⟩,⟨(R Z2672 u20 20),(R Z6751 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3651,(R Z7627 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z645 79),(R Z4845 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,Z5652,Z1788,Z1788⟩,⟨(R u58 (R u42 Z2981 42) 58),Z6943,(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩,Z3885⟩,⟨⟨(R u15 Z767 15),Z5015,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R Z5812 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3224 u122 122),(R (R Z7114 u10 10) u46 46),(R Z3224 u122 122),(R Z3224 u122 122)⟩,(R Z4155 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4348 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,(R Z5054 u120 120),Z934,Z934⟩,⟨(R u44 Z2249 44),Z5994,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3254 127),(R (R Z7160 u10 10) u41 41),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4522 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1309 u10 10),(R (R Z5423 u87 87) u90 90),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u113 Z2530 113),(R Z6495 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z7332,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z513 15),Z4730,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1503,(R (R Z5537 u90 90) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2733 113),Z6815,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3741,(R Z7733 u34 34),Z3741,Z3741⟩⟩,⟨⟨Z707,(R Z4912 u102 102),Z707,Z707⟩,⟨Z1848,(R (R Z5714 u96 96) u120 120),Z1848,Z1848⟩,⟨Z3068,Z7013,Z3068,Z3068⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4386 u90 90) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5105 u90 90),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z2317 u41 41) u46 46),Z6095,(R (R Z2317 u41 41) u46 46),(R (R Z2317 u41 41) u46 46)⟩,⟨(R u63 Z3272 63),(R Z7199 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z247,Z4582,Z247,Z247⟩,⟨Z1382,(R Z5452 u87 87),Z1382,Z1382⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6579 u41 41),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3540,(R (R Z7447 u34 34) u41 41),Z3540,Z3540⟩⟩,⟨⟨Z562,(R (R Z4757 u72 72) u96 96),Z562,Z562⟩,⟨Z1553,(R (R Z5558 u90 90) u102 102),Z1553,Z1553⟩,⟨(R u86 Z2797 86),Z6848,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3800,(R Z7784 u41 41),Z3800,Z3800⟩⟩,⟨⟨(R u15 Z728 15),(R Z4969 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R Z5748 u96 96),Z1912,Z1912⟩,⟨(R Z3122 u108 108),(R (R Z7051 u10 10) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4416 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z5135 u120 120),Z1141,Z1141⟩,⟨Z2377,(R Z6182 u82 82),Z2377,Z2377⟩,⟨Z3335,(R (R Z7234 u46 46) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z341 79),(R Z4614 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,(R Z5482 u87 87),Z1410,Z1410⟩,⟨(R u113 Z2632 113),(R Z6725 u41 41),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R (R Z7593 u34 34) u46 46),Z3613,Z3613⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4816 u72 72) u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u58 (R u49 Z2914 49) 58),(R (R Z6897 u10 10) u46 46),(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩,Z3861⟩,⟨⟨(R u79 Z751 79),Z4998,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),Z5784,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3165 127),(R (R Z7097 u10 10) u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4118⟩⟩,⟨⟨⟨Z154,Z4482,Z154,Z154⟩,⟨Z1277,(R Z5161 u102 102),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6254 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R Z7257 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z440 65),Z4686,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R Z5517 u90 90),Z1467,Z1467⟩,⟨(R u84 Z2683 84),(R Z6755 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3668,(R Z7644 u34 34),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4857 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,(R (R Z5660 u96 96) u120 120),Z1798,Z1798⟩,⟨(R u58 Z2987 58),(R Z6965 u41 41),(R u58 Z2987 58),(R u58 Z2987 58)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u79 Z791 79),Z5020,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2135,(R Z5857 u120 120),Z2135,Z2135⟩,⟨(R Z3228 u122 122),(R Z7119 u10 10),(R Z3228 u122 122),(R Z3228 u122 122)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4356 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5090 u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6015 u46 46),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u127 Z3259 127),(R Z7170 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4536 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1350,(R (R Z5429 u87 87) u90 90),Z1350,Z1350⟩,⟨(R u113 Z2534 113),(R Z6535 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7351,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4737 u72 72) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1510,(R (R Z5541 u90 90) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2745 113),Z6821,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3761,(R Z7739 u34 34),Z3761,Z3761⟩⟩,⟨⟨Z712,(R Z4954 u87 87),Z712,Z712⟩,⟨(R u104 Z1857 104),(R (R Z5720 u96 96) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u58 Z3084 58),Z7034,(R u58 Z3084 58),(R u58 Z3084 58)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4398 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R Z5111 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,(R Z6119 u10 10),Z2327,Z2327⟩,⟨(R u127 Z3293 127),(R (R Z7217 u34 34) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z265,Z4588,Z265,Z265⟩,⟨Z1390,(R (R Z5460 u87 87) u96 96),Z1390,Z1390⟩,⟨(R (R Z2593 u82 82) u122 122),Z6619,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3555,Z7569,Z3555,Z3555⟩⟩,⟨⟨(R u44 Z583 44),(R Z4764 u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5574 u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),(R Z6871 u41 41),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3816,(R Z7812 u46 46),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z737 15),(R Z4974 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),(R Z5755 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3127 63),(R (R Z7058 u10 10) u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R (R Z5139 u96 96) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6196 u34 34) u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3353,(R Z7239 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z364,Z4628,Z364,Z364⟩,⟨(R u84 Z1428 84),(R Z5502 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2636 113),(R Z6735 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R Z7599 u41 41),Z3617,Z3617⟩⟩,⟨⟨Z618,(R (R Z4821 u72 72) u90 90),Z618,Z618⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5614 u120 120),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2953 113),(R Z6906 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨(R u15 Z759 15),(R Z5004 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2061 104),Z5788,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u58 Z3188 58),(R (R Z7103 u10 10) u46 46),(R u58 Z3188 58),(R u58 Z3188 58)⟩,Z4138⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4500,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1285 u90 90),Z5179,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u104 Z2495 104),Z6402,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3455,(R (R Z7268 u46 46) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z449 65),(R Z4700 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R (R Z5521 u90 90) u96 96),Z1479,Z1479⟩,⟨(R u84 Z2693 84),(R Z6761 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3677,(R Z7650 u34 34),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z660 79),(R Z4866 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R Z5669 u120 120),Z1812,Z1812⟩,⟨(R u63 Z3030 63),Z6979,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5025 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2231,Z5862,Z2231,Z2231⟩,⟨(R u63 Z3234 63),(R Z7125 u10 10),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4178 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4370 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5094 u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6031 u10 10),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3264,(R Z7179 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4544 u96 96) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1361,(R Z5441 u87 87),Z1361,Z1361⟩,⟨(R u113 Z2538 113),(R (R Z6547 u34 34) u41 41),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,Z7368,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z543 79),(R Z4745 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1519,(R Z5547 u90 90),Z1519,Z1519⟩,⟨Z2756,Z6830,Z2756,Z2756⟩,⟨Z3765,(R Z7746 u34 34),Z3765,Z3765⟩⟩,⟨⟨Z717,(R Z4960 u87 87),Z717,Z717⟩,⟨Z1871,(R (R Z5724 u96 96) u102 102),Z1871,Z1871⟩,⟨(R u44 Z3088 44),(R (R Z7041 u10 10) u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4406 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),(R Z5116 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2331,(R Z6139 u10 10),Z2331,Z2331⟩,⟨Z3318,(R (R Z7223 u46 46) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u86 Z290 86),(R Z4600 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1395,(R Z5468 u87 87),Z1395,Z1395⟩,⟨(R u49 Z2606 49),(R Z6691 u46 46),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3575,(R Z7578 u34 34),Z3575,Z3575⟩⟩,⟨⟨Z594,(R (R (R Z4802 u72 72) u87 87) u96 96),Z594,Z594⟩,⟨(R Z1627 u24 24),(R (R Z5581 u90 90) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6884 u10 10) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3827⟩,⟨⟨(R u79 Z742 79),(R Z4978 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1945 u34 34) u40 40) u46 46),(R Z5759 u102 102),(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R (R Z1945 u34 34) u40 40) u46 46)⟩,⟨(R u63 Z3140 63),(R Z7065 u10 10),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1238,(R Z5147 u96 96),Z1238,Z1238⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6211 u41 41) u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3375,(R Z7245 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4644,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5506 u87 87) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2658,(R Z6739 u10 10),Z2658,Z2658⟩,⟨Z3642,(R Z7606 u41 41),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4825 u72 72) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5622 u102 102) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u58 (R u42 Z2975 42) 58),(R (R Z6913 u46 46) u82 82),(R u58 (R u42 Z2975 42) 58),(R u58 (R u42 Z2975 42) 58)⟩,Z3881⟩,⟨⟨(R u15 Z763 15),(R (R Z5009 u96 96) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5803 u102 102),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z3213,(R (R Z7108 u10 10) u34 34),Z3213,Z3213⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨Z176,Z4512,Z176,Z176⟩,⟨(R u58 Z1292 58),Z5189,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u49 Z2514 49),(R Z6411 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R Z7280 u41 41) u82 82),Z3462,Z3462⟩⟩,⟨⟨Z496,Z4708,Z496,Z496⟩,⟨Z1492,(R Z5528 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2706 49),(R Z6783 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,(R (R Z7693 u34 34) u46 46),Z3686,Z3686⟩⟩,⟨⟨(R (R Z693 u10 10) u46 46),(R (R Z4874 u72 72) u102 102),(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨Z1817,(R Z5676 u102 102),Z1817,Z1817⟩,⟨(R u127 Z3049 127),(R Z6992 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5034,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2238 u108 108),(R Z5915 u34 34),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z7133 u10 10) u34 34) u46 46),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28170 ok28170)
