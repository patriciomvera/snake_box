import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s31631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 1098968476816998436) (lf 57349)) (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 8855256905078282829868) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 666607515668217864) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3342675) (lf 990889780730806320) (lf 9597722763)) (node (lf 129205167055019) (lf 6862963493724590800912) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125265038) (lf 8855446060660679245876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960527) (lf 6567707499954620760076) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 878296495001272336) (lf 8560226100085774745656) (lf 1812111379)) (node (lf 1482805) (lf 819738698689249304) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 74773166424072) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205941) (lf 8117477196528920117260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876937) (lf 837764099630121004) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297269) (lf 963864884028997660) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241869853) (lf 127550328922160) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 7748515297854340235284) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3326245) (lf 8560280132286187012132) (lf 1597579)) (node (lf 1026919682161262724) (lf 1117009268907638868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908945) (lf 9150566939844758159404) (lf 1908945) (lf 1908945)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3514795) (lf 990899676335603760) (lf 95117487743109)) (node (lf 33538124849165) (lf 8855220860888101011472) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448465) (lf 9150666024534118629430) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488242360368) (lf 7674584201973245181964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15944596496389) (lf 1135014318145765392) (lf 1044956066809086012) (lf 15944596496389)) (node (lf 64325255864341) (lf 9150359763266782461976) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 801717705861644300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 7748371182666264117268) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 819750800632234030) (lf 33537051025429) (lf 33537051025429)) (node (lf 137451504287914) (lf 1008905279020367900) (lf 137451504287914) (lf 137451504287914)) (node (lf 139103322218709) (lf 115455096930364) (lf 139103322218709) (lf 139103322218709)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 891803990382575654) (lf 13221568645)) (node (lf 3825524773) (lf 1117015865977405536) (lf 3825524773) (lf 3825524773)) (node (lf 1053962173196812426) (lf 8264979110216524578862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016103) (lf 936823494652854280) (lf 16712016103) (lf 16712016103))) (node (node (lf 13892722831) (lf 3375481) (lf 1098999263142838320) (lf 13892722831)) (node (lf 130853629116558) (lf 9150404794865009737744) (lf 130853629116558) (lf 130853629116558)) (node (lf 102158438020456222141603906) (lf 8855446074954330406990) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 9002776796880513089548) (lf 8255332435) (lf 8255332435))) (node (node (lf 954862087250813074) (lf 1008913529116033048) (lf 9002956971651933814852) (lf 954862087250813074)) (node (lf 1098979476296319140) (lf 9150404799263056248856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2040021) (lf 882786897200971796) (lf 2040021) (lf 2040021)) (node (lf 16712130805) (lf 882786895388868628) (lf 16712130805) (lf 16712130805))) (node (node (lf 221207) (lf 1135002774548742190) (lf 221207) (lf 221207)) (node (lf 516143) (lf 1008922871206674460) (lf 516143) (lf 516143)) (node (lf 12987084341976450695248) (lf 936859779543466058) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 765702100633337892) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 9003001991155533185062) (lf 11208351879)) (node (lf 7046897713) (lf 8855121781696298680336) (lf 7046897713) (lf 7046897713)) (node (lf 61028331806791) (lf 7822257255745224917044) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980517099) (lf 1098953083654209544) (lf 16980517099) (lf 16980517099))) (node (node (lf 82209907429028706310520840) (lf 3441023) (lf 9002947954557074407474) (lf 82209907429028706310520840)) (node (lf 63225878470707) (lf 8043744265628499492880) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 9150566962934502342742) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 7748461250260765179916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 117660831105052) (lf 9003002010946742485066) (lf 13745439023113)) (node (lf 1107986675685277862) (lf 8855401009271242670104) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 1044925280483532836) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332443) (lf 7305739396888977145876) (lf 8255332443) (lf 8255332443))) (node (node (lf 999887088542466190) (lf 963877534855512118) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613893) (lf 1135043453861691420) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 7453286336677250744356) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 8117450188125295378468) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 14027382981) (lf 7896134299634698403884) (lf 14027382981) (lf 14027382981)) (node (lf 1908965) (lf 8559955857719852957704) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3424599) (lf 936849882931986480) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 8043555114444149587984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 9298239976024551850036) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 7748299120674179547148) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 909834881834975292) (lf 10134659219)) (node (lf 64325255864371) (lf 1008889885857382424) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832803989) (lf 891787499385962504) (lf 14832803989) (lf 14832803989)) (node (lf 139104664330421) (lf 8560226075896518934540) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393353) (lf 954870334929666092) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1116987273641295900) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 936846585403932722) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599005) (lf 7748524305053594992660) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1089541) (lf 3326251) (lf 828753594659766310) (lf 1089541)) (node (lf 3691307015) (lf 1008923977362178134) (lf 3691307015) (lf 3691307015)) (node (lf 1044949476048404616) (lf 9298239971626505338924) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257863) (lf 6567788562548890320904) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567664820362) (lf 3342691) (lf 936859778536783920) (lf 94567664820362)) (node (lf 95119165653132) (lf 7822230214356251344912) (lf 95119165653132) (lf 95119165653132)) (node (lf 16175079633) (lf 8265105217603160948794) (lf 16175079633) (lf 16175079633)) (node (lf 16175194345) (lf 9002749775282748817420) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801187861) (lf 878296495538143256) (lf 9002902928456405270596) (lf 46732801187861)) (node (lf 64324987297813) (lf 8855220865286147522584) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 891789698409218060) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 747678905225494548) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 927848737299611694) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 954863182198259740) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944788) (lf 909834883244310596) (lf 138553297944788) (lf 138553297944788)) (node (lf 115457138689183988937637950) (lf 6272640672762163413028) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 7453367402570055188518) (lf 11074183301)) (node (lf 3288653833) (lf 1135039060579942512) (lf 3288653833) (lf 3288653833)) (node (lf 6241738821) (lf 8265096203806836424750) (lf 6241738821) (lf 6241738821)) (node (lf 1117024664621465828) (lf 801715504489578504) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706439) (lf 3539321) (lf 882803388063383602) (lf 13892706439)) (node (lf 3288719377) (lf 8264979093723850162192) (lf 3288719377) (lf 3288719377)) (node (lf 102158438020456222074355730) (lf 8043744303011894837332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 882782497342357516) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 7674755370644922777670) (lf 1237015)) (node (lf 1098979476296204436) (lf 9150422813661565763608) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843353) (lf 945837291984273428) (lf 1843353) (lf 1843353)) (node (lf 17249018101) (lf 990873288056373268) (lf 17249018101) (lf 17249018101))) (node (node (lf 778263) (lf 878304193998700596) (lf 778263) (lf 778263)) (node (lf 17181376672) (lf 981902372551442460) (lf 17181376672) (lf 17181376672)) (node (lf 12987084341976450596896) (lf 1098989367538212938) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 828752495148138532) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 990885382684278826) (lf 7305658333200028598407)) (node (lf 1400875) (lf 783705503086903312) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 8265069185507607035956) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175112365) (lf 8117450172732132589576) (lf 16175112365) (lf 16175112365))) (node (node (lf 79724190736521) (lf 107212047671312) (lf 1044936275599523896) (lf 79724190736521)) (node (lf 133602945179827) (lf 9298122862643030704144) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 9298167937122211463254) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 1044912086343712780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330320810210796666888) (lf 131952334995484) (lf 9003002014245277368400) (lf 10330320810210796666888)) (node (lf 1515577) (lf 8855419023669752184856) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 93464864096298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 9002839851673342902292) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 7822203208151649861676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 9002812838871671652388) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 7748542328248197529636) (lf 1335429)) (node (lf 3020201989) (lf 1117005970372755534) (lf 3020201989) (lf 3020201989)) (node (lf 1908935) (lf 9150512896649229615148) (lf 1908935) (lf 1908935)) (node (lf 1876165) (lf 738665108900970504) (lf 1876165) (lf 1876165))) (node (node (lf 13624500363) (lf 3473755) (lf 111055640952880) (lf 13624500363)) (node (lf 33538393350187) (lf 9297933711458680799248) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434513) (lf 9150422830154240180278) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 6125057699778824273932) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 954870333050617872) (lf 1098986069003108412) (lf 12013723795)) (node (lf 29140480991253) (lf 6420241640352802766872) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 990866691188293640) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150688575524852891828) (lf 8560280119092047478796) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6107144219) (lf 1008900885470511148) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 837765192095219740) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 936849883938816056) (lf 8389369941) (lf 8389369941)) (node (lf 16980549853) (lf 8117477200926966628372) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 945847186716229670) (lf 2483134469)) (node (lf 127005875364007) (lf 1008926174237950042) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214667) (lf 8043591159733843034158) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 8117315064743311228936) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 3457393) (lf 1098989367538040880) (lf 3154255887)) (node (lf 91277957943850287122169894) (lf 8855247882485865283600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898670224) (lf 9298276008120105762874) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952529) (lf 7231871351402665394188) (lf 17248952529) (lf 17248952529))) (node (node (lf 83418980840616371656237060) (lf 878301993096364056) (lf 8560199085085080240196) (lf 83418980840616371656237060)) (node (lf 99517816152213) (lf 7822230218754297856024) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761493) (lf 945832893937762316) (lf 1761493) (lf 1761493)) (node (lf 9150697582724241866934) (lf 7748380189865518874644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 1080963973643681820) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 1044942872669577284) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 747687702123823140) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8560172046994641551398) (lf 2617319431)) (node (lf 7046750217) (lf 6420151563962208682000) (lf 7046750217) (lf 7046750217)) (node (lf 5436383245) (lf 8265123225404600696878) (lf 5436383245) (lf 5436383245)) (node (lf 2056427) (lf 7231952413996934955016) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854093) (lf 3391869) (lf 1044932977064640562) (lf 26939175854093)) (node (lf 7583703085) (lf 8265069165716397735952) (lf 7583703085) (lf 7583703085)) (node (lf 133605361377491) (lf 9298122900026426048596) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 1044912086343614476) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893331) (lf 98966985670684) (lf 9003002008747719229510) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 8265069170114444247064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278171) (lf 90166329212964) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114361) (lf 7231925398996240449556) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319067) (lf 1008913530995081268) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 1008926169741606940) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 1098992666073096272) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105597) (lf 936838887815643172) (lf 2105597) (lf 2105597)))) (node (node (node (lf 84122371432583) (lf 3178833) (lf 7674728333653995716650) (lf 84122371432583)) (node (lf 58827831894059) (lf 963849490866077712) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300559) (lf 8855392017465150701620) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063198040236) (lf 8560226073697495678984) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 114909770817677) (lf 117660831105059) (lf 7748515317645549535288) (lf 114909770817677)) (node (lf 102816619585683) (lf 8855446040869469945872) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 9298276025712291807322) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 7674728317161321299980) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345582600) (lf 138549404860444) (lf 9003056064037875679324) (lf 10330428900450345582600)) (node (lf 3825655833) (lf 9298167903037351002136) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 990885382885965866) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 936830091722719252) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780625) (lf 927848738104918074) (lf 10805780625) (lf 10805780625)) (node (lf 12027736550504854511682) (lf 9150368781461153497132) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925283) (lf 7674476113383164837896) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 8117396144929766834212) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 8560226089090658467876) (lf 1335431)) (node (lf 125906229502117) (lf 981901280086278228) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027366537) (lf 8265105209906579554348) (lf 14027366537) (lf 14027366537)) (node (lf 15369543845) (lf 7231862342004387381256) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946296333) (lf 3408225) (lf 134148203708464) (lf 1946296333)) (node (lf 33538124898317) (lf 7600842263873569800208) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 8265105215404137693238) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 1008913528579162128) (lf 990902974870536252) (lf 14161436819)) (node (lf 33538930286613) (lf 7600833261072361553944) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 738667311078342668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 6789140490831622602772) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1116999921515298860) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1080959575597105180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983196) (lf 107758515421244) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056863) (lf 8117504222524730900500) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 8117369124431514189862) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1135026965952036954) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 9297969756748374245422) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 801715503818473480) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3178869) (lf 1098992666072973360) (lf 5301985295)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834460741651) (lf 8265105228598277226574) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255348851) (lf 765688905688498188) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136316053) (lf 963859940656201752) (lf 8560226106682844512324) (lf 117110136316053)) (node (lf 134702591025317) (lf 9297969744653746339864) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761433) (lf 738671709124853780) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515448) (lf 7674611227969055965204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270363) (lf 1080959579020197934) (lf 270363) (lf 270363)) (node (lf 68723570810909) (lf 1116994970222805020) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 945864779774967878) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 8117315080136474017828) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 3825508361) (lf 7600743184681767469072) (lf 3825508361) (lf 3825508361)) (node (lf 1495245659191197708) (lf 9150666020136072118318) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3539325) (lf 8117477217419641045042) (lf 44531361882121)) (node (lf 32439284441139) (lf 8265096187314162008080) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929188018558074372242) (lf 9298167936022699835476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 9002812825677532119052) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 102265520603164) (lf 9002947967751213940810) (lf 12282159239)) (node (lf 135802102669491) (lf 9150539907251877609496) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 909817291058266148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 8560090972305744085012) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269911) (lf 1135014320561684532) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 1080987063388209180) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1044956066809110620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 1098968476816900132) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10268844169) (lf 3195219) (lf 9002956957358282653738) (lf 10268844169)) (node (lf 96218878664843) (lf 1134986279256293392) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532684431) (lf 8265105214304626065460) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554573095084) (lf 9003001974662858768392) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 936836693155233928) (lf 878285499884830736) (lf 7674755362948341383224) (lf 936836693155233928)) (node (lf 8929061901273753084066) (lf 9298275985030361579536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14295916741) (lf 9298276037806919712880) (lf 14295916741) (lf 14295916741)) (node (lf 139104664576181) (lf 9002893890470824935436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416393367) (lf 810742501865848876) (lf 12416393367) (lf 12416393367)) (node (lf 8120639541) (lf 810742494416699420) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 114354578513968) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 1098959680723976212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1843361) (lf 1008908582051905594) (lf 1843361) (lf 1843361)) (node (lf 98531217821735768159698950) (lf 8855247897879028072492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 6124985639985762959368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 909817289648865316) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 7453367401470543560740) (lf 155653)) (node (lf 417827) (lf 1135014320964337722) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 9150404810258172526636) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 7231790284410349322248) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3424597) (lf 1098976173398310960) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 7600833256674315042832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 9150593965840568942644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 666609714691473420) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 9002947957855609290808) (lf 3422724115)) (node (lf 33538930286643) (lf 927825091356753944) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319253) (lf 828737104602660872) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641074869) (lf 9002920912068589207564) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416393365) (lf 878304193461829676) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 981879282806915100) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605853) (lf 134148203995184) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227422780) (lf 8117450179329202356244) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1335443) (lf 3424553) (lf 9003001990056021557284) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712265) (lf 8855446056262632734764) (lf 1712265) (lf 1712265)) (node (lf 6912794663) (lf 9002749773083725561864) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3539297) (lf 1044942872669356080) (lf 774698310208405636)) (node (lf 11611234469) (lf 9150368766067990708240) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353743) (lf 9298276005921082507318) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577380161132323012656) (lf 7748371178268217606156) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 29139004497941) (lf 89620398440472) (lf 1098999263142838332) (lf 29139004497941)) (node (lf 33538661720085) (lf 7822203197156533583896) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 828739303625916428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 8117306064141126238228) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384602653) (lf 878301994572759086) (lf 51131384602653) (lf 51131384602653)) (node (lf 137451504287898) (lf 1080962874132037660) (lf 137451504287898) (lf 137451504287898)) (node (lf 1135030266232520916) (lf 120952655151164) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974943) (lf 8560280123490093989908) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 990883183661121574) (lf 10000375941)) (node (lf 2617548809) (lf 1135030262339436640) (lf 2617548809) (lf 2617548809)) (node (lf 5436432453) (lf 9297996778346138517550) (lf 5436432453) (lf 5436432453)) (node (lf 16175145189) (lf 990866690986606600) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222795) (lf 3424633) (lf 1099005860212703280) (lf 11745222795)) (node (lf 3288719405) (lf 9297978747454954586128) (lf 3288719405) (lf 3288719405)) (node (lf 102157552558725185994768402) (lf 9150593980134220103758) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 801717702841729036) (lf 7718199347) (lf 7718199347))) (node (node (lf 7822230218758660702340) (lf 1080971123154092056) (lf 8560280149878373056580) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 7822257240352062128152) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1745049) (lf 891794096455729172) (lf 1745049) (lf 1745049)) (node (lf 136905775554745) (lf 909808493555744788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221199) (lf 1135014320159031342) (lf 221199) (lf 221199)) (node (lf 17248493729) (lf 1080980466318344220) (lf 17248493729) (lf 17248493729)) (node (lf 12986944728738600452128) (lf 945866978798223434) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 7674611236765148987428) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 9003056034351061729318) (lf 13355835527)) (node (lf 7046832137) (lf 9150269686876188377104) (lf 7046832137) (lf 7046832137)) (node (lf 44535523106831) (lf 7896044232040197341236) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175161517) (lf 7453367386077380771848) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849072140) (lf 3473791) (lf 9002956961756329164850) (lf 82209907429036952849072140)) (node (lf 92487031301390908245950482) (lf 8265105194513416765456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 9298140915524447191126) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867061) (lf 9002839847275296391180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31337759301653) (lf 119859854393372) (lf 8117513262709334491216) (lf 31337759301653)) (node (lf 1107986675685277846) (lf 9150548914451132366872) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855819) (lf 1098968476817285156) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 7453313349478921994260) (lf 8255266907) (lf 8255266907))) (node (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 6641611587432091074604) (lf 6778691653) (lf 6778691653)) (node (lf 1876131) (lf 6124949611188743929864) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7674647265562168016932) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8560172045895129923620) (lf 1106053)) (node (lf 1466531) (lf 1008919577168183374) (lf 1466531) (lf 1466531)) (node (lf 1630405) (lf 8043708252224643252268) (lf 1630405) (lf 1630405)) (node (lf 16443580645) (lf 9002677715489687502856) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3359067) (lf 1044936275599491120) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 8264916043329066860560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 9298276004821570879540) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 8117234002149041668108) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 936856480001851452) (lf 10403094675)) (node (lf 33538661834789) (lf 1080947480969052184) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443416773) (lf 909801897895477256) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513108) (lf 9002947933666353479692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6789122479188201341064) (lf 963864889196724268) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 1135001672419213340) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 990889780932476978) (lf 8389402717) (lf 8389402717)) (node (lf 17249050869) (lf 9002902902068126203924) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 91263492030502) (lf 1409359877)) (node (lf 6912663591) (lf 1080981571400237142) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 9298276000423524368428) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 6789149491433807593480) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 3285391) (lf 945866977925742640) (lf 94567463469188)) (node (lf 1433647) (lf 7896017190651223769104) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 8265123232001670463546) (lf 15101206673) (lf 15101206673)) (node (lf 16175194321) (lf 6272640659568023879692) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840616371656237074) (lf 783715955561054232) (lf 7674755369545411149892) (lf 83418980840616371656237074)) (node (lf 101716973740197) (lf 9150368770466037219352) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650887) (lf 909804096918732812) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 6567788569145960087572) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 954858789453594670) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 963870381587218460) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295956) (lf 936856481008582724) (lf 138553499295956) (lf 138553499295956)) (node (lf 2105595) (lf 747687701318516772) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 7674728331454972461094) (lf 13221666949)) (node (lf 7046832167) (lf 1135043458626453624) (lf 7046832167) (lf 7046832167)) (node (lf 5033730061) (lf 8855392014166615818286) (lf 5033730061) (lf 5033730061)) (node (lf 1925227) (lf 7748434226463977652232) (lf 1925227) (lf 1925227))) (node (node (lf 13892968591) (lf 3187075) (lf 909824986230259762) (lf 13892968591)) (node (lf 7583703087) (lf 8855274904083629555728) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 8265105231896812109908) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 909804095509233676) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 94568939094044) (lf 8117477228414757322822) (lf 3691192343)) (node (lf 1499191) (lf 9297996766251510611992) (lf 1499191) (lf 1499191)) (node (lf 2039961) (lf 990873288258060308) (lf 2039961) (lf 2039961)) (node (lf 141303956283577) (lf 1098959680723877908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 516111) (lf 927848737702264884) (lf 516111) (lf 516111)) (node (lf 2097312) (lf 1008923970718318620) (lf 2097312) (lf 2097312)) (node (lf 15101305041) (lf 945870277333106768) (lf 15101305041) (lf 15101305041)) (node (lf 17249050873) (lf 90163980402724) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3359055) (lf 828755793951522858) (lf 1122313)) (node (lf 32438747504683) (lf 810727101253779472) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 8855364995867386429492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517037) (lf 9002893888271801679880) (lf 16980517037) (lf 16980517037))) (node (node (lf 114908697059469) (lf 13086515228) (lf 1098979471933276216) (lf 114908697059469)) (node (lf 102816485367955) (lf 8265123208911926280208) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 8855446081551400173658) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 1098955282677465100) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10330428900450345598996) (lf 131954482479132) (lf 8560280157574954451026) (lf 10330428900450345598996)) (node (lf 3825655861) (lf 9298140881439586730008) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675162) (lf 882798991828877354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 882786895388966932) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214797329) (lf 1116999922186387510) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 630578718649188360) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 828752495416639524) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 8117477209723059650596) (lf 1597573)) (node (lf 6778363941) (lf 1135020368882270286) (lf 6778363941) (lf 6778363941)) (node (lf 1630345) (lf 8265096202707324796972) (lf 1630345) (lf 1630345)) (node (lf 1876133) (lf 6567779555349635563528) (lf 1876133) (lf 1876133))) (node (node (lf 1155085) (lf 3244381) (lf 114354578489392) (lf 1155085)) (node (lf 26941055131661) (lf 6641611572038928285712) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096337) (lf 9297996782744185028662) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 6272631652368769122316) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 909835981346619452) (lf 14161207443)) (node (lf 64324987412517) (lf 6641602569237720039448) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 1044909887320743944) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 9003001976861882023948) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6107389979) (lf 1008913530458210348) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 954858784151683100) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820701) (lf 990893079265796152) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975708) (lf 8560199058696801173524) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 990883183661023270) (lf 4630618117)) (node (lf 127005338427527) (lf 1008926176385433690) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829979607051) (lf 8264952088618760306734) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301739535) (lf 3482023) (lf 945870276460675120) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 9150395787665754980368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 7896161339924160348238) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 7674593209172499939340) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 99516071190675) (lf 878304192119652376) (lf 9002920942854914785348) (lf 99516071190675)) (node (lf 134702322573477) (lf 8264952076524132401176) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843415) (lf 990868890211549196) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 8117315071340380995604) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 981891932828155950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 1116992771199516700) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1098986069003329604) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 7231871364596804927524) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 3825606693) (lf 6641512492847125954576) (lf 3825606693) (lf 3825606693)) (node (lf 6241787917) (lf 8855446057362144362542) (lf 6241787917) (lf 6241787917)) (node (lf 1925323) (lf 7674674271766769500168) (lf 1925323) (lf 1925323))) (node (node (lf 44531361898509) (lf 3416479) (lf 1098976173398392882) (lf 44531361898509)) (node (lf 62125695672337) (lf 8855364976076177129488) (lf 62125695672337) (lf 62125695672337)) (node (lf 120410953375891) (lf 8265123246295321624660) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 1098955282677366796) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 107214463729692) (lf 7748569370736682729546) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 7896161310237346398232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 828752497765449764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 7674647256766074994708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319063) (lf 1116991674574110772) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 1080983764853276700) (lf 581699) (lf 581699)) (node (lf 843877) (lf 990907373118521426) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 945846087204601892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907719) (lf 3211601) (lf 8560172049193664806954) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 1008885487810871312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717255) (lf 9150539922645040398388) (lf 131405532717255) (lf 131405532717255)) (node (lf 131957100675244) (lf 9002947931467330224136) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 720655664502898824) (lf 119859854393379) (lf 8560172056890246201400) (lf 720655664502898824)) (node (lf 133603213631667) (lf 9150593946049359642640) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 7748515293456293724172) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84122774184073) (lf 138551552344092) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639543) (lf 9150666008041444212760) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 6375833648) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 945837291111677972) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319065) (lf 954870335869190202) (lf 1319065) (lf 1319065)) (node (lf 12027664488512300269574) (lf 9297942734051098345516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990851) (lf 8117197971152999383048) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 9002947946860493013028) (lf 1597575)) (node (lf 810742502000967812) (lf 1008922875703066708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1908933) (lf 8855401020266358947884) (lf 1908933) (lf 1908933)) (node (lf 1892455) (lf 7453223270889304653832) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 3440993) (lf 909834881834975280) (lf 3020038157)) (node (lf 33538393350181) (lf 7822203192758487072784) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716473473078771728) (lf 8855401025763917086774) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 738667308729532428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 1098989367538040892) (lf 7748434236364146507923)) (node (lf 64325524332597) (lf 7822194189957278826520) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 747674510333100044) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 738671706776043540) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 1135001675037114412) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 1135002771930857500) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890978005) (lf 108858027065404) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 9002947938064399990804) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9002812839971183280166) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1080987066810892384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398212802) (lf 7896026214343152943150) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121032805) (lf 828737101985349640) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731956875) (lf 3277173) (lf 990907372917112880) (lf 9731956875)) (node (lf 96218677297294) (lf 7896026197850478526480) (lf 96218677297294) (lf 96218677297294)) (node (lf 63228026200147) (lf 9150548944137946316878) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 765688906493804556) (lf 7852679251) (lf 7852679251))) (node (node (lf 117110136283269) (lf 963877532842246168) (lf 9002947964452679057476) (lf 117110136283269)) (node (lf 134702591025301) (lf 6863008534118911098904) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711868569) (lf 81370236190740) (lf 16711868569) (lf 16711868569)) (node (lf 13872496543863466164280) (lf 9002776801278559600660) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270359) (lf 1080971124630487086) (lf 270359) (lf 270359)) (node (lf 68723570745373) (lf 963883575726948380) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 990900776048754758) (lf 1827031) (lf 1827031)) (node (lf 1153058960071049438) (lf 8560036937906308562980) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 9002947947960004640806) (lf 10134560903)) (node (lf 7046897701) (lf 7822104113566684741648) (lf 7046897701) (lf 7046897701)) (node (lf 1495245659191148556) (lf 7822239241346715402292) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16846250187) (lf 936823494652952584) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398541) (lf 3359103) (lf 8560199075189475590194) (lf 44533509398541)) (node (lf 32439150206995) (lf 8855391997673941401616) (lf 32439150206995) (lf 32439150206995)) (node (lf 8929206032956583854226) (lf 9298276022413756923988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867123) (lf 7231952416195958210572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 107214866432028) (lf 8117513259410799607882) (lf 14429905047)) (node (lf 101717107859607) (lf 9298113859841822457880) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 936838888822538276) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 9002812830075578630164) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 878304194132918326) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1117015860944044060) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1098999263142862940) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 6789203550022498926628) (lf 2105585) (lf 2105585)))) (node (node (node (lf 684626317392527492) (lf 3227987) (lf 9003001993354556440618) (lf 684626317392527492)) (node (lf 129204361732267) (lf 6420241635954756255760) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 8855401024664405458996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155217544) (lf 89619861569552) (lf 8117477220718175928376) (lf 936836693155217544)) (node (lf 8929043885775664726162) (lf 774702701744455704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443416787) (lf 630578720997998600) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028069) (lf 7674737324360576057356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88520954912905) (lf 878300894926897196) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119897) (lf 819749693805658140) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869909) (lf 114355585286192) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 7305793440084505690132) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 1335331) (lf 1335331)) (node (lf 14430101703) (lf 9150395803058917769260) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 666607514862911496) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 936838887815741476) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 7674728330355460833316) (lf 286725)) (node (lf 1351843) (lf 954876383787122766) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 8855274919476792344620) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 7748299118475156291592) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3359063) (lf 101159096746032) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 7822194185559232315408) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 9298167918430513791028) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 878297594512916496) (lf 9002956965054864048184) (lf 5570207763)) (node (lf 31339638579237) (lf 954846689523630104) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804037) (lf 74773166522376) (lf 14832804037) (lf 14832804037)) (node (lf 139104664461525) (lf 7748569336651822268428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715631349897) (lf 927836092177694764) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622839) (lf 1008900880973791260) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 882803389875388466) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025498824769596) (lf 8560172037099036901396) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1597587) (lf 3162411) (lf 9003056033251550101540) (lf 1597587)) (node (lf 1368103) (lf 981902379597906006) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 9150593961442522431532) (lf 15638077577) (lf 15638077577)) (node (lf 16040927463) (lf 6272640657369000624136) (lf 16040927463) (lf 16040927463))) (node (node (lf 79174300680324) (lf 3162467) (lf 1098986069003108400) (lf 79174300680324)) (node (lf 11611234445) (lf 9297942718657935556624) (lf 11611234445) (lf 11611234445)) (node (lf 123709085573265) (lf 7896161328929044070458) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279995991730552880) (lf 8117306059743079727116) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46731190542357) (lf 107212584484888) (lf 1099005860212703292) (lf 46731190542357)) (node (lf 64325524299813) (lf 7895990173451506008088) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134471) (lf 76972189777932) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 8560027921910960783380) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537050976269) (lf 837765199141748782) (lf 33537050976269) (lf 33537050976269)) (node (lf 137451504222362) (lf 1116991671687872540) (lf 137451504222362) (lf 137451504222362)) (node (lf 123160135155924) (lf 127550328922172) (lf 123160135155924) (lf 123160135155924)) (node (lf 909407) (lf 9003001981259928535060) (lf 909407) (lf 909407)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 1044926379994873894) (lf 11074117765)) (node (lf 7046750245) (lf 1135030264486920288) (lf 7046750245) (lf 7046750245)) (node (lf 6241787979) (lf 8265069182209072152622) (lf 6241787979) (lf 6241787979)) (node (lf 16712016101) (lf 1044909887320358920) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892706443) (lf 3449251) (lf 828760191998033970) (lf 13892706443)) (node (lf 26941189365777) (lf 7822257235954015617040) (lf 26941189365777) (lf 26941189365777)) (node (lf 102158438002440724053245970) (lf 9298167932724164952142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 828739301008605196) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 1116999920173121560) (lf 9003002007648207601732) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 8264979098121896673304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852185) (lf 909808494965243924) (lf 16711852185) (lf 16711852185)) (node (lf 136905775456441) (lf 936830091722620948) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778267) (lf 878301994975412276) (lf 778267) (lf 778267)) (node (lf 1507488) (lf 1117009263874179100) (lf 1507488) (lf 1507488)) (node (lf 12987084341976450695200) (lf 990902975072010314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 8117333094534983532580) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 93462515286058) (lf 11208417415)) (node (lf 7046897673) (lf 9297843639466133225488) (lf 7046897673) (lf 7046897673)) (node (lf 61028197556295) (lf 8855274923874838855732) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980467885) (lf 7674728314962298044424) (lf 16980467885) (lf 16980467885))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 9003001997752602951730) (lf 82209907429036952849072136)) (node (lf 92487031319405306755432466) (lf 8855401004873196158992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 8855446079352376918102) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306045013) (lf 936825693676208140) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 31337759285257) (lf 123156241842204) (lf 9002956978249003581520) (lf 31337759285257)) (node (lf 1107986675685179542) (lf 9298122867041077215256) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 882796792805621798) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 7674674278363839266836) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830105) (lf 1008906383028650038) (lf 2214830105) (lf 2214830105)) (node (lf 5704818693) (lf 6715398563727063498796) (lf 5704818693) (lf 5704818693)) (node (lf 1925351) (lf 6272523563778688778248) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 8117369123332002562084) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 9002893903664964468772) (lf 1138821)) (node (lf 1351717) (lf 1008919579315667022) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 8265069181109560524844) (lf 1712327) (lf 1712327)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3391835) (lf 107756703416368) (lf 11476885643)) (node (lf 1417261) (lf 8855211853688846254096) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 7896044233139708969014) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 8559955859918876213260) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 878304191582781456) (lf 990899676335603772) (lf 12013707411)) (node (lf 33538661834773) (lf 1116976278524887064) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295802005) (lf 936823495659749384) (lf 14295802005) (lf 14295802005)) (node (lf 9298276040563618513076) (lf 8117513225325939146764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 981879287706239020) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 810743593928343580) (lf 16711622809) (lf 16711622809)) (node (lf 6510321693) (lf 882806688410271800) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 7674755343157132083220) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 882796790993518630) (lf 2483101701)) (node (lf 56628540203047) (lf 1117010368419266646) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 6862999539014284247086) (lf 6107553867) (lf 6107553867)) (node (lf 16040911047) (lf 747672308961034248) (lf 16040911047) (lf 16040911047))) (node (node (lf 94567664820356) (lf 3375473) (lf 990902974870536240) (lf 94567664820356)) (node (lf 26941189349415) (lf 8043591143241168617488) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 9150593969139103825978) (lf 16174948497) (lf 16174948497)) (node (lf 17248952553) (lf 747674507178983436) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840614172431630340) (lf 878297595049787416) (lf 7748542345840383574084) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 6715425574329711493144) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 936825693676232716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 747678906030800916) (lf 16577781943) (lf 16577781943))) (node (node (lf 85835946946058649289785356) (lf 954870335063883822) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 981884780365135900) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 945863680263340100) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 6567788577942053109796) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 7748515307749944885286) (lf 13221798021)) (node (lf 3825524745) (lf 684626310076760080) (lf 3825524745) (lf 3825524745)) (node (lf 6241738765) (lf 8265105211006091182126) (lf 6241738765) (lf 6241738765)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3219847) (lf 936846584397135922) (lf 1187857)) (node (lf 62125695688721) (lf 9150422809263519252496) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 8855401042256591503444) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 936825693676109836) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 95668450738204) (lf 8560235114981610897478) (lf 5838675991)) (node (lf 31339772796967) (lf 7822347312344609701912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253227672) (lf 1044916484390510612) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114409) (lf 6789203541226405904404) (lf 16712114409) (lf 16712114409))) (node (node (lf 778255) (lf 963877534721294388) (lf 778255) (lf 778255)) (node (lf 17181376672) (lf 1080981565829988380) (lf 17181376672) (lf 17181376672)) (node (lf 17248821469) (lf 990906273606893648) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 882795691481890852) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677860873) (lf 3408207) (lf 990885382684377130) (lf 1677860873)) (node (lf 32438613270539) (lf 819734300642738192) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929432590) (lf 9150512901047276126260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980418733) (lf 8117477194329896861704) (lf 16980418733) (lf 16980418733))) (node (node (lf 88520417976457) (lf 95668450910254) (lf 7453367412465659838520) (lf 88520417976457)) (node (lf 133603213615283) (lf 8855419019271705673744) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045637) (lf 9150593986731289870426) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676543674628493180980) (lf 7305793435686459179020) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330428896601853558792) (lf 136350381572124) (lf 9003002015344788996178) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 8855446045267516456984) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 909820589593149482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 891794094777925652) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830169) (lf 1135007172595253302) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 8264925065921484406828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 7231754255613330292744) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 7231952429390097743908) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8560199067492894195748) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 963886879429279828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995657) (lf 8855392013067104190508) (lf 15637995657) (lf 15637995657)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957189) (lf 3318163) (lf 120952453562416) (lf 1140957189)) (node (lf 33538124898341) (lf 6715398548333900709904) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223377) (lf 7896161326730020814902) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 738667307924226060) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 936859778536783932) (lf 12013756563)) (node (lf 64324987412501) (lf 6715389545532692463640) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 1098953083654496264) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040562678857908) (lf 738671705970737172) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12550627475) (lf 1080971124496269356) (lf 12550627475) (lf 12550627475)) (node (lf 67624059232299) (lf 981880382318559260) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556701) (lf 990893079467360312) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 9002920916466635718676) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 1044926379994775590) (lf 2483200005)) (node (lf 819750800901554310) (lf 1080983770423492698) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 8855247898978539700270) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 765686706665242632) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3506545) (lf 990906273405468720) (lf 5301723147)) (node (lf 96218744414351) (lf 9297969740255699828752) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 8265096221399022469198) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 8117315066942334484492) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 927848735823216664) (lf 7748569367438147846212) (lf 117110136283283)) (node (lf 134702322573461) (lf 8855247886883911794712) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255833) (lf 1044912086343999500) (lf 15101255833) (lf 15101255833)) (node (lf 66528306077753) (lf 8560036929110215540756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 1008901984982138926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 1135007169977434140) (lf 33538661785629) (lf 33538661785629)) (node (lf 778319) (lf 909835982755938374) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 7453232293481722200100) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 7674755353052736733222) (lf 4764852231)) (node (lf 3288637449) (lf 6715299469142098378768) (lf 3288637449) (lf 3288637449)) (node (lf 6241689613) (lf 9150593962542034059310) (lf 6241689613) (lf 6241689613)) (node (lf 1925291) (lf 7748461248061741924360) (lf 1925291) (lf 1925291))) (node (node (lf 26939175854089) (lf 3441021) (lf 7674728338052042227762) (lf 26939175854089)) (node (lf 7583703057) (lf 9150512881256066826256) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056162730178) (lf 8855446078252865290324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 801717703512834060) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 100066497314844) (lf 8117504252211544850506) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 8265096191712208519192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 882795693293994020) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018041) (lf 7748434233061047418900) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319055) (lf 1116999922052169780) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 1117012562409111580) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1044950569250971730) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 990882084149395492) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 84122371432581) (lf 3244369) (lf 9002893906963499352106) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 1080943082922541072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 9298113875234985246772) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573144236) (lf 9002956938666584981512) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 7674566190327676371080) (lf 123158389325859) (lf 9002893914660080746552) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 9298167898639304491024) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262509879316) (lf 9298240000213807661152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641320629) (lf 8117450174931155845132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893333) (lf 783720904101576748) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136281) (lf 9298275989428408090648) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 107758515421232) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 990873288056471572) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319057) (lf 963877535123947578) (lf 1319057) (lf 1319057)) (node (lf 12027736546106338197510) (lf 7822230229749414133804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990819) (lf 8559919828922833928200) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 9002839860469435924516) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 8117513238520078680100) (lf 1204363)) (node (lf 1026919682631049378) (lf 1008922877850550356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613961) (lf 9150548925446248644652) (lf 1613961) (lf 1613961)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 3473761) (lf 936856480001851440) (lf 3020136461)) (node (lf 26941055082509) (lf 7895990169053459496976) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 8265123229802647207990) (lf 15101206735) (lf 15101206735)) (node (lf 13577380161132323209296) (lf 7231862344203410636812) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 990906273405468732) (lf 1220629)) (node (lf 31339638464533) (lf 8264916047727113371672) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 765688908842614796) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 7231862348601457147924) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 810743601377476654) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 954862082686615580) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 111057050353724) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 828753594928267302) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 8264961095818015064110) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121098345) (lf 74770817613832) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731956871) (lf 3309941) (lf 1098993765584617520) (lf 9731956871)) (node (lf 130853629149350) (lf 8264961079325340647440) (lf 130853629149350) (lf 130853629149350)) (node (lf 63228026216531) (lf 9298122896727891165262) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 8117333081340843999244) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 981891931351760920) (lf 8117513256112264724548) (lf 810731505810817156)) (node (lf 134702322458773) (lf 8264961083723387158552) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843413) (lf 828743701672427540) (lf 1843413) (lf 1843413)) (node (lf 13872528070710259417144) (lf 801722100888240148) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 270351) (lf 1116988376039227438) (lf 270351) (lf 270351)) (node (lf 516155) (lf 1008919572671741980) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 1044943972181205062) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 9002758795676143108132) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 9002956955159259398182) (lf 11208302727)) (node (lf 7046733833) (lf 7895891089861657165840) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 8264961099116549947444) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 990866690986704904) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3383707) (lf 9002920932959310135346) (lf 44533509398537)) (node (lf 63225878454323) (lf 9150539902853831098384) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 8265123247394833252438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 7453313345080875483148) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7896026202252887867526) (lf 113262784528412) (lf 9002956974950468698186) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 8043744270026546003992) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 945846088077295652) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 828743699323617300) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237135) (lf 927848737836482614) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 1135030259721961500) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1099005860212703327) (lf 1925349) (lf 1925349)) (node (lf 2105569) (lf 801730897652367396) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2885787659) (lf 3277139) (lf 97860561813552) (lf 2885787659)) (node (lf 102815948431499) (lf 6641602564839673528336) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 9298122882434240004148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 6272559594774731063308) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 107212047613968) (lf 7748569360841078079544) (lf 1204243)) (node (lf 8929061900174174208146) (lf 783709901133414424) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14295916693) (lf 666607518017028104) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028021) (lf 7674755338759085572108) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805780629) (lf 819749701120606252) (lf 10805780629) (lf 10805780629)) (node (lf 8120639513) (lf 927836086473162780) (lf 8120639513) (lf 8120639513)) (node (lf 51133398294557) (lf 115455096930352) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 7453367392674450538516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 1080971125435793466) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 9297969755648862617644) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 6567707497755597504520) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 990882084149493796) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155655) (lf 3473689) (lf 7748515306650433257508) (lf 155655)) (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 9150422824656682041388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 8117233999950018412552) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3408215) (lf 882806686598234160) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 7895981161854204739600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 9150666023434607001652) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 7674512144379207122956) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 878300893047848976) (lf 8560280143281303289912) (lf 5570453523)) (node (lf 31339638579221) (lf 981868287690506264) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482325) (lf 882780300131205128) (lf 16443482325) (lf 16443482325)) (node (lf 139104664461493) (lf 8117504218126684389388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416458905) (lf 927848737165393964) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 1080958476085461020) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057749) (lf 909824987639660594) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599029) (lf 9002893894868871446548) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 765703200144965670) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 1008923975214694486) (lf 3691372583) (lf 3691372583)) (node (lf 1908873) (lf 9150666019036560490540) (lf 1908873) (lf 1908873)) (node (lf 16577798375) (lf 747672308155727880) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 3309923) (lf 936857579513495600) (lf 774698310208405636)) (node (lf 11611185293) (lf 6862999522521609830416) (lf 11611185293) (lf 11611185293)) (node (lf 132505178595473) (lf 8265096210403906191418) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161131920359472) (lf 8560027917512914272268) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 46732801155093) (lf 774708756306296856) (lf 8560181070686570725444) (lf 46732801155093)) (node (lf 64325524299797) (lf 8264925054926368129048) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650899) (lf 882782499154460684) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 9002749779680795328532) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 878304193596047406) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126002723126591642) (lf 837769590141796380) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295962) (lf 891820484734795844) (lf 138553499295962) (lf 138553499295962)) (node (lf 909375) (lf 9003056024455457079316) (lf 909375) (lf 909375)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 1098969576328626214) (lf 13221601413)) (node (lf 3825606695) (lf 1117024662070427760) (lf 3825606695) (lf 3825606695)) (node (lf 5436432397) (lf 9150512897748741242926) (lf 5436432397) (lf 5436432397)) (node (lf 16712081641) (lf 1098953083654111240) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222791) (lf 3506553) (lf 9002839868166017318962) (lf 11745222791)) (node (lf 62125695688749) (lf 7896044212248988041232) (lf 62125695688749) (lf 62125695688749)) (node (lf 102158438020455122562727954) (lf 9150666037728258162766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 76969840869388) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813060) (lf 1134996726496591896) (lf 9003056050843736145988) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 8855274908481676066840) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2040033) (lf 936830092729516052) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 945837291111579668) (lf 16712130745) (lf 16712130745))) (node (node (lf 188431) (lf 837768497676632116) (lf 188431) (lf 188431)) (node (lf 2097336) (lf 1135023662652096540) (lf 2097336) (lf 2097336)) (node (lf 106390194929471084095471648) (lf 1044946171204460618) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 801730896981262372) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 936842186350526506) (lf 13356032135)) (node (lf 10920724719606016802824) (lf 774698303697944592) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 43435743043599) (lf 9150422829054728552500) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517093) (lf 7748515291257270468616) (lf 16980517093) (lf 16980517093))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 9003056040948131495986) (lf 82209907429036952849055752)) (node (lf 102816619602099) (lf 9150548910053085855760) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 9150593984532266614870) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 990868890009960460) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84626873552489231146975240) (lf 123158389325852) (lf 8560280156475442823248) (lf 84626873552489231146975240)) (node (lf 1107986125593821334) (lf 8265123213309972791320) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 990883183862710310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 7748461254658811691028) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214830097) (lf 1008913531129298998) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 7600842279266732589100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 630578717843881992) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8560090981101837107236) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 7674755351953225105444) (lf 1204357)) (node (lf 3557138469) (lf 1080977173353726030) (lf 3557138469) (lf 3557138469)) (node (lf 14027382921) (lf 8855364991469339918380) (lf 14027382921) (lf 14027382921)) (node (lf 2007269) (lf 6272631650169745866760) (lf 2007269) (lf 2007269))) (node (node (lf 13624369291) (lf 3440987) (lf 108856349261872) (lf 13624369291)) (node (lf 26941055131685) (lf 9150359758868735950864) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412305) (lf 8264979114614571089974) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 927848735286345744) (lf 1044942872669356092) (lf 14161191059)) (node (lf 64325524299827) (lf 1134990677302804504) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443416725) (lf 945830694914506760) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040563618382004) (lf 9002956940865608237068) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3959660571) (lf 981891932693938220) (lf 3959660571) (lf 3959660571)) (node (lf 1116994424628740248) (lf 819750793317302300) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725987057693) (lf 891813887665029176) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 7748542319452104507412) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 936839987327270950) (lf 4630585349)) (node (lf 100617059360903) (lf 1135024766928781398) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181295691) (lf 7822230230848925761582) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 7674593206973476683784) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3441009) (lf 1044946171204288560) (lf 1171471)) (node (lf 61026049810447) (lf 8264952072126085890064) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353681) (lf 9298167921729048674362) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 747674507984289804) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980840616371454885892) (lf 878300893584719896) (lf 8117477227315245695044) (lf 83418980840616371454885892)) (node (lf 134702591025331) (lf 7600869289869380583448) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101255893) (lf 936825694683004940) (lf 15101255893) (lf 15101255893)) (node (lf 16577650871) (lf 7231871355800711905300) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 963865988708352046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 1008906378532012060) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 990899676537126980) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 6789149506826970382372) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 8117450189224807006246) (lf 7231862348606289805445)) (node (lf 7046897703) (lf 6346364587667236257808) (lf 7046897703) (lf 7046897703)) (node (lf 6241787973) (lf 8855401021365870575662) (lf 6241787973) (lf 6241787973)) (node (lf 1958123) (lf 828737102253850632) (lf 1958123) (lf 1958123))) (node (node (lf 9346855575561) (lf 3375485) (lf 990889780730888242) (lf 9346855575561)) (node (lf 3288702993) (lf 7896134284241535614992) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 9150548947436481200212) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 990868890009862156) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 107214061027356) (lf 8560280150977884684358) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 7896134288639582126104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 1098959680724262932) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 801722101559345172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614215221262) (lf 981891933230809140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 1117010363385823260) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 1044949469739343952) (lf 15101206689) (lf 15101206689)) (node (lf 17249050849) (lf 909817289648767012) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 1044928579018129450) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 954842291477118992) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405666967755) (lf 8265096207105371308084) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554573144292) (lf 8117504215927661133832) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 114908697043081) (lf 107214463729699) (lf 7674728341350577111096) (lf 114908697043081)) (node (lf 133602810945683) (lf 9150566924451595370512) (lf 133602810945683) (lf 133602810945683)) (node (lf 51132995510293) (lf 9298167939321234718810) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187076642734132) (lf 7453367388276404027404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10330428900450345598984) (lf 136352529055772) (lf 9003056058540317540434) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 9150593950447406153752) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 945849386612178986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 909808493555843092) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830161) (lf 1135014320695902262) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 8855220876281263800364) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 7453115184498247565320) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 7674674287159932289060) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 7748569349845961801764) (lf 1204359)) (node (lf 99517413499013) (lf 963886881576763476) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712325) (lf 9150539918246993887276) (lf 1712325) (lf 1712325)) (node (lf 16443547813) (lf 738665109706276872) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3375457) (lf 127550328635440) (lf 24740957921293)) (node (lf 24741897609229) (lf 6862972500923845558288) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 8265096208204882935862) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 6567779557548658819084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 945866977925742652) (lf 14161240211)) (node (lf 33538930286629) (lf 6862963498122637312024) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 666609717040283660) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 6567779561946705330196) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1116987276527599660) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1008901980485435420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 1044936275599810616) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 7748569341049868779540) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1098969576328527910) (lf 4630683653)) (node (lf 1035927981531652258) (lf 1117012567442522202) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 9150395804158429397038) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 765686707470549000) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301723143) (lf 3539313) (lf 1044949469739221040) (lf 5301723143)) (node (lf 131403384971431) (lf 6863008529720864587792) (lf 131403384971431) (lf 131403384971431)) (node (lf 63227757764691) (lf 8043744299713359953998) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986913395) (lf 8560036924712169029644) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190661) (lf 954870333587488792) (lf 8117504248913009967172) (lf 99516071190661)) (node (lf 101716973625493) (lf 9150395792063801491480) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040023) (lf 1098955282677751820) (lf 2040023) (lf 2040023)) (node (lf 113643749955258445950943288) (lf 9002758786880050085908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736230924) (lf 1008913530592428078) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810925) (lf 1008908577555300380) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843423) (lf 936857580520210502) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 7674593222366639472676) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 8560199068592405823526) (lf 4765048839)) (node (lf 7046832165) (lf 6862873421732043227152) (lf 7046832165) (lf 7046832165)) (node (lf 1495245659191197764) (lf 9298167915131978907694) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040943819) (lf 8117396129536604045320) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3506557) (lf 9002893911361545863218) (lf 26939175837705)) (node (lf 1466419) (lf 7896161305839299887120) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 9150593983432754987092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 8117369110137863028748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 107214597963804) (lf 8560226109981379395658) (lf 12282159251)) (node (lf 101717107957927) (lf 8855392002071987912728) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 891802892548751396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 8117369114535909539860) (lf 16712016057) (lf 16712016057))) (node (node (lf 1826977) (lf 1135006073083625524) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1135026961187029020) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1098993765584724050) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 1044925280483147812) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9731907717) (lf 3162451) (lf 8117504234619358806058) (lf 9731907717)) (node (lf 102816082665643) (lf 1116971880478375952) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717199) (lf 8043744285419708792884) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554170441900) (lf 8560280116893024223240) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 936836693155233932) (lf 123156241842243) (lf 8117459206319666413624) (lf 936836693155233932)) (node (lf 6863008549520194945170) (lf 9150666003643397701648) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832804051) (lf 9298276029010826690656) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 8560172032700990390284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 783720896249823260) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057755) (lf 111057050353712) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1044916484390223892) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100813457) (lf 981891933633462330) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 8264952087519248678956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1597603) (lf 6051198663690790535176) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 882795691481989156) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 9002956954059747770404) (lf 1335435)) (node (lf 1026915284114751620) (lf 1080980471888609364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637979273) (lf 8265123224305089069100) (lf 15637979273) (lf 15637979273)) (node (lf 7047274567) (lf 8117306057544056471560) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743115) (lf 3490145) (lf 945863679390810160) (lf 95117487743115)) (node (lf 33538393350157) (lf 8264925050528321617936) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948559) (lf 9150593966940080570422) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323209264) (lf 7453223273088327909388) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 15944596496403) (lf 1134996725959720976) (lf 1098992666072973372) (lf 15944596496403)) (node (lf 64325255864357) (lf 8855211858086892765208) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 76972189679628) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 7674584206371291693076) (lf 16712130803) (lf 16712130803))) (node (node (lf 981886983751221386) (lf 878300895061114926) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816283967642) (lf 963869282075574300) (lf 102816283967642) (lf 102816283967642)) (node (lf 139103053766869) (lf 114355585286204) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007711) (lf 8560235087493820203028) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 3288653861) (lf 1117015863829921888) (lf 3288653861) (lf 3288653861)) (node (lf 1053955576127045770) (lf 8855256906177794457646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175145191) (lf 882780298319101960) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745239183) (lf 3252619) (lf 1044956066809086000) (lf 11745239183)) (node (lf 130853629149326) (lf 8855256889685120040976) (lf 130853629149326) (lf 130853629149326)) (node (lf 50033618214931) (lf 8265123242996786741326) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 8560054939110678544396) (lf 7986896979) (lf 7986896979))) (node (node (lf 954846693886673028) (lf 1008895936929988632) (lf 8560235113882099269700) (lf 954846693886673028)) (node (lf 828761849185206420) (lf 8855256894083166552088) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950549) (lf 81368088805396) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710125199416) (lf 81367887380500) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 778273) (lf 1116999921649516590) (lf 778273) (lf 778273)) (node (lf 516151) (lf 981901273039798300) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 1098987168514957382) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 765702099828031524) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8560280133385698639910) (lf 13355786375)) (node (lf 3825606665) (lf 8264825971336519286800) (lf 3825606665) (lf 3825606665)) (node (lf 44535523139655) (lf 8855256909476329340980) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 1044909887320457224) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907356971112272592904) (lf 3408255) (lf 8117504239017405317170) (lf 82209907356971112272592904)) (node (lf 32439284424723) (lf 9298113855443775946768) (lf 32439284424723) (lf 32439284424723)) (node (lf 1744981) (lf 8855419057754612645974) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 7674674273965792755724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1253401) (lf 116561319460892) (lf 8560280153176907939914) (lf 1253401)) (node (lf 828762948696850582) (lf 8265105198911463276568) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139083) (lf 990882084351082532) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826959) (lf 954870335600754742) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 1117024657037197340) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 5460866824533992112136) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 7231925407792333471780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033517067) (lf 3293523) (lf 936846584397054000) (lf 5033517067)) (node (lf 129205167038635) (lf 6715389541134645952528) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 8265123228703135580212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 666609713886167052) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 774708755769425936) (lf 8117504242315940200504) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 810731499300290584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 738665112055087112) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 7748542315054057996300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101715094446217) (lf 878301994438541356) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 954857684640038940) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 120952655151152) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 7674728321559367811092) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 7822239236948668891180) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 1044925280483246116) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p31631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e42b4456d8b7215b22e8c5b70ba1493e1ed9282a087184c821522f841248ba2fbc5f7249d47de30b91f6a43f081490f51c18416470228bc04b0a2d4a9601e923f02794a8e34586b298e7049463952a181f2018411c529f82d64a7644d8805918a201294dc235047618bc15f52998576031c05f807aa52f00dc1f35295a42e0f9a411c8c5104520ee462883aa52707c407c5291846a08dc00585db04414a3e375905d87ce215445e4f319e624172946c50902814a2e0f983ca8ffb1ff445e52898c220fa2943c6610cce17e2942c19b23250ae63dd82b903c14a0e0338635080d4a06105876d0ece0bfa93fc0c70186009a1f3c3d107cd49f600985e1015949ee2f4801b047149e60aa8362a09b3d2484a81a51d9d13661ef84d89e6349e479884f3209949e627584e71e5d49de102803f247a176c0565275840a18ac8f9800b047549ce0c781b0a27f13ac89e488789e613ac89f45578f8e16cc2ab84b51116223446e88d3112e221c2e281bb0a4149c63e3858924ca07a445181b11027213c409455783261d9425a8556a4df07c40c5526d8eda0e82791cf23200e3c7427290088b9316bc2e4526b8d0e1a142fc526982aa0d7a933c89b1187231446152658b5e07a42c485c4a4c3397c6fa81a51c11377e9309265035206ac6ef52659c0e06946f952638c561922930ce011bd6069c72e525f80ba00f403d52158c32485292ec83110a1496e7d2914509d245b292cc3d1006e04b490b83e689b31b5426c4bd597722f545ed8a7717be16c43b28193240a225c46e888b0ab1417679b905d09d2414a85ed0a51e9613a485e44d98232136292bc94500da247292ac5930b0a2f6a929c09914c549461ee865f0bf1410e02282a701593ad67998eb5034a410a5b7cb6f00da2bca927c5e9003608ea926c03f00ba01ea925c53909a920a642688289bf338b46fc81a51bc5492602683e8a48f043c26d52458026006c03d5243a47648f2920c03d027e48fe00b807aa47b017411d523b8c6618bc3dd42e384060b8a91cc3df021e136280ec76d07453c8e80e8f2109c23c8a80ec4ef09d240721e4c7d1079148de1ef84d8a25344a4899845f227548d6103862b046d21660f983c890572164415523381620aca918c76d074948be32f8091051148b63df86e30f0148ae15e82758d261a3c2fc407d840201f413a52298bfe0f9a913c45308a2111c8975225a44a38ec06c8ec4a44b036c06e8de8a447098c1248eb6a443080403f827490ab225442a521f8c320134110521d8c2e1c323fec8950ff9486e022821a8447011411152198a0e1c3a90bc8570fff21343ff5215809a02b28c0c6352301484e09481b0a42318243158768a41f1f748e1520d8fba482e0fc83caa41302fc07b52078fa20f2a902c5af0f9212642e3520383ea0f2a8fbc205067a47da900c825103947fe3b487cb0f7547f60fb91e28e8b1d143a987ba84e701fc13951fb84f209ec2204831919620c28fcc205066e47de0248220a3eb046426e4353877e0d4a8f9c60d0159018e1ed80630196101a8f8c357230147be02280aca3db237441551eb8b5e171c0d791e99132479e469880c8ed31da43b385f8a3cb07d48f1c0bf01f1087e7e8902f04863902056c205043d02a6054800d015908e61038238a3c3021c21f5181840e46028efc7d7070a0f328eec60b0e9e19228edc1c301c547661ed81f501f2018c060840681f707d407d51d7832215628eac67f05961a928e9c67f044e0aca23fc5bd019611fa8e8c0870881473e3b784cd0ad5473630486530ce5227e450889ea39707d407c51c9877e089c33f82b3038e0d528e3c76503260e5a8e2c5b90eee1eea8e1c1f90799470636a811905f546fe05f91bd83ea03ca8ddc6c50bf21c8438851b9862a13cc081812ea36f188c02b83f6a36b1db43dd51b382d646c644288dd100146be3f08850a35b07f4192829504291f963f288bb0dd905ee397815b06c505ce0bd817303c146ae35686a90f7546a6369877705f9469e2758105025d469630283290429468e0f481cf0b8a205446e8896903f04bc40f87fb91561fea8d0c14d0e32467e0b7873d233b202445088c6a337143c0a051998d160b028cbc3bf02961c6c1aa91958e7a20dc46e88c0a3271dac2b541478c1a08720a0c147001e05028c8c0850145463e1ee865f012210fa8c6c7750741462e085810903c111fe34a847ea31316f434a8482a2f3082c19a917890cb16f423f4861912a218242cc8dd115920ce46588648fc31f8442c4005800a000c18788328a2f0f6428b48259196209243ec7e510f9216e30f83f490670e4c35e82e48fc71f8c42d45178c2a145c1f44827906622fc4135187840a088a8c2c1ed0b5e125403685c701ce1fce44e867991661fca33ac6790bba19d20a9c15902ae009a0a8c15302a2009a8c1c6090d654606033823a919f210c46e88cea2ff19fc24987c90b6207bc2e3917d913a1fa63f488b10d451c5613c82be8e1f1c542ef870ea2f3043436582faa18f1ec43d783db07ba120a182c2070bce0bcc11e430386060c148bc43099daa3a6c1898eea860b0c24800830521a50c0e863831b06060c5c7f4430986120c7c7ee517b9f960c4c83e5179a2f2431e863830f064a3f6a863cff50616431a8bccfeb218a0c4c875517780c201940f05175808e0fa28b9c0430289) (ReplayFast.packedGroup 6 0x2234436534182de4c1e98380e4a67f172499ed29d02e14cee98a9204a6733b3c76484491d954cde39387baa66b10b4341846aa6671dc41d193318d9e1eea997c7db07954cb603680e6a30f01248c3532b83de4ca69068c82a64f4c9c22a844d21354c9e850844b21594c8e3ba83a4a63f19fc8be52ed816219fc45b49d3a41a4c7c5d28c830b1a2acc04c81e70fb60f2c1e381d503ae07cc59b838f264630dc345919904620d743dd89d3059e2fec976932598ce461497ac66b191546160f3931b13ab0ecc97a49d393aa274c8c287c319161d9c943532380da0b2407393218cf222742e1531f974a320c2c68ab30132321c25882d50f92476c8c28c8b26322cda98ecbfb25da319a985c2a50151476e2c69205113a22c433c889923ce1f2404c91db05a60b345fd8c3701961a549768c6707664c2a8edc1e723b6038c35183bb076602bc058867b17f6319c9768c36a637163c3e183f6a6331f44945531784ee1eac3d783a503b64bb298ac89d116219e444b91ed05aa02c433f91d5116609440725313a5da1ed41d2530b8b1e1d7c98543998ebe0e62988c65505094c3e3ed86b2a61b172494e816ea6171f249569204a6130aec160868f05114c1e40287f0a60b063c0d991e71132170a981c82110ad4c063f985c8a5ff1d94216855888db02e423652fd8eee15ba97dc6690bf10286050809f004d4be62b7856d099616aa97bc71d029e148a97ac18f0b1e07a444c91e7013206ca979c04301494bc605e80f8a5df02fc976c277057d4bae407880502d54ba63c1881390262362973c0c101f14b960c98558a5c705541b252e187fa17e296fc05d0471105620a80f8a5bb4ab41fb51dba3b606ca96dc62b04714b660a6816ea5774aec0b452d78c26087296ac67d08d54b4e20980f8a5a302cc33e80e504ba1a9295cd2b90d454b3e0ce87770ad91e5e1fd847c8d4f04940d846a18d4e1e5c35052cd817e0afa965c03f04414b268f481b2905f227c41752c7817e4ad2962c18f03654b0e85084511d9d4b0601d92bf810e02aa95ec1b323d20fda95dd1e710054ae62e492b7913e22d295ac68b057d4ace34a82be85671a0c15947f781ca1fdc35252b190fa214a957c44b20094ab63c192ab91762262954c7f301c94a6e1288fd69053215440c481b9052206a947c8a5112d4a263f38896a497101c214400980122062921c6090c9148ce0e788a8916f038c35187f78fee22da914c6890901484605191fb802a01ea8f5c603251d475e3049262a3a71d7442d51c9816603928dcc6890d6546b63e191a58b1e4a128d1c4e71e81465e34582bca2ff212c45148e782321b5417e48e587be492a471c5af234523862ba917e91bb081c94d45578e32155a469c207248523460f491ea919b0b2c8e445c58f8e1712465c2cb23a523161ba9196917f00bc91443e987ba0fa2459c3c124652286103921084e71934139489587ba47ea42dc5b123ad213e1e9885a909b00d48d245c78c0a46b2262c037237110d61ea843487ef16bc2e343f187a60fc21aac3d307ed0d461df835485670f04159434f877e0d42172c3bf069d0ac61e082b0842b07f410a420384060b921ebc3d709890fce1e983f287eb0f4c1fa43f987a60fe2260c3d7098113261eb84c889870f5c26145558b6215522acc5b10ab111ae2da846a8aa716c42a94817909e205a425c84f1095210642788408fef213c3fb41cf9142073a408c8a110211fd645087f4901322844044821909a20823f5c84d0fd520d6426883480132254004487f912a21fa458c8b3116121be459886e905b22cc4164883918a220a444c8c5111122ee46988d0911b234c446486991a621a2422c8d31089229646e88a48fcf23743f3488b91ba222a442c8dd110921ae46e886a90872374421483791ba20da455c8ab1175224e45f889290eb22fc43a4873919a21ca2ecc8cb0bb11f7e46587de90ef232c43b47a991c61ea246fc8e70f51236e46f87a8915323943d448a791c21ea2452c8db0f51176645285d8903722a42ec4819914e17620e7c819039d205e40d81ce902b205c0e747e7902a073a004c7e700111f7e3ef8008901b07a42d785c71132234c406818f036223443af8781112e23744218315072d144e025851325050e6e1de839a872f0ef41cb4399877a0e62290c5b30a41148e2d9852288db16d423644c787ae131a942c5af0b8917062d785c08b8716bc2e1525187b24a222dcc5b92509464e2dc9192a47b081c91e517587b245d2924c3d92491491e1049250a4430f7c9234859871221628f8c63523e1088e1028222a437081490d520583de4812904c64d244147d60fa9208a3c31b548fa51d187ba47428d4c20b2351471e1de91c6828f08140a351cf87ba47828dbc3d3236d16f62dc91ce84430814110421b840a086a10ec2050439120e2de848285070824141428784120a1a142c20905094a9e1ee91748acf16e42b3528387b20fa221ec3dd087910ee1ee843a88fb16f423e447b8b7a11ea240c5bd090113561ef84d48477081c11d4237840e08da11ec20704790a26104828885ef082c17b42fb84160bea26ec3df09b9135e1ef84d6846b081c11a452d8b7614b217fc20b05fd0be610582f885fb082c17e428b84120a2a203c3db080d10fe1ee843e88830f7422044db87be136a2b7c5b90add15ae2dc856a8ad3)) (q (ReplayFast.packedGroup 6 0x2c0a152198f224862a07c5ed0e195036364810f0a0648daa05c2f905ee179c00b823ca81348dc0079282a80f21f442f54058b6a02e40e754038ca64742a00c01501494ffe97a8214a7fb187c1f853fb8ab647429fcc6c90e154fde08c86d505fd4fd6329866e8dd704b43fe86ea84470a9c11153f38b9616aa9f8c60b0e214fbe30893e8a7db187c1aac05306a94fae30a850b27d3010494153e78d9248829f2c03f0c2e0882914c05d04691a8e33f86a2894f129c91453e3877a1d7c45253e18412081c15e5331896a10b42bd915a8da71b4c99853df8e360b641b7834e8f071d7c3c151039eca440c1948fee8e2b009c93f871491c30b3447053dd8132079c0d953db8fb207dc25785d0a7b31bdc3828274a5c310dc97053d78e32053429153d583e60f129e9c719029a1f1c0f6816b1002201440488851136231c29185c90e7a0fac242863908514f460ce87770ad54dbe3e1936ea79f02ec05e802680eb01d40388026a79b063c3af8396a65307e499453cb8e5a0d9a9e4c575085a121c8aa530383de123c98153a98e3a053c1a8539383ea02fc9c993a9057d4f1e2c781b2a78b053438c8520908f20ec42353c385ae1b641a35393a7260a949da53c183ea0f129dfc2591fad4ef630383e6a5574aac3c253bb84c64c32974c3b325d14ee632a8288a76f4edc9dc8ff304aa422a9dcc26304ba3f229dbce3b1cb2095c70a53b19136227446188b127621cf29dac1f5265e4ece9a18674a7631e8434e53af8b924eb69d188419082228a9d5c37f07894ea63d783caa74f021405552c9a5924a129d2c37527314e8e1ba814b0e360d429d0c15b0a592c3e2bb8b0ea73f0ecc96e539d83da05ba9cdc7190e714e660a5932a8227045c08981e0a72f05349954bd78b1616342ba8bd6a72b162c2c68b0e978f162c2c68585178d4e4e8df842323e94cae3e3930d83da4c328c1c00b002a02aa56ad18315e6121c56a5183892a122c6614cf381921a2499547758f561dc43ba91830bf1331e9c98cf315ee123c6635393a72612642488cc2a7272bcc2468ad4a7231a540658480a6cb3f2c763829720c9461e0a7936486630cc48c3538f810a4e3632a8286a5cb1d94972538ba7162bcc2498af6a717125424b8cf2a7131b2c3885387859e025c74a53838132079c24a9382a677079c24c87c90b124cea9c2c0b303ce123c9c1d31b27031fcc07151db8f9207bc8ed537f829e1c740e7883f06a508be063822f05814c060f7930101c94df601d80a2a51316bc0a692890b9103560c783bd03ce03540d680d101ae2054402816681ab203c40588050fce03540b3537b8c1e1c329b3c69526cd4de620684828d470b34351537782de202441f5375a6ae06c29b9c58b0b2e2f6a8d4c7b323520d8a9b8c86f11394c7e166931e91bf053c46f536fa50a4aac3c048df8b660ef438e82d906a6210446f4c47816602c4623536d89ba146296ec7c325b94dae160822f071d4da61ef83dd0ad14d9e06582c0a6cb1c741a9536388fe48bc9595361802e04f29afd35502dd1ba637481291f494d763d587af26b715b49acc1db10c9204e40981b2a6af204442452e9831e1d7c97481b2a6ab201440a5353830605028c8c04323214d464098780901b163c406534f85aa4d3603692a8a67b0ef442187e7072e052416b8362a65b076c2b652b381964aca994c7dd0ba14c7604882869917011c9284c87a5564a12559c1db01f12256994889515664d142498c86990707a4092933d24c92ace5598895191607e424a8c829917322c9978c869917125c44a4c67817603da61bc19d0745274e2ee85ed0e2122564e993431129274e44a89d3174b4d1433a49d3974a322c98e889513a60ecc633934518e630da5fdc0af0fcd274e5d289d319150bc613e82f093a74c749968597112a483490189d319061ef43d5809307ee22648f382a5036606340c78bfaa63b4cb444a920d268a320c98e8c86a65b07a499449d3912a274c8fa9345186f30dc1658c86a6570ffc24053259ce238741228e2ea62f04940d75313911a2262981c0b301c54bd698183e6a3b719f405988b697f70e946334b3780d610a244acab3174a225459b8bfb059e2e945598bfb012e274c8ed4b37990e48346418b37059230dc6399324966f4cac9068c830fb60f2c0f98b3725ea227433c931301264cb297ad31b25e94c4e4e9934ca5df01241104895974a2acc4e9889517f6025c16991db81523b3244ac2d5112931ce98b8277079607440ea931298db07541e54895974a4bbc61b920d19061f2499589d3269e024c2c69205216a227433c80e3015e070c05988d118da11fc8ed869519160afc98c8895166e167c639534f93a62e949a6c0991d994bbe9068c830f924cac4e982cd25de024c97652ef859a424c3e48ecd263e06ac90249d393a612b49775349910a225c2e442f185e2009a9a2c7db24054bbe4e984ab19064d249a28c8725de0b445fd52ef990e320c9a292ef17494d2e08e816aa5df1f244e993431916162c1fb8897108607d41e587af059630dc05f92ef057e319c1348399831e0e629a2cc83268a4d260f48ba4a68b321c9a28c82a68f06540f0534593a62e9498ec7c90b1a0fdc44c889d117622c40fa93430796322c3d786a30f3a19f433f878318da30dc1d983bb01824c721ccc3b307314d0e0fa920690db) (ReplayFast.packedGroup 6 0xca47f355438f86161c942554188923bc2a9fd1b102dd54f639a932aaa771234a91c1ed2a4554e608e8518aa6f0b9c80e4e719ce2098c12b8e1caa6b052ca5252c583d20ebc96255338ada159c0cb92369ce3406412a8e70aa631f1c9d7c1ed275d54be3e485c8aa5b052c0b5552b8f921702a94d49b1e49549e79d828f1e4d1a763e2869c82bb462c0ae55258e360dd439e55238f9253242e4552181821284949551f87f61a5a9aad35502d554760a587c92619546e3e3944f82de467439c519585b22a023f9c7f301bd1e168ca93a883730834a278e0b062239320dbc7af240506d60da81b9036d06ee40888d70f0905c69068c2282db05c40dd816caa3307040d8551797f20b3c55854eb954253ac54682c917dd20363e1880caa2b493c03182ba98d731ac558848f1901328613082471f752cfe59f889518be0dd459a4b3f99420dec1b78b3e994332841b68b72aa27019411d550faa1e544672c824b1c55543e1318249207d543612f82471c19542e04380a695430b445505509896a4d22a83c06704715416706824b1c410d6e032835aa9fb1b9c56d853d29f9540e1678adaaa03513c71154ff95a653f62438af0a9f7049ca3354f9829a052c64d4b0f8e362c3a550c2cf05862a82a7bc1ed0e36052c3e385c91136201441d88c3294a05ac18a8738a9eb0b64a5254f39f0a527c7d354f18f7e1b8c39c52338e36052c91954ef8f8e07b42e454ed85aa2a12a75c2cb05aa29eaa74c2cb1621539e0a5930c86b70d6c11d54e5816a22e2a71c2d5149d538694f85c8a9bf0b5454751b3982a14c460d4523a366148aa6ec5471845536e8c5813ca9b3077407954d783ea0f32947c765251d535609193d2a9a7049c5bf54d18e361cf2a67c89b0e362daaa66c48f181d418e93385c89cf7418c1248e7a8d3b1a7439e94cb918622baa64c89d11621a72a63c7af078d53160e881db01e5530e077937ca9830534986548582065212a5fc1d1079552f62ef85db06ae50e400b82fe8ffb13ac3fe422b8d8608aa38ad3e10e294dfe2d9937ea67f07b499f47758f6a1dd2944c1ed25114dae063936aa5db0b34976547d89ca51f240fc031103d2c3e3df8b0ea3b712448ed53c783d24f1a374c5950dd120361d6880ca9630b24a58493b83d224ea9c0c1ef270152ee2ff9296a80b0f04a02533581724cd297fc19325fd4a4610292908b8b16bc2e248cb8782232aa5cc7c7118951463ed83cca79b1a24a28531b87664f3245fc1e926350f461e888be84e7080413954b786e61c6c46654b5807e47ca9c7c2a5271d4f9e28193e6894f03042534cf3893e33ca42cc7d110b152ce0e881db01ed52c616188fea95f4edc12982611c4152b62ad8440a95700f40c08142a953189431387baa94f1b2c1978710a94b1c6c1a954a3810a020415f54a18f6e1ed436b926aa77f097c13293bea93f13b42798fa2a93b5274188832921c152767cd83131ea5526ea4d90e706523d62a4dc31306223e9aa4cc6d305f9525e10383db0c6a1da249dc579250924e649c893b0bf152562d785b319cd524e62a80b115e515f625a857d1f391a3634685f8a7030b34058849927024812a48c0850511523e0c783ab0f8e07a42bc92851136225c44c88c31086479c39f91c7062a06c2a29c7d728a552360fb84af01ed522e0f481b0a91307a40d954878f8e4e6aa42c6bd05c54d263e381ed26924f12a41c2d501c9480644288c0909b185c19c822083fb07f4426920104e550a630b8339285151f6193947ca90304340a2547f8c2a45d2a3ec1a90efa1ff292cc03707ce2144418810305c64e8c92c547b8c2e0ccc96554798bda177c33b4cf18aea33c2924c01d0279186630c9248a8ef00f491f8142a8eb20040b75301891e02cc9805473821a0bf2a38c04b24a151be32a8670a8db1b2c086833505f950be958942e84fb181c13e47fd8d761ff48d3546b83da1f1c9429469a4ce1cf2a33c14d03da1f0ca32d29f250946861be91a0a843176ca1054638c064962a30c6110a2514761c183cc816f147c28e846708ca48ca05ac0b5016e1f7a5b5c8c30e791ff63fe86ec960f2c1ca308b670b1e2daaa30c5790b062dc28f0d1e10a31517e1fb86a5a56e1a92977c61325dd1ec63d881d7079547861ef91e0a8bb184c965545b8ca610eaa2cc7c30f094ce63bb819d07494c9e99393389e8739fc7a1844b1e81515e2c5873928ab499c942545383e60e341e65451893e1202587c5af0b0e1b842e292670e712c1e5838b0f161146d63e691b4908b21141cb544fa89e0c4c18a8df6a89f37f41948e12903f0a8440f544d825e131c43b87f8a897501c2605449864a0a8410a54478ed6159aa22c6550ce5510e39585f8903f0c8c0d2881f04295106329843ea87f179411c543d8cbe1102a1dc61f00a60fd2a1cc357047550de1ab82faa7431cbc9d0427d807208520ccc27d03320e7a115c1070616080c1158214a7130cd49c45435803a02aaa19c55b244108ae418881c845307fc114822b001150c601d80aaa85f041c36184c6a85b5014454542b8ca619daa14c7510e21509e3a8870ea84b41743765423801e0074052486185521954145481990c220623f2c7e510bd50862f28676a83f20ec40a541d8bca19baa0dc60f0e1617b43375419829a4e6ca0bd19d02d5505632991cea827183c3c8870aa823))) (q (q (ReplayFast.packedGroup 6 0x14c45c04a7b836e29eaabfc7c3024656b279bcf27047e3cdaab0c58f2aae226c9424a7b8d1e29ecab04a838756035253dc68f2abe1ebc1e3868f2b6a55fcaae81ed06d21f1c2d7868f035a53acab1868906fe56fcadd8a7b14fe2a0454195bd0782052c0c780b9102956ee34781ed0f8e1634add55bf8f5e52fcadb55bdaaae29faaddd28511360b24aab8be492ef0b244bb55b9859225d2adbc6850f6a0e8c1d2820b05da0a1c010926aab6b1a3c588557f8d1e55743e3830106d21a3ca75838f0d0e1a1409181ed035a1ed499781d10b1a546494283ab1136226440291e702da05ac0e081af01ae2a04ac7958c97d355fc5f455b18f7e56c2ad9c11d035d56c60f488daa427063c1d59212ab5f4a7494255ad8b1e5462ad5c043027956a63278670ab03081c1058360a4cf499c39d48db8772236aa8cc1e5250a226c44c880523ce54640b548db8b1e1b8cac09284911b223446d46258c4a1922ad3c59526eb4c6c1d9818f26e9568e0db95a2ab4b193c339468d8d221a32ad1c68f2b431a64a75559f85da0e8aacec7bf0dc21ce2accc369241d056e0ad95992741566e00980210155566636a8366ab2f082c1ef86d50bf124a649389290bf126664cb89990bf126164c289870bf1264e4c889930bf156561748362aa0354040dc473f8e3a053c3da87b7111220ec39f4b6b8e3205340f685c9261a226c1318b6aab2707b4ab295571135564631e958aa53f07b4092929f24c94b4e20692d2ab1f0bcc1d1473f8a42461c25982d70dad1cee39f87950e75563648088ff0bf1562e38c873cab1301b4ab8468f8d161a3cac3c1ad0ce54e5e0369396a9bf537c61354afa95e097c9db54eda9da3052ac2c7c30b161702ac1c2cf05862a8a0d6c7af251606b2ac0c89b1132230c45d87390f3648b2abfc2c9150921b697f886d266955f62b781d90a5955ee0f6814b2a4155e644c809d23ce4b12643cc870f0555de27b856eaaeb052cab8557384ae08fc71955718f864c32ab7ce1f04ae39da950d56f203208fc82c4a9da5be4a820d6c1ad268a2a72919c18f246555be12b824b1f6d4766214853123b155b6131824904aa3eeaab5ca83090e2a2aab4d4170e71559e24a848b188906ee1da87bf0dc6165c0dd81b4aacb1f1c2e45321a642037aa90d29f0b8553ee0ad8366a657089c46251258ade13dc2d54f2584aa3c9254ec1ad0c861a2434585db0f6e183c30986110cce1aacab28a9d29fa02a489282cf05862a9453483bb013a3a6c11f8eaea24b02a4ab0952116225574892932b241a557a995c1e506fa1efcab388bf1ce2226c0359557265629fc0a4837f06c944961648be709160264759823f1d412a760d6868b224a2a74812c2cf05862a4a54ed1250bb606b434586430c221aacab286670c26183c81282cf058629445528aa306ee151c29b8541153e2a7454d858b29f54096167820f05862a94371902504963ef2892c1ad0c86199c309860f2249559eab384871505559e164848f17cd559696f95070851557e54582c917d951660f287bf0b1e321ca2c4b11949e0b2458851258d16558c906955f2ac215040a085ab2a4255743748c130772163c8928ffd06523dd2ab1ca7d05922f8aab0ca8f05922fc2aafd5210dc644941dc955d94ce556e1648b76a24b449412b9000aa432a441648bf2a5571f1c37192aaa9c701e4a9041ad835a2ca63d7928a835b538c0d68b1f2ab24e4c1618b28aab30b3c53054e985a253a2955c58f117e0ee495554e38f5e480c16881ad0f5e4a2ca7141ada41a06b2aa8d5592aa22e8aaacc123024a31c2aa8c1271785548e793829d1d1d534ea9194d316f1548e091812517e906b60db94eb2a4606dcaa686952a46183c30481ad29fa06dc5d895512a920df434a9555aaaa5562aabc14b100a230caab816eaab307b43e385c91136230c1678abf274a555e13194d0aaa32a346009551184e552e03693a4aa4706dca75860f0c1206b4a7e81b70cf61a54a9154fd8f5e1edc1c58758a7770da41e34bb18f5e2cfe1bf83c6835b06dca7581b72776545c9dd8695036e06b45788cc109164eec0d681b715e21a546118bb117b106b69dd869529fa06dc304860f0f5e1edcaa581ad0eb214dc2a0836929f22cfcaaac2cf2aa52cfe0f682cf15b6049c0b588051136170c2c6954e835b06dca7e86952776552c0af8b3f035a331c57b8bdf17630ed404b80a909623b920d6c1ad15a62afc24394f6835b12543e394f717620ed40d6554b83da2a346008c0f2aa202cc0a5836d29ee309c2a08c15024e01b40b588070cf2037c04c8b86a7771a549dd41ad83da172444c91e70246538499f81c101ae06b2a9dc4992a954eeea7e81b70c12183c3d7867b0f6e55643ac836905a20b5453f8a8b1506052c3e4848d277654eaa7ec1b729d6183c3049557036e1a54aac95172aaa06dcaa7954d0c26183caad9551059e083c1da8ad329fa4002aadd54d0f8e553c09183770c261824258933f00d639c2aacc1b70cf6548ea919544aaaf1ebc3db83850eb15556aa48c26aaa7121c5695551a99a2a32aa7cb87059e29d2aa6caf1059e308aa91c2d105aa548c545954b891a2a0aa91c2d105aa18f4a918a8aaa8b0b44a6f5529a3d24a12a80c26304aa54a4aa29024a93b527480d8f1f062a3f8a0dcc1b92a0155261678af6aa8f017c23e5545862a) (ReplayFast.packedGroup 6 0x407aaeac52d0a99573e0218501298d4a6e94d8e452b9e384294dd5d525363eaaaeac25d048640d2ae9ce4504b63842ae8d0bd09d613cc84f5435801e50d2ae7c25d048a389a992c6bb0dd941168228e5f1c2e09147165045a08a3ffc1288fb0a08b090c12e9044a00f401c78e84eb20191c1e38386f924d53ede99295cf04a209747db55cfa032090c82c54cb802e136aa45c03709e647aa08cc6d502314c163e486a4a56f07a49824f9d8022007c0554f839f3a139c7c151a3832215e4a454be98f6a1edc5f4434f8e360d3a7a3d1a31e8d20b695b86a085630d4441682b0a5731f2495c517da2fa170a34fd4cb0d3d573637e875881eb074c0ee80f4a21b443422784452211443688c84432219555617f8346a6e71a4c37c9554a4ab21a444c517f917e45fc1cc4cdba6e6495466d44cf832e133aae5c4cd0b55572622590f8aa3f18b4a8f55c58a0a1862831c7c720c6521a0e0d4a503820e5aae1c5df05fd2c3e0f78b0eab7f121c4875371a66a4dc41614b0f81322c3aadbc09925d1569e76f80d71ca5568e1048205055156860e883cca67b239c9d051a5a67a225a353c5950d4d21163df91a49073048c0a5837505b2063c54195350f3e211441c48cf919e0e62acac3fb0a5920f605980b1188920b6416883cab1b00ec0524caf877232baac1c1d3079522362bd888cab03122c660557d86463e6aabcc8c129e14dd60919374aac3193c337555f8e3653c2aacc1ef2ac95556327954f8cda17e2aa4c8bb0efd1fce3f983f697d71f1c5f55545a84656aa08cc11909b506ee17381bb074554a637186e715bd549e40881b4aa47004400f80a4a9731a6ca5c540180165002a8cc7b50f6e55f29bac2d926e9321e2c78c8699ef183c3374cf199e24dcc67b4cf1a6e633c2a8bd0e10616406aa6ecffb219a0c4c88f54d989f615aaa63c10f027d506619393d285cb052c17244078c5a101a267c4cf0add4eee060847c899f15b426785aa97a716342ba8bd2a63b1f24a8c52bd83a653623dcc3a3051505463da87b90f5e0542947c657087d4876365921c8107020c04081e0836f1ebc94581b6a4670b648c34151a47608f2099c1510266009a625c3e5187b0f8c0044bb185fa0d9a559c1d1156506ee0ec8362836f06dc0dd4b6b8e121e4a528c01d027d1a3e28384f729410b0e24385c28377062c161868f03762944167818a919f233c3c141bb8d1e062cac1920d03752a6e2d7928f127506ee0c582c30375236e2bc819111c506ee347818b035a1ebc0dd88db26860f1c1e5836903c607445508c4b2b6e2ec498e87b50f5e1f1c5b58a9b0e121e4c2b8957925092ec61678a9691b71a3c46d81bb03160b3c9a18a9e91b706ec34788db03164d0c62548db8d1e06ec9a188da961f163495e48db8f5e4eec0c587c7204a0ed4091870f8b1a54620ddc7af240606ec1b494c683771a3c0c5870f18962c3c0c581ad0cf60794a758689037656fc46d8a9f18ae311461e8c410f7e1d7c2da80b3077e48ca54ac58f2a524f1a46dc7c703ca0b3c5529561152906ee46d8a9f18ae30cc04b81230375236e0f288da961f2c3c5d8531d859e2a7a5d8cc4b03152c3e0f28bb1161e315c61987bf0dc6048ca0c853118992c3e5d881e50316236e3e3902511b60b3c552470f8d1e062c387931d172629a45cd8b8f172e07bc587531d95362dac62b94dd18791c3e347818b0e1e312e1678a688e1f4c74347818b035a1ebc3db81e518962a6c092870f2b7e0dfc1e6958103a656541b1926b05ae269cad389c28e1f1c3c0a0868f031606b410e90250dce549c9c7952295370b3c54d4c4b98a6312c5b5c7c716d54c7634787af2406568232cc65926392dae0f6858916d60494932929f053e22640e091e7035d540e38c814d282f505c39e468f8f5e480c34754dd8f7e5372347d5a30d1e1a2c906954ca9bb079409286e12b8949c69068918982b13449d04b6ba53e07045b54be98df21b5a347c7af24061a3a5b5c12524e12b4e2c788e28d1f531c1b4868b031629ec34795a32ab2062c34a868b2aa91a3e345818b2b4655640c586950d160da41bf95a315a629ec5f4868f0a622daa569c2cf15a52dae3e382cf15ca121c5b54be994f62fa43e381272a9e0ed42c4951897d7559438c946897d30b44a8b4a7baa8a5522347c2d12a05062e53d854b03164d1460a4685844e4ea20c5ca7b0d1e062c2a3955e83171a3c5888a7b29ba062c2a08be883171ebc1e38a7b0d1e062c0a581ed06d20e2cab1812702d6200441b888506d2305434285f50be629ec34781ad0ea214dc5f5871d230e570c29054dd8d1e3054342868714f61ebc3db83852b6a1b2c3238758982b29ec2a58c150a8229ea717ce2f04aa3eda60ad5a3163e3054ae4868f2b462fbc53d87af29ae0da41c5838517f2300411394dd0296049c0f6816b1002201441b889b06a21e54ac655c98d1e53aaae3c7910ced062e5f282c914fd04ce099818aab7307bc24785c896534ce42d24a7b965229eaac6d265170d25de2f385ed0d2d22362da92ff0eca2232342c1ad0d0a1a1cac6868f12ee56e25f5ca8705922faa53dd20d14f557160a5871b2ad156e634386850d1e06b4ac695b924d5570e25982d7294157062cf85bcab7b1ed43d78792ab77121c99a4c3785da30da8f7d1ef015a00fc07d55b586c60d840ac8238ab5b)) (q (ReplayFast.packedGroup 6 0x35526eed1d10935017e02f8ddd0c1236c26eec05f1bb9474634d8d749bbb184c6b1cd5504ae35d202fcd6300be184c2278d4f9abe095c6bf45fb8a7a3372280c5b50b6616bc29e8cb880bf11442808d6302e617ec6ee91d109ce36fc6d98029005e00dc43c87e327fa110c30985e30bc217742d68cff1a72355c6ac805f010e473c01381091a9d47462808ddd0bba184c6ae93fb088635626eec6131a3114066b1817308a214026d0cd9d27f63682280c44304ae17ec01c8dbf0bbe35dc6ee8d311a4a156c19285011fbe345c68e84f3052a44126eec5fb007236fc2ee93fb1af9376e2ad84431b8d358e6b181729baf16c42d985af199214cc66945018a0248826e4c501286536fe2738dc89ac7358c27684e708a2110c6df4d638bf6114422784431ac636fc6e4c3e7256236ca6dfc5dd0c1234d46ec8dc727f637526d9c5b10b661aec2604d638c1200e43098d609a9f00ec8e88475010e15840f080ed014934de0c095ce82e705cc6a785b10b6636fc6d9803708a2113c2218d371bb6372432993fb1bae041427484c310fa214c1f386072086358a6dfc41b083a34546ee81731a9e57a46eb8dbf10be21f4a3084df0c3209746b155e98c22592469b80472bd1592622384531b92376c32984ff295a003494156478ca652b29fec5b50b664ff2a30c5b10b6604142614dbf8b6610742058d1527da36fa960c7e127d9107e02983f282e705cc6d9804b28c234dc9608dc9083e021c6b19643854e02aa960c1731b661114960546182e636cc22992c1a8c2376a6c1c50d28e1107e0b98db32582345420f8ddd04ae360a0b9d6431ac605cc68a92c184aa360a0b9c17308a234da0b9c03d2c86358c2d6844f0886376c6e494030ca6021c8e792c10ac20294060828d01da05cc8c595ab027e0c0426f9104ac871144b218d36ac8b37741318d82ac8701242218dc9054e4afa171c6c305c559063e883c6ac7f0a8c9c6548d8f920fdaa1ed2cb0bb64b7a634c499092231a240dc201103550c637886fb0d194bee39287baa58f198c97d51a183d601b48d051fd895e523496391fd294650c28bbc6550ced3f7e048943c8fb31f6434485d103aa12027a8d17704793c7678e832906263d4278ecf1d062a3f7ab19c68b233258cc15e563d8da60be2b1dc23b06ba1eea9abc18f07324d5c9ee40c7818e08ea061c015018608ec8cc563980da06e2368c6d10d9a1eeab1bc7270f761b442965635a882463c06182beac67030c14456318d8e1b143dd554f8eda0e9a971c06d0a862d7a159c0b905654b1e96382a5291922ce3418227116546c6092816b2362148238fc7210e3e17e2943c6652a9d1d663e992870e3e1bc43ac4387870e4b8ab17c7d729ad19163208644ac5b012410d562b8f9258aa322c6450ed147561fd9390905718f43e280b123aa20ac465562b83de12642e45629803e1102b04c22706a1523605f948ca117422cb04825b049e3eaab13c6310f7549fe9f0802724fe0174160503f847e094c81f5625a13a42d42778f44ac4719fc45250bda17a451ab10d5f1214243042798f48ac0f176c2f28670a117422cb038fc8ac3f29f416a8bf8ac3b428485d84e91e91586e32d843aac3318fc3218768826315c42e2412b8262000c09556178c12179432887450c9158560ea9198a8bf1f240f4945eac27069c0d58f3eac231844337560587b65812b07c2b72bf558366758cf50b062f62b05c4f3220942be8518ed1089642ba82cc24704c241622abc5730aad4876199921caa6b0dd4a9a415b8e5e056a61bc777186d11b6341846caa0f18d4a8340b78b6a02da968c2d525a1515e3df9456a60b4c14a975609a06a09047eb5607848a40a2b02c62d0bf107de0fb85d0ac0700fcafa5601889e111484d55ef945628d425a8a1ea5434a84af7417782ee0782affcfd1220a4272afec6090ce557ee02e90f4abf3112477e55df8b02163466955d1811e15940cf53ff9752089c5c9516f9d42110c74f4fa99d220a647d450bda2de13a47d3505dabbe3a6a80fc03927fd3c86790901f1e4d3c8627384f31e413cbe78e8f2f048a3e12377c603006e13cc82e86ee9e8f57447a390bcabef3b441228eacabeb184c05655f388a6115484e55f1abe23d2c2768f40abe313c427790a4abdf3f4485b8245205d577638d863d0d39541621684b51f1d417eaee950504ba090c82f462f8c5e08da97ac0b926a9206e326881b04e545f63e4917ca5374bd494d55ed89fe1862a64c7c929920fdaaf5d3a10a9957a627c9282abcf38ec84582512051576eaed8e1eabcb0a8414a8eaaabc70e4c11555e1852a3792aefcff708963fe22dcc5b9288157767188e1f048a39daaedce1908aa3782aeccea704863adaab9c1f50791378e6f182451be955b675382511d21541681082511f714bd6ab695732a09441613e860700724bd2878c75708513eee80a82511f6939667af8f6909ce3d9a710c2591c4d38367dd8e591c4238341278e149cb3396412d82411c6539668788e589f774414132824d04b23eeaaebc017047544168828faf04a23fca882c25d048640fa87ac62f047143c61228e2a9ccf00bc8f541ff89fa531a02bc05709e613a48824057a1ea13ac878400980ae07fc03f80089c971aec35e8e4a9c07399c7018e0509ce382a733ce6709e613a473a4e679cd613ac733501f89d2) (ReplayFast.packedGroup 6 0x16d42d98dbd1baa23dc20e8db10c06139c6df8db3000221fa47bcdd510ea36f42da85b30852344c13880531b6621fea0383f290eb102c20984111a2636c46ea8873805e1b963018dbe8c6303d40b985b10b6616bc66e80410a8e33843708ce30c62337c24b934315c118c607a85b30b6205cc02085af19ba151c67086e119c61b942b8842b000a017c2428873081610446d8866b2806114431848738b6616c42da8cb7279a022c438c65308811b3657486e115cd03d607a86cc8dbb023c22045618f4606fc0e48799233d0fa63db84730a5909f61b4837502f6327207ac5330a620fa421c817301ea156c13e84f309ce35242b084511a61158602185ab2686029213ec3e902e6017c002865301ea156c1ee85ad0b5e286c22885611a6a37546d9944311020a3415388211ac23694192827c8ac3017c1ee86530b5e286c07a817308a20fa4301855b0ae210ac2d685611a621b3ca21456181ea05cc2d58db310ee22e4301877b264a0c043018dbf0a72109c0178037251a33f21f4c17300be001432980f50abe156c1ee85b50b5a16bc21f91cf003e114469a8d3110e6139c8d5866f0b3e167465a40f58a6603d2116c011004604fa0fdc00d14a103d643884df0ab607ec07a81fb02e6017c002855b10e209c432983dd045909c6289841b1baa13ac6a6422d87f614dc002805f02e616d42d885b3090a36c46d68da7084e1aec683805307e6217c43e84c9020e361410588730a5a0774312848081eb194c1ee800500be16d42d78485087e473c5058cc1001a125c1f48ad11b62109c208887301ea14b20fdc87109be157c329800500be05cc24285390a6e21d426f85610abe156c1ee87990b6616bc1fd93a127224f340ee852d0e4e1cac92385f9002207ec1058a3f11ee24fc4da89e507d20e9c37286dd118a35ac6d389f9045a46dc138881890eb001402f843f001a0fa46d883dd0b6a16b42d78a0b10e646aa438c55b0a6614c443848738c4e1c9c2fc48718a6e16d42d78cb5000a1e642428cd70a720fec5aa93a12722325c9958c4890bb16d42d7853119691b3629885330b4917ee29284f70ab652b42f684d4808316c42d985af0bf63322002c0410009126e346847b0902021c0648026886b19443298566809b194c2fc404180be05cc02084df0c3251c49f4804d09d613c402084df00be4a0c00693e91916186442e404d99fa097469c404180be05cc21a849b001a011c020804d08161b346d9885d90ba095c12e8d0090bb34646ae8d5f088e591c6ac46cd90f21f8c9fe96490cb309746ab449ba506102c28284f91b76374c9fe94071b6510d60b985fd00be16d42d885b30b5e12142b884352506102c20e853d0a1a13e42988cb919ba4e4422993d11952126c6d988790fc64ff4b248d43005651f46cd449b8b6616bc626964b1a624e3c6b7826b04ba30641538d5c886b011c020804d08a64ac468c4005886a05cc0028451089e1964221849b054e021c36686531a9e4fec6ae82571af91b3e153828d10ba357c3678da290bb0a9c329828d27f636846ae86cf864a407a366c5fd0b6a16bc2738dbf1b6600a401c88791aa221cc34d964f01491966221849b0ca617f469986cd1a62139c6df8db3005e196443c46cd8ab652b4006801d0116023c2d684f71bae135c27985291a2e07840be94c68cb321743f193fc8937126c2288d2a8937113c14685fd01260a9c6ac8d9d00720c9412e8dbf220a13cc24d400582e617f402f85ad090a114422784430c6219646e286cd0bda194432786551ada367400286cf10e2370c26f84f30f1e35143dd8527247121c66b685ed0bfa00146e186cf09be13cc6a295cf247214d42d546cf8bfa35b40028dc30d9e21c41f3885109ee1f8426c93fd0a4a36d2438c039006e356441ac3311a891b3e6b68d87231a0e4c2d985af09ee329c2998ca4800b139c6df8db3007200dc4408d591a8a20d419880051b0d1b362fe85ad0ce619dc3e6877b1b3a1b3435a86cf0da21b4c6e188751b0d1b3e345938f1aee1b3c6b646cd8ce616d4366868b0d121a1c9c789851aee0a446b646cd8cee19cc3e686390d6519662fe85ad07ba194ca0191cf0cee4afc0088029008a010c6df94430cb24fec6a746598b6616bc6e98d490b3a167c2798cca8c6316b46958d330ca619cc33b87cd0ef61e24692863110e21b343dd868b0cb2347c68e86cf8522062a366c6b50d9a1b3c6988d2110eb139c1878db30dda21fc45e46318f9a16b42d985af0d0e1eec318872b10ea12040458441295a16742cf8d3109ce332a43ac5b50b6616bc21d859d197121c61ee92470bf2347400f8205041652b468c8d211a6200e414a95e290bb34a42098cfa893734ac6e28dc31a1634dc6a24435886a349c4388da727fa217443a8d750b6a16bc34d80db093521c620988679a0e098c6ba4435886a0a9c6b1443580be219c33986770f9a1a6431c85b50b5e121405480cd093621c441992a3271e35ac03f8da9257e00ec02291d11a0d01fe2da85b100fe193421a48678b6a16c42d7864b0ca619546d48d6b00fe10d44338873015203346ee56518b6a16c42d985af19ba0fec65f54438ce619dc34487cd0ed61eec3939442ac9f033424d564d8bca19cab25c4f91a1d59262058d08abd3005c09f5433821a050a958c25d19f5017e308805ea44303746ba51d184ba)))) (q (q (q (ReplayFast.packedGroup 6 0x513a13ec7970a6609f424288750b5e0fec23e93cd090221fc51d84972686245a43fc00510fe0fa4466c6c9009921fe3b5800503b214a43c8856a8f2f137c002853707f64f34a0d476f8bc617d438546cf890a2194353c2e90d9d11d62ca93510d4d09f624287970ede137c00286d90f4616c40df81c90f3216bc24283dd0a6614e429b83fb08ea28c46768b670902046434686150c1610a4035827d289d21d6348840509011dbe00286d90f4616c43cc85af090a1b2423ac5330a7214dc1fd8b6719da4e449e693a118a233ac64e83750e7223048f68837119901361ee860f00990ba63078004832f065c013427183b611d42b74007ac5217e2002c5b50b6216cc2d78485000e0ba40028cdd197e09c4292847b08fa13363d78c6c84e3121400382e90b6a16c42d78005197e16cc66e965102e711ec23e87b700bf07742964005800e00140b9848504e2017c43a847b08fa1ed40ed856e80bf09c40038485099a11ec242800704e213349dd83df05d2017c2d786890ede13443b9c68d1476125c48b476f8b6616bc3b78ce4899b133400281730822102c6d884ed1bb637623b7c5b30b5e12149dd849715c51b363b5856e8c8311ec23e87b52659174e2b385690f6a4d62138c4cd05d205cc2da85b30b5e32e41388cc50dc214dc6614561833a4bf2138c5b50b5e0ba42d98cb9099a001c002805f02e61dac2b085d30ade09c40cb85390b5e16d45de84df16a219040928da91a82111c09f80431a4d174e2da85af05d205cc0028007099a15845de85b31972137c29c86cd16a219040928da91a82111cae78d268ac316bc2da8bbd0ed616cc65c856d03a214e42d985af0b6a32e45a881250a6e330c2e9836907911336174800700be121426685b50b6216bc2988cb51436334c50e83fb0c625464268868c899b0ba4003800500be05cc2da85b10b6616bc2428a2919ba32e45138ccb0ac21ed434684cd10ea15bc0ed847c8ac316cc2d782e919961504673854316be16d465c8007000a121443281d50ac10ba62a38533000a05cc2d885b30a920ba4670804116ba1b8467187cf179204942e9836923850ba629e800705d21b343b78da9089e37123b7c443088a36ba366c007000a017c3b942e98a9214f42998007000a017c0b982e90b3a1b34320876f0ee745d420d8d35088e371a3b7c007000a017c2428db1082211ec367c6892ac11b360b982e9000e16cc367840b0d991b3e242847b27761a2456b849719991b360028173082221d46ed8db08c83113c2738451088613cc6e28d2b1a8a573c6e1463188f62194292840503b6126c2b74501aa3211ea24dc76f0ee617e2003c5010a66001c002849b1bb223dc24d8501000a017c3188d350a624a9a318c007000a126c2298dd889371404003805f02e616b424d844f08a618c420d8653280619042938563235619bc3e887928c83021ca2094030ca60f742d685af1b5a138c6d9887711721b3450d9443054e1902366cdad09c636cc43b88b9010e146402196430c8335546cc860509c61df419293248c63106c693449b8836001c28083dd00be05cc6d784511a66194ca0191cf093614c4318449ba806194c0b98603000e1404215805f0b5a12146e985270ac6126c8d580430ce6352c27986ce8c6316b42d784e71b66286c440944310420a9c1528da31abe35c401c85c68937194c8e7940307ba16bc29284d309a24e4424d938f040e26d46b88d67055a35fa280c00707ba001402f81730b6216cc2d784850a021b3466e8a27086e10e443f8ccb0c6224fc9c88985083627943208d4b1b5e374c22884d90aca043c699938f0086009c6798d711b1616cc2d7866f2a9e32a41c98da293cb16bc2d98ccb0b262f2a4c2c00500be376422784531b624a9c69a493f8822102c6ec88f7889e36c243fc5010b6216bc2d986cd19ba10dc513800707ba001402f84850a8615045af8ce70ac207440ea85bd0d1a17e4439c3fd090115861be85b30b5e12142b0806b25ce01b457146cd890a001c994463189e218c420d8dd88a03001c0b985b50b6216cc2d78cb719721b3465d850119661b8465e87cf0ed61e4a366c5b30b5e16d42a38cb88c83139c20d8dae8c6313cc2788dae8ba71e8c0df81c90f32505a07ac0c10901001e07a800500be05cc2d985af090a18c42ad887510fe0ba400384a70c8e1b34320859b0a862b8c6738b5f25c6174a320c5b30b5e332c56b8ccf0a9219045a946cd8ab621fc323887505d2129c9c885b30b5e1b346268ae319ce1b841648ce90cd62f2c05480991a3d1b362b885b30a92167436683f10dc22d94320c06d0ba70df42b043f1838a06fc0e485b3179e2d8c0928099035e01b495d42e98b6a16cc2d78cb90a02151c2ce8cb319761b8465e4007890a05cc02f80050c62156c43f8427083621d421585b50b6610dc9c880071b5a343c6dc802f00a60fcc431882108a234c48e6938f054e36846b785c71ab9001e2428173000a18c42ad8875272210dc02f887f084e106c2af80f507ba16c42d685b30d76174c1f8886310be1fac43e8db30992137c27384eb0006001c07e81071a0e35046c2922100de057c1748641295217342a642e98416109c68385f90c920ba43ab8d65049a3632174c649046e08e42a582e92821174e6d388731a110fc62da85b307e20fcc2e9800100a636fc683487f90ea) (ReplayFast.packedGroup 6 0x296c24c8b0e8fbb20b49c98b2310262d6431e82cb0fba23de9068b548fbb4e4c591867f26862d6c3ee8b050926517a46ac3151fb121d6b03924290e71f6ca6b482da68a2d5a409c7d724051f762cb8b048fb31f5c1e547d58c5e48d435947a396b256c45aa479f893220b49024797875a07023c6c58d1609090612082431c751dce71090288d4b0b3433f87c92c561264352405780ae39623b7c5e50bda0bf4ada473786ee0df444a4701a14a3b4c22890b885c7041c17146ff8dfe4abc80746ff888e1144801415d82ba078237ec7b30a591bd637a8edb1dbe110c76e46f58dea43bc22390ec8deb1144ae446f38ede0d02367c20d1e3a435c1888f868d8f182433786498bca177432446a78bd2178432446318bd6178c32446298be2178c33746158bde178433745d3ac2639fc0d48ec68b5b01248f9451189263032280c7911dcd132e249948c898f295452b82d914a511e608284eb08ef1aec2634437886e3d6c2738f54886f13cc27490e287e318449fa41c186de0b6438d875f2af220dc42181c085d3163c0f4936e84fb074c1e642718dfe1bcc2fc41c98d261eea0e2d26b0d6501060f492c8800b16d400280410b6207142d98533196d0016002848526520712002c1c50082001436c87a30b6a06fc0e487990b66166c29985470a922eec6598b4f0dfa32ea0e2c5af0b6a01045de81c50009065e0cd8196838b16cc2d785b519721b643d181bf03921e6429885370a7232d46618b51024a0df4ab4405f90261e02020c005008209c43d787ab090a017c27d81c5086e1e2c13e405f800a01043a4805f05d21f3437a42e9800a01041f882e90f1a16aa174c27100820014242935d0c1e1e2c9fa427184e21ccc02f8041000a1e8c2d881bf03921e642d985af090a0fc466e83fb0a6218543e8870a84e3010413885b10b6616bc66e87d519c109c62998041000a16c42d7874919d9017e02087dd0b5e09c42d8848500821eb43d780050d9216cc02f8cdc84e30fc402084850f561ebc00286c904e24f442b581d105d2076c24081bf0f3216cc2d7878b07f64b4c6658ce9179632a457185932b6d0fc63ee804085d3001437b85ed04fb1f6c67b4271800a141c02080050f1a16ac2e68040838b11ec138886480bf0fec02f8480808300141f88507000a07141f8804104fa16bc23c868919aa125c56c93430b5507161f881c5008209f400285af090a11dc265850714360ba43468631086e17e4395877310e9132e1ef83dd07b6140223bc3f1008209f400285b10b5e141c66943f18b6201042d783f1038a09f42988cd287e3071424283f10ba6149432043f1838a0fc40ed84770ee61ecc293856a87e3071424283f10f6a0fec24043f18b5a00140e284cb090a21d4020827d0b5e01341f88a1a89971b242b581d907d258c21f8c1c50b5a1214265856b03b20fa43dd852b09010716020827d000a16c42d985af090a33745148a27199607141f88ce90dee1dac382868d26b610dc2fc88730b5e16cc020827d199600141f88ce90b6233740e2876b03b653621f8c0410b5e16cc5e585af0b66001402085b119ba0fc40e285971b45071613e80410b5e16cc66585b119ba00142cf8ce9179607141f8c3b9076631e4654819d0eee0e8c19783c6838b0014020827d0b5e16cc66585b119ba167c1f8868908f22f2c67485110ae2289c36c879f038a06fc3cc84850f02235c40893dd03662b8c2288447094e46e46d4862900990fc602085b30b5e09f466585b119ba167c67480050ae21b643cf879919ca125c3bf8ae311aa030446186cf07e2525437f93f487e31e8c3cc863d0e6e0da4a6b4041800a01042838533008215c413e80050db21e8c3cf85b10f3216cc664859d19a21dfc46a85490a8e230c5a98ccf03ef0df439c40418a6609f4020848503ee09f41f885b30a7a2b5a1f8c4850ba207449b4827d03aa00142d685b3092e14f450a8ccd0d121f64307963125c2219213ec3f104fa0014242879126510fc600284df07e21ccc174870b0d8a1b1c2d686a70f751bf609295992ad109f61f88733000a09f426f85ad28361a24b1886f58c1e1c2a13ec27d07e21ccc00287910b6216bc2d98cdd09be183c5e585931b461bd49e88ca9075631e442c854c8deb16bc2d984df0d9250343888d4b024a21645af4475833a1ddc1d143f187e216bc13e85b308ea2d7c2a5949488eb16cc1f885af04fa0014a4a8475179511e62d6963088eb16cc2d78a27145216c466e86d90f3e07140df87990f2e31e438086fd0dea33a4346847507660eec6548c1908f24ce23cbc5b30b5e04940af84df0db21e7c0e281bf0f320c040a0879719d20ee423a47978b6616bc5138a290b6233742d6876b28624bec3dd8c990e860db469e43f184fa0fc223cc27f0e3e47121f8c5490a8e16cc5e7859324060fc4573427d88f209f429985b10b5e14dc676427d8b5e16c413e84790a660fec0608aeb0a72137c00286d90f4616c40df81c90f3216bc5b388f7193a0dd43cb48f78db24e8408c817b06d21e5e036944e8c2b1b6430a860b085214e4035879716cd11e613e84790ee6149c23c827d0ee61c8c3d985ad000a58c40ed84df282615aa3b9c1dd0b5a12143dd83fb0a5a158c23d44798f6e09f40ee84790a5a001436483df018214cc3b9487f86d20f323b9c6890b5e0ba43b9479786fa)) (q (ReplayFast.packedGroup 6 0x514c3e488f911fa4a7c2a0891087df1a9c48e891b0c7a247448d8ddd121e23a480f89110b122464299891307de16442bd89211e9e24521f7cff307da0fbc1e783d907ba0f7c8af916b228610bc21884b70972312a2c4c911123a1f142f985e107b20f7c24685890b8245ac8a1889b09ce230c8b8873b0e1640fe1b49640a03f246c6ee890f0a7a246424685430a6223e448981ed06fa2faa7f9c3d907b60f7c8a7912709c245322c4c58911f93fa67f48a410f92291a7f4c7c50f8e28f27dac3dd142628e49e48a4483bf008400980a503bd3ade75b8a449f67123c24c8a0e9eb7255c9d089609e3b1eac1e54cd18766334275bc579147139fe6f595e11bc10ae601085ef0f6a1db414482be83bf37741ec83dd1e3a3d3c0ef920d09623b7473f80991dfa550478341df8fa2006c2f4866b1d6e077c73c8a0b265e50e4b0a41df804a006c01085ef0bd258cc144819f04764ad40ea81df03ba0f341ae82b89d6f19ac01085ef0eda3ada7a7c3dd07be511a78ec5e10bde19dc30a87db0d1631cc2f9801b0bde17a49978a0b03a207540eb936923321de4b1d4edd892a122c5064eb785123a4650a92b49507276416c8973004a004c4a4813d0296048c1b68a831e7939fe1ee895d12ce4f244b14e798fa252fc80e4e599cb2160c2c78a329cb3259c2bb89628b2b39642ca858f143939664af858712cd38ee7898e7901ae4302710c0990365377634a83db07ba032c2414ddb895a191c2144dd787b60f7434484829b8f1a2423d4dbf89524ca26dcc5910af628e26dad345268618526d6d3c9140936969068a1c9b4740743b683350f2536861ed83df029605344ef4d7f819646224efc9df2742285a6b8c385078d35be1c2872506c6074c8ef4307831e07a43e3893b1136225c44c88c31086479c8e381b1060e0c549cd4d6786fe282a6b2d18126cd358e0f987db0a3915660c985588ac7158c1928ad68ac7158c793830f1e2d158e18683271fd1136e3dd856309b5355e3c787890f75353e3078cde919f0ecc4674d499ffe092c7d844db8da2136a69bc38324d101060c7858d075e02740204ca1996e4b2a5dfc5750b1a16145df4c498b1e07a496e4b6596ca32846244d1d994e32942258c999a3a08fc64c4d1d9d6e095c7484d0b8ac61462367cf1d0d9d33ce32786510f7533a60a583752739339e64b83ca99cb176ca0e4bc98d162f22671c2b5268e4ee253dca7b29bd33863d683cc99bf09d42fc8655057d335eaa88b0b02522cd2669c64f0caa4b32668c7c30b1e233a667ca8d299a308a666c25729351bee2ee940e8de31bc437d85f89993075415f4cc5990212545584cc38f560e9265ec617067a1c4a65dc33927c932de1c493d49967133c2d34ca9858246640d695a896c719545b14ca7994e3ecc125900a994f095c11f9050994b329412b823f20ad329680a824b1f6909ee2f6827a9933092c7534c9783aa0b02628c0c1017610fa626c6bd040531265b28faf04963fca5e4c7cd0d652d9612b903e96c74ee4142808905812d7ea51927e96bb1e449fa4b5b8fb64a8a5acc14d2a7e4f5a5abc689080d2d4e32a82a529212d3e94a812a969b1cbca7d4b43a1060c447a546cf8d9e403213dc27b24552cc6a2593ec815b185c0564b23888250fc58dcfdf256610f2587c55f2c352c1611d923500c20afa570c313064a0ca47a74ad795ae0c4419190d295af3de41858f5a870f1c941c34a518296507ca9a4a3f83ce026497641b3831e0ecc0d9417ba67a05ea51dc5dd0bda1c4a518c6090d5e19ba2ddc5bb266d289e8cc8a1583aa4cba47bc399031e45fc4248485102203dc04993c691230ecc3c1486f8da60bfa416c4df0282588240fc59324251f762ef866e8f47183c33941bd885a1d940c992ff0ab222440de886f08d51bae35d81050dd51816302944881cf041440f83230baa5132070c0e1037a039a3d0c3bf0296205a3cfc575085a15661fb93130ab1070e58287dd14b61e7c5ac87d703862c6c04b82cf078e0e2c59880a9076a3b1a3c6c7d709970e2c1e341c389962d5c3d08b550f3e2d6458287dd14b6079c04c84950b1a282c1c58b310f1a19ac5ad85ab0f8622fc44e83b9212a448448b867904c6070c06f478d8f3e2d64265864716ad0e5e3cd8396899723dc2658b1b0f3e2d643eb8b050fba296c0f384990f921e34a4683c7263e0e2c5918b3118e62d0c58283ab0f9220b2265c7dd14b62c1404b84cb16461e845aa858d2701132e26588f68f431e7c2a38b5889971f7452d82d3160a025c0f384990b1a132c8ed917d11322d3433d886901961164215937908fd1e7e3ee8a5b0f462d5c3d08b1b160a48345aa82d30b1a1e7a3d1d20d0fba1e8405487a314b62c1458d809703ce2d54ab2889d0cf20b3c9818ecd093e2d324fcc2c50162038a4c2c24d04a21cf23d1c7dd14b6125447b47a18f462d6c3d0866b16ad1e863d18b5b0fa22c143ee8a5b03ce1f1431e82d5241a2d5424c83c706d21634a2f83f70f4251a23d1c8f70f462cc43ee8a5b160a28545ab932f141607541bf89f916460b244c249f996ae1f7452d8b0518e646645a1918113aa4f344fc4a15960a163c3ee8a5b05aa1e7e31e879e94171f6c1e349f9969a279624788be930b02c49c1493f8ee2567a3d1c733160a0de490687a2922f1254587482d960a063c9068b550fba) (ReplayFast.packedGroup 6 0x255c9d0895312c20dec0a6806d02de201444d85c5241a259a02fc1df08ce15c46ee85f3004a004c1ed83df03ce075c2328c7300be057c06881b505fa04f40e081cf13ba27144ed85b501660eb409183bd031e1d7c0d8880b10221f9c46b8149029a48b44f089eb0e4614b20e7c5f3004a0bf40af8ddd0bc20f6c1ef93a11ade4914386806d0bc2004c110815f004a04f42f982fd03ce06e44e589c9139a22542da80b3077a063c0a6837d26bd07060af85f30bc2004c4ec89ef1ade4914110870d2c7106d66398ddd07b60f7c90681b51426280c4f78a4501660ef40c793a11ace123c5178a490f924a220dac15f1bba06d41d981c113ba359c9228a0f00da0b5471e41c1836a063c1de920d03ce16d405981c113ce2cc46b387e7147a1fb40368491290507061d9875f091e31220dad20d18e6079c6ee89f113b627ec0598d67091e27f49a788be81a70b5495440d180be1194639846703ce15c46ee801b0bd20f741ef834b077e052c0da920d038203444f889fb0b6a02cc24788bf112e1f9c0c6819113ee15bc3d587b5079608ec64b40d182960efc0f385711bba063c1d981cf141a1f0c4718a9501a2033c0699093084638f20e7c3b3031e052c1df834b03ce006c2f485b501661e840e788d910920e64134823b0f06465c3e087c3147907060f38a13140629142da80b3031e123c3d088a3240a53bc5248a4b0716282a0dac0250be60d2c17f815f036a284c50185b5150506d60a581e70ae207044e483b902460db49758099036907060a583bf03ce15c40c783b326ea272c2da80b30fce202c9ee405f88ca31cc2338ddd00be02cc50989f1126a32dca29883f13961e5c508405f9bba205c2328c7308ce079c2b881c1107e252449889330ebe0ecc0c7924500be48346b3837f078e25044a187ad234a481202fc933031e25241d9875f03ce17cc01285e100260bf409e892f044235bc4a2870d0f7e1b8c0dc805f01ae2d0c7ec483f83ce15c42f98025196e514c17e883f02aa27ac4f789c513b61efc371875f0766026402f415583e60e0c0aa8ce106c520fe01283dd07be06340c8818f13ee276c2b7838302aa46a20e0cddd102e31cc1ee83df038206340c8818f13ee24cc2b787ab2515205e2d785b30b6a283449a8535140d070663981e71bba205c45188c9109632dca29883f029e35c44ca9453241a0ecc51681c1139627944e84a2d94822794508483f91920efc0e7883f109228b46b8ca03139227fc1b7955e945b28b44ec8a4b06de53d2516c8d926360b6444a87bf1121212e49a8949241a27944a04817877e0d2c63981e70be6006c2f085ef0bd20f6c1ef884b102e05240a7823b132a28b44998939073214b413487b7057928b665b94530a7227344fa8797145926564a48539145d264e906894088cb17842f78676857324f42b0893283af077c23380210026483423280a303ae590415c8097132649144ca8a3d12820b4c696c06d1bcd264e1c188591325265623381d7241a008400980a32c820ae493e801b0bd249144ca838b06fe1a9c11d929a932b37740eb8fb324fa025c0f38571003617a44c983850d4e3fa41fb8899113a479c33c88b1258a265473c9439253526560f389fd13e24b449c349938fa217cc012801b004217a417d823b1cf231b498442b988ce48340eb8ddd0bd217bc2f085f3132626543e881e70ae20b5494582b88bef55b412e95d885733ecc2f985e10bde17a44c38995125202cc9a6920483af282c3e883cb0d1607540eb82b923321eec1ae85f688cb19ac0108013014a11940ef4b3187b60f7c0a5814d0b13279c9d08a2888cb1f441e581d1263231cc90684670ae237741ec83db07ba0f7c2588edd01323bec6968ef11dfa3c1476687910f123c2c2b786bb09ce119416a8a0e88cb02640f380b3085a119451a8a3313ee24f43e487f32992063c9448b3088cf49c42b888fd08ce246c2c48c73121a407c6b881e90cd64e7c4904d719bba56fa2c4c46712361f6c01085ef0b120a2463692b48b13119c48d85bf003617a41ee83df0ac24cbc50581d5233250e4265ce790b4d119e47e81e91bba243c2b8867d0f9212341fb8899113e479c2c4891d0fae35c44808d93121a119c1da84cb120d119e1ef83dd0ac224540c8857108cd364e2b88d929ae31f5c6ee890f0b6a0f6c1ef8c73121a0ef480f88a90e2e35c41e5890903a61c7429689128b131f242b888fd03d23774487848d07ee227c33e85b507b60f7c2c4890d077a407c841c8a90e361c6482bc9092742244a80fc3dd07be1d6c3af8765124224543e894bf0add364e04e92c48b1315c447e8ddd121e123433e8c73120218f4168945e88cf0274a4443ef8f8e17020efc1df0b1224741f7901f1ac623e41be83db07be4e844899245241a24641ec88fd08ce0dfca6a890688cf162448e83ef203e358c47c837d07b60f7c9d08913029a483448c87c71bba243c1ee945103a24da448a8579032243dc87d8d9308ce238a80fc909203e162448e83ef1e9e23f448a920d12321f1c3ed932f2516075447c9199044a4eb449d501f9212162448e83ef241a24643ed8921265e4a2c47e81e303aa23e442291991136089441d93a28b130fbc3ed85891fe717dc63691988b131f6c6b843ef87de16244848c4b8fae35c22c4c91b07de1624a2988f88b13151c48c814b06e2))) (q (q (ReplayFast.packedGroup 6 0xac28c8571250a226c44b8889118621ac9eb93c50d7e1ce439e861f00a6041436f91a70c721fe421487e110ee17643ef8485109e11dc21980b50d0211aa43fc87f06ea255a43fc1ed0f860f641ef89210a3215c4942889b118621fc6748956924304740b5814b12ad1afe35f86db0e7121fe41d87c31eb6255c39e8251274502e605c897283ef0b9c1bf834281730f741ef80b90322063c51c8561140502e64a481ed14961f1c0fb8571250a225c4a4816303da16bc05c805f138502e61e087e7016202e449041f79292058c52581ed01a60f641ef8519023a25cc0fb8817913620140d0c37d02d5058e1ed83df029a052c40b40d381a6292c4a486d912e6141c02f89c30342231c1be816283ef1f1c0f6858d250906863e381ed07b60f741ef889f127653bc51c848526d2159c320818d03b21ecc50994050a5a053451741638f8e0f6c1ef8739290e058638d881681a7017c43f85070b7e0f741ef90d30ace034c1ef83dd0ace1f0c36c85af1ee605843d687db02c6251449e8925125a250c3ae893b07660f0433f8897114a1c6438d8c971261058e3ed83df07ba159c3e185af03da4a1444b8899117607dc1d981a102c628dc3ae877e82c707b4942889b11861eb40b194870e721c6c64b8dd78a62278264bc3db07be4e841bf81bb13e91cee1ed83df13464e844d841638f5a0da41ba81630e76269c0dd89a28e771eb41e088e3015e02e486389f1037627720fbc96f129e258c4b58f5b07821d74b1141618db23dcc1ef83dd0ace1f0c64b81ed250a226c461816112de3d6c0fb416187be0f742b386d91ee6325c3e181a1240649140b081ed250a226c402873b137e24141be806d02dd1cee1e081ed250a226c46186d9248a058447180af016202e448e890f06fa1cec6eb863d1235058608e8021002605840528dde992f1f0c64b50d38f861b642df875b0f56438c9b480d31a7e434c64bc93d124a24b449d81e9034a227433c920311f20b249c293810162038c49a8c971285434e36c875b0f8607b48694f5b87b60f7c38c871b1eb5438e3da875b0f661f0c2d783db07ba0f7c0c681d903b614b424190e30b1e24944b7894f12c225740f683c1029a1c6484550e383a21eac00d85e9079a0ce41bf823d24064cbc92291dd20bd437602f894ea1171a0ca164f7387ba0f7c69f875b0eba159c51b896328b224f243fc50710fd3db651293a113c521fe287887e9a7f0ba49b781ed124921fe3e185bf07b60f741ef887f1ede3db469f8f731eea163c72c892526d2159c0f6818d03b2076c3d9875b0f6a14b42418961016e257243fc7c30db216fc43f80d3211624944b181ed0eba434e94290c3aa922262845c7c30db207a4942889b1132230c45d877f0f361d7451b873906fa24f243fc7c307b60f741ef856126d2159c0e881d90f661eac296908b076624944b7887f12c1422e3e189ff126627d443fc719029a07b443f9568924324842338a12a0531b0c101501f8182120a7f9c3c100be26da7d9c67d0cfe3bf65068ddd136d3bee166805f125a514c4df4eb78896446a6e3c13907120cfa6c9c05f136135c62b085a49adf0a848824ce1815e11f251fc497147d325e242851c989312544684b6581324e02598c42d23a52b5e02f89a2952b27fc2b08a369507437476c844b21ad29261e0805f133d28b64e293a11399209e39283608407041c1c98203104e48224f7c05f137513262d985b10991279624a81ef2641265605988f7139637744cf48f7816202e448384671395236624c931491931abc339484ba5822142424c5710b1615d45258f4f146d20fe3668a32902f27bc9d08a2e9023121c4e547f796ca422a3e0c3bf0782268a391c57510d9119e1ed83dd08cd1b361ee83df0d99167616480e2894b1a241ee83db094914761ed83dd1b8d129624f847a88cf12849dd446587b60f7434484a308f5077e25293ba80bf4e4c02f41cf8d1647f20dcc3b311ed034e72c8eb712e503462ce8f4e80bf077c02f80d301a105565708ad681a7119c0aa896b1bba257424880d312a617cc1a5802505f6006c2f085e90026088411d82d506d606e4845902921123f242128240837325ac16a81b928a64c640e741b98bc2004c1108953004a17a44929245027a01b494d91dd0371073e4b9896b12a617cc2f0896f0d4e1c3431e86e3218505561a5801b0bd208ec51340d38696119c6ee801b0bd2034c0aa920d12ba25cc4b3848f0f8608ec8cc81cf03aa24941c49450839f01b41b894e682ab0d2c06984670ae237740aa895d12e625ac3e081ce83af1f5c1e341b583d601b4a4140d390b206d40698924836b1f447f940d388ce15c46ee87d101a60f2a068c05f03be119c2b880d1036a075c3e889571bba0dfc6b380d30799075e4ab8d6712d637744ae81d7039f124405981eb00da0b5407281cf0cf222741fb41d78f8225ca0e7c1cf12ce151c4b740d383d607e44ae896712d602cc0368fb30f92034c1fb41cf8166124433e82d50c7a1fda0dac1df00be034402f8155996e2492068c0d1036a05520e0c35d047505562f98025124a255c0f9838328a2070463982fd02a907062f085ef0ce106d606887d1124a255c0f9851c81a3119c0af80d1248a25bc0da838512ad06d62f080130442057c0128953027a01b41bb8dff1c2a0c8c72740d188ce07ac2b883db07be) (ReplayFast.packedGroup 6 0x53438c84df079e04c48318beb024217f436f94e50dd91f960f685c5113622249eb80550ef602cc81f906317d61b7e2fe87e5109d166e0a683d7016a176452489530b36273c483853d13a21f1c4ca88da8bb3167c7a7459b87ae004c012813d12a61c640a681e50bb214f44e893490f8e23bc52480b50ef6137c1e7846713961b6c098859b20c62fac090811f0b3e1aec2fe89cf0dda539446d46db86d255ca2ecc9eb090a0f6c1ee8495120e4eec408459b829a0f641ef87c703da418ca7086d92a7114be2ec88f887af0f5c05a852f060200941ec801307be04f449285190db2264c7a7893d06021f1c49d889b118623aca43452f87ae16cc28d80b50ae216842cf8925128224f40f485c50322225c02f886b125a0f049a188f90162125404c87e7266a4e041a184a5128504c61ec83df0f8e07b4ab4816b0db2201428c889b02610f5e05a87d1268614bc09188fd0b360f5a069c4850932123c069896a8b371f1c0a6837b092a15de036930c8a5f4d0c0b183010026009409e814d06f616cc1ec83df02d62014404889b118e483429785c5290e15c436c85188a5f4d0c0b1852f1fe6246415c9355031a064441f452f8fa20f5e905896682c707940f588fc816b17cc2f080b50e1a0f5c52589d90a8625240b1837b00be270c1e08531145e16cc36d86df0a5e29142cd89731472048c2bb819125ea284a36fc0b50be6178438683d71496150c36d857113b225241bd81630f8e07b4942889b100a05ac09189728db700941ec801307be04f428c416187b60f7c38c81608a5f07944b943d78a861b6c1e083d70be617842f785e911ee22444a289210f7e53c4460892f128214bc49c85b3138a22949f186de938b19fc341894308ca24d2497d5b11249224605a83d711ee17cc2f0870d125e25bc44881ed1389212e42583d0938b1efc01283d900260f7c09e8f5b0a3253c42b8945491232244497c5f30bc202d438683d711ee0ee4abf86db055649ec4cf8013004a04f409185e1044224ba4cfc53d148124be3718f371e9523de1ee83df06d223dc4a2920f148225bc3e181ed0772163c09192851132479c8d187a7152923de1b486e306f6483c4a0892507720ba43af86df8eba06ba36dc3d70a861b6c02f892d06f626fa36dc4330a860f5c371805f125a14f429889b7136207b438c945687af150c05a86df112a1b6c3df8a490be6178438683db07be24bc02f899f15a627441eb8375138a4e844e6814d11ee28b44e788db12a52b4e4978a49004a0f6400983df0a5e27342d9814d027a254c28c81e50aee166c4e589cf0322422a2bbc4650c290f5e49786df112a1efc4778a4909be27440f68531139a053447b8a2d139e15dc46d92851136227c402888911860f5a516ca4907ba0f7c2b089c912a6063c56946df87ba0f7c3af875d139215844e746db87b60f7c38c871b14590f5e2d787bf079e1c640a6948728ce4f14ac588a9273a1b7c36d83d693d714f44e849218be617842f785e907b60f7c38c871b12724e8449848eb8e6e25141bc892e81a714744ae40b58a8602d406988918a7a259a3fcc4850a3a3b7230ed345123116262988a2888c30f6c1ef87190e3616221a1c935029a281a069c0b501a614f452242b9816602c477e40d3816a034a0d7c3dd07be0ae2069c0b914821efc4a081e501720f7c1ee859701a6169c2b089fb0c2a4d14adb891881a702e4010801301a636d405240d380be26dc1ec83dd1b6a24641649326817307e49978614816b0f641ee83df0b7e034c05c80b508c20d0c2b085a70a3204740d787f9146d0d0e23080b9016a034c2c787c303d24a1444c91e7113620ec02f8343023a1e9c4ff89a711c61874505890d16ca27f21a1c58f0f8607a494288991176226c461883b0be600941ed83df112227fc471834305fe4e844fa8a0b06fa56444fe48e380be269c1bf89db11b3089c9d1487f816224523fcc58f0f8607a4942889b100a0f6c1ef837d02d6519c0a58f6c8fbf074466147a7876649ca35fc3db07be27749d08a068d030f6c1ef9056835f06442c787c303d24a1445185af00be06bc4df861d123a02c446c87a1148e359c4f541af8b1e1f0c0f4928500be06443ae889b100a1a040d786bf02960dd40b546bf8f82268c05888e3029a375a0d7c7c30b1e06440f492851132479c02f875d0d0206bc44d880507b60f7c1a593a11ace1afc0a6816901b2035c06788e307821e9c8be89ba8d7f28ac46c873a8d031f0c942889b100a1a0430e891b1416359c1b4952d12111a063e19285113e16bc1ed83df0c3a24141e0867f210518760fa87c3250a226c40283db07be480c3d683c506d20dfc0b594670292052c29689e088c302e405a80d30b1e1f0c0f492851132479c2df83d907ba0f7c23088f91c4202644998561127a169c0c895b30a31118623085d988ce24d2230c58f0f8607a494288991176225c44583dd07be2cc449e8561112224ca05ac925016a25ba219c05f137d02d60f680b90f8616fc2d783db07ba0f7c05a8801100a221444d94ef250a12142b88f5b1cb215849b485670c82256c0ec87b312ba4f8c296846127ae258205ac0b901a60c041ed83df10fe4e841be80b487af00ac30e8105234e1fe43f088770bb20f5c340943b27ad02d60f687c309be0f3c1ec83db07be23ac7ad8961029a4e740b5806b023a)) (q (ReplayFast.packedGroup 6 0x228c4f487a10a72250a219c1bd079237747f483bd034210cc2d8876508c611844db8fb312321ea416684970fd1118e0c987650b6237747f483bd034201541ed83dd0aea124c2e088a3113e118c454867b0cfe120c4d68905015e155c0f7873b13621e84234c5391259118e38c871b0e762384340443380aa286451989b3122a161424982cd0cfe118a0decfe900aa017c219867d091206f450c8a33136624542c282cd08c707bc8be4433947a28d44dd84870e450f5e1ed83df0e321c6c7b641bd87ae15d424381bc87af0ef40d0805508c2223450e43c99fd20ef40d08055140a28345078a090b5e155c24985730eca1afc2e0871b113e22a433f805f135106861e4934303410f269068a4112de07a40d08055144216141ed83dd07be292c2d595430c2a225c44c84a71116479c5088b31146e15849b489ff03a2076c0d98093095a03da0d0d20d1482015451085850be6178401083d900260f7c48e81a10e1625bc05285ab01323bd478684e71e25068648e81a1123a017c4df83c90bde17842f985e9133248345208055144216149c0866b148d0f269068a41092a0154510858503de170c44e8679013627e4219430787ba0f7c2d58566856707bc98a41f987b20f7c89a84f322c907de7cd84e71efd072e1ec83db1f16139c7bd419f87b60f741ef8f8f1f2e117c7c441638a6a04fa067c4e71e1502d61ee83df2661015602a899f00aa033c48e81631422123c02f89bf0a8625140f580b50bb228dc424937082c716fc0b184a51fd1058e02a8543128a033c48e81eb033e1724adc962b090a058c508419f80aa033c48e889d0cf212540cf81a1813225ba0cfc055019e247402f89bf0162150c4a281eb24ae037a0b1c51d148d057609191a280ab150c02a413183da538202ac5310a7a04c402a80b50be617842f783d90bd20f6c49c815d02c6067c3538428833f28ac2ec8a25090a53bc44b886b0aea25840cf8ddd08ce26c45b28912833f121450393351b25058e211842700d601540ae8a2b0a7a04c42f785e90bc217cc49c80b50bb228941ed83dd09264e940b186bf277649120b1c49329de225c43593c9085a4b542839157038e54f48ac415d8a7a04c42f785e900aa17842f9893903da02d42ec8a2511e21f1c26f83cf07b20f6c1ee815d0846147450385752792121c2169285229244ac44b8961084e1424445885b22ae3e343b187610bfe52ec30f882882bb14f409885ef0bd201542f085f3127207b405a85d9144a1f1c0ae8571250a258444d88970322230c4358163090a12b424f8913140e02cc216879f0f3a11aa0b1c1ed0f8e0f641ed851d0852281c31c84870f3e1e6c1be873c82bb176451284df07ba057428e93c9140d05761ec83db07ba127c2108a070aea10b48a5912f1cda212c8af413180aa1622090c1f3265d01562a18054823f0eac2bc830681a70f6c1ee901e80ab02d402a853d12824d0c49288f90132125447c85d9127a249405b889d0cf207a402f892d0162167205bc7c71275015605a85d907b20f7c0a6859b0e1202dc4b181e500aa200444b80d30a3204740d040d38bb215c42d085c51465015605a85d9016e258c0f2859b029a0f5c2d98837110a01540698a091bba26cc1e087e7031a063c4fb9537203a278c16b83752949034e9e285d901a614f451940d38ef6137c243837d0f8e07940a694e120c62fac08f84770bfa21dc45c932480ab4f5c9e280b50bb202dc4798963029a0f5c38c85b30ef60f640e5853d14661f1c09094ef1136227c4028131141211a405988a9122a1b0436d80d327a6047408f805482633774233887f1365048605783db07ba1214231847d141102de05a859b016e04840678163029a04c4400903f02dd04c63e8805f02c61c240a685b30a361764012801b00420f641ef883702ba259c7f9891903220ae43f34121816e166c05a81311002033c0b188370e1205342d9851b0bb2009400d802107b20f7c02f87d1024205762db85a103f2483c28c879306fe1db43e0819f11c605740c98bfa826302dc05a859b0e1205341ec83df019e058c09085a1241e14641b4934a824301b448c40cfa68602d205bc0b50b361c240a683d70e321dec26f83d907b60f7c3e381ed016e119c06780d30db605bc0b5811d0a3215c42e2889b112e222446191ed278a4f5c39c873d097a014c31c86df085212b431e898504c60acc4f740d380d61b6c9ce40cf83da1f1c0a685b310022014442889b278a4f5c2e294ef127615440fb895d08c6205205bc59b07ae02d40f687c70e1205342d983db07ba048408e80d329de4d24a70889b112e12fc1b488051112222c0c8857911a2017c0b493d70fa20f240e881d50a121e4c6d1875b0f6a216c241813111b602dc067890e82630ef41e089a681a704c406988fc826307b43e3814d102e24ea090c1ed0f8e1c240a685b307b20f7c28c85710b8a226c451888927ae12fc0c88121026212141ed83dd015e118c23e8495121d12fe44d883b112e23f40fb84bf0fce02cc058895d1bba253a25fc18d0326256c80e953705ae54d44ab41f787824372090c1ed07b21c241ef85190ae2171444d8889278a12fc25e88a30f8e05342d98191024204c646d87a1077a0f0402f89a703ee268a090c1ed07b21c241ef85190ae2171444d888927ae1dec26f87e511d20df402ac05503da) (q (ReplayFast.packedGroup 6 0xf74020856113f61f1c2e08899117602dc02a830714061d6c370877e8083034c2528040814f45142258f128083064402a81df014e28242d281a10f8e02dc02a85f30bc20f64101870b14261b843ae80412289080e00489f101a601542f985e104ed029e0c880d3001201542f985e1085a27dc10180a704ef1db43e6879310b21c42053c1a107ae1f1c2e0889b1186034c05b80550be617841ef870b14721b84ace916d06d221cc053420380aa1692053c1a10f8e170444e8679122a029c4c780b303de034c05b80550be6178401083d90026258c052809901be3bd4335806b09ce1c2c71d419181a600242528191126a10b40d741918342034c25281df016e0644101842d2a121afa101c05507b60f7caf589e283bf28cc2168a0c8323068438d87c70b824e949d7889b118626120b9c3dd07be4574221916481a702dc06983df07ba00244fe8561146a15ec0d0805512d6064413b8a3d02e6283c21685332bde28ac2aa888f111215249e2894282e7034c13b8a3d07be0f7400489fd0ac202dc02a817307ba0f6c0ef417392d600841ec801307ba0f7c052891b0132080c0b995ef1de63bfc22185cb1e0905ce1ed83dd07be172c0b94203946a15ec10185332bdd09de06983df07ba00244fe8561146a25ac0c880b70af6068402a802107b2004c2df87c724ca169444b886b00be26ecadd8a0f08ce029448d820301323bd42748c4884d7112c89d40cf87b20f7c067423d88d216444b9420387b20f741ef915b227a112c78640d3816e002402a85f30bc217bc1ec83dd07be034c13b8615047a3d3c99389f70af609acb0e90ad217619cc5a98711271212ec146909520d20c041019080847b15c413b80d3016e0f641ef87911e8e08f408e81a10f8a002402a80250026034436689fb12b604fc0c681d103b6124c4688093013224340c080f284ef034c13b83df07ba158402a920d0b4909de1ef83dd0ac202dc02a85f30bc209dc3858db904d509de1ee83d9264e02dc02a85e10bde0f7c13b83912c3a19cc152938924d90e461ef83dd0ac215ec2c9896284ef1db41ef83dd0ac21e4c3e780b904d70f641ef90c12176139c850423d80aa009400985a5037b152409f40d38c2a068406983df00121c6438d823d0e2e0f6c90681bd04d625fc4f0852d03b248c413b873b059a4d0c340426b80aa0f6c1ef93a12632153211ec3db07be27d49d089da81a706843e280b7241a185406984930b0a170444d88c3207e06843e2863d0e79073e3d98792837b0b1c169805f26862412069c05f136e4d0c1668918817316142bd8a32816f01546d28055001227cc05c8a1f03421f144af83df07ba158450c80b70926225c435805f135a4cd41598a0508ce244205cc0550172288c0d0805f135a4d14488866b1312118c6d240b9a41a015400489f303421efc1ef83dd0ac228642bf875d0b620f241ed8a1d017202dc44b888b166228146ee89ad0782229433d867f0906285450f40b980aa257a004c05501a600244af40418b16110c8619584801306f42f985e100aa010438583910342009400d80210bde0f3c1ec85e907b60f741ef86e10b22073c17f805f051608f400480b9094d00268b0916d228a4544872907b20c21b0c08383e307ca188c3268008839f06f42c881a10dc217cc2f0805500821c2c01283d900260f7c0e7925b027e05142a48436839f11dc1ed83df274206f40d087bf0ebe034c1de84a712c216cc23088a50cf60f6c1ee85cb0b9a11ec135895d12d61a0c4a781cf0d66152447e863923422492253c055008216aa23bc1a101a63d6a230c6e10f7e2304acc939a886f034c0d081bd00aa257c02f8021072217bc14586e10be61784020870b004a0f6400983df086e41e483a84e91e7632dc09f443781a606840de896700aa257c37085950ebe17cc2f080410e160e4401283d900260f6c1ef8cb7027e153469f93a107260bfc21b90d6837b034c020897282c316d484540d381a60ecc3af804100aa11842d484690be6178438581a102c202e406983b303421efc02a8a1d03d2321a0b0c7bf07b20f741ef86e122c245b48a28781089613a4a9388d681a7010402a84610b5211a41de81a107b60f741ef8a2302c228e423b8a450f8e02dc2ab8a9b112e28bc33d888b25fe284c0b980d3090606f40ea86b1079511de02a8a231472009400983df0a9204fc4a481250afa14cc51744698b2e164c51140b9808202e2230d20d008201541ed83df0b560c1c9b487b30f560764296805525161532020c0410d9a0744903443387b20f741ef912f22b613a47c843c9834201541ed83df086509ae1ed83dd0cf619f423d895c8083483402040cf9de2033c782404183420f240208a3304d619ac4c7426ba68a2454053c46300be26ca020c3c9268a11840d0805507921f1c02f80410aae008433581930eca004c053927d04d61f1c480849503de1e7c252898684d749ec01083910bde0a2c13589b10e76241424a954b08d109ae13584630d02089c813846babca3ea2231c49503de556404d889d0cf227e2020c66b131201044af44618792015450e857b00be26dc230851d141a21b43fc861c88c3017c4db857b090a21b424f8a0c88671c6438d89de87934d0c0dec1a100aa0f6c1ef81bd079237742198a1f147a28d44dd891b0aae16bc0c980b1092a07bc51595592742) (ReplayFast.packedGroup 6 0x152c0128301028625040938191019e28a4210842311ea17cc1e783d907b60f741ef8467141a053c519856105fa27ec2178431035e3d547cf8e051f123e0416e82db0c3e014c0d041af832210c421788f500aa00241e783d907b612e425b81af0ea237fc7b08f5f00a60fb40d041af896e12e41ef83dd029e28cc2b085f30602009417e88f50bc20f3c1ec80131c06072c02983ed0342088436741a1805e30f20c8c05500120f641ee83df1f1e3df47b184e70ea23e520a7c3dd07be5412068c0d100d610840a74173926e06bc49281e9103d053e00983010bc2017c110927b2535034e0a6812702610346242830100aa002401283d900260f7c2a0854b0846050c01089371c061d447288e5509d237fa010c01b0f920154986933f024e368200dc02100aa002406881910036034c4f4401ba68a0024323801b0bd208ec484805500121784009805f120a514c113924502e638aa069c0cf01a6151c0a74191819a064406992448323034400d80210bd208ec02a80090342080c32381bd03225442101c1a10012152c2a380cf01a201540a7ca2b147a250c38e814f273a017c40089bb106e58220dec0090a96151c2a080cf00aa0f641ed86470852121424f81bd057228a44a0814f03d64d020dec05503de017c0de89a9068624d40589307273906f602f81ef23921fb433c91ed113a22cc2e1858513590686004854b0a8e033c068802100aa0f641ed89e9034227844f389310c8e05340f7939d0852201c242849f0cf247244ee41a185922b5a0c8c0090eae17840098173a5360e2c11040d18012152c035802100aa002406785410a8e05cc23380d1141e250c50f8a3d29f207b424385852a4204944b54173804206340b9894300da246a0b9c06b0012151c2a080cf07b20f6c3238429090a127c0b9418d926201b4484417380aa017c0b9806d12262464488890503da161411385c310824ea20b9c93511f224dc4a0892d03de161416488b3105e170a010c009070a00820b1c0090e4a17842f4801324f656d47068333044102d60f780090e660f6c1ee87c92c563bec24c889d016a19e449a8ce101c9034e2a5800881a300241ec83db1bb5033e29b8008816f1f2cae640b58166123c95495b8814f09043b9405586d20082020c72506c900860eb80098012068402a85f3004a17841ec801307b60f741ef80b701a60104242851d014e1c2c05a80210ac2280c4f886e12252110c0b9854909d204fc7ca4021814e015405b80d3008217cc2f0870b047a02d42d4802107b2004c1ee922704064f6c22180a51de902d602a80b7014e08f42f985e10e16034c02084850a3a00240d083d907ba0f7c06785610b463ed410186e108864512053c0d30082121428e800900aa0f741ef80a7016a35c4067c9fb090e27c205ac0a7008202dc02a85f307ba0f7c05a80cf08a20f5c77f941309ce3c0a067c3dd07b202d41ef912d014e02dc02a85f3004a004ca09913309d606f47be40b58082121406880a701a6147405b80550be600941ec801307b60f7c221844707ae3bb4779941308be3be450484eb096a3a140b18a06814f029c02080d300420f6400983dd244e02d49ed80a51e02110c77a40b580820f641ee9227014e034c05a844307923bd205acf4f01a60104242851d016a121c50480a7016e0154012801307ba0f7c8ad8433096a033c50340b581a60104242851d1e9e029c05b8055004a004c5198a0d03be02d42198a29019f14e409f40a7816e15c42c2857b03223d3c5194041816e0154053818d014e010405b80550be61784067870b0b56080a067c04101a602dc0d080550be600942f083d907ba0f7c0678711045644b489984eb0dce3df48b9866b1dde4424135897a8457034c33580b7008217842f98055019e1c44101822b014e00241ee83df0721033e0538041016e002402a83dd07be033c101830704ee0e466b88982860f0f641ee828d0456566c777910904d70f641ee829f213508ae14683dd07be08acacd8eff21560a7c88b422b851a0f74273959b1e0642c414f911a84070f641ee83df225e456c2739160819f010405b800900aa17841ec83dd07be1e44897915b08660f8c1f29389067a4364809911904560a6c85640a7808202dc1ee81910406033c053826b0f224552135c4a901a5033e1ec83dd07be033c2e5912f09ce456a067c3d907ba0f7c06742038322010406980b700aa17cc2f083d907ba0f7c38580a70952033e89584e722a5029e1ee91590b964582020c0d3016e00240d080550be600942f0802107b2004c1ee83df00820644067856101a21c2c50186e1014e0294257913b22ca13a40de8f9a819f01040c880d308ca02dc0d080550be61784101870b060e1b840538021002616a49ed80a4814f0f6405385cb04d6033a183ca39085a284a101c0d3008202dc02a85f304060f5c1c8866b282610b44b18307131d0f5e06983c98042004c33580aa8723034c232895d016e01542f9866b2826261c183c09d0b96033a101cdbf01a5064606985711b7d010605b8055008206362b880b91e9e08f2020c0b7001206841ee83df008215844fd87c70b8222648f381910d9a256c0c681e90406112c98b88d1126604a442c89c8840700240d087c70b82226443480d30cd6080a13bc66b01a5080e1ef83dd0ac2256c4c1809d08b506460d0800907be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd044ce4145828a2672011c36900461b64105820503ee26741a3838b07120dfc08e89a102cf24ac0a589bd037a269400c8205041200440fc890300f601b40b38801106e54d49d183931c1e08fc71a41f9a6864d14314416783d601b40b341f78046077e0de89a5028b0eac4a64139841e06f44d2820b040a081c1c289a105b23eb47e3824b05a23f9c32389b881ab01ec0368e168047253436c820b040a04e44e081451256008c4ce8341068e0da41bf811d1342052c9a1892b037a269400c8011120601ec0368d0501aa38f20e5c9bd040a26e4318863d1ffd008e0a2892b004608140088301024604f478d820b15c1051609c89c10fa207cc1e681cb0272270442c899d03e605140de89a504160814103838313420b640ef932f15c218c40bf904483bf082c10282071e2e3eb47e3817f0492384a0e5c139138221644ce820b040a0ca40d8c3151fb9051636c820b040a072c4ce814506520c5409183211fb60e3449541458db2072c4ce81bd134a082c0118205040e00440d8814503be0e341c389a105b23c5c18f8f4c83bf06c44d586d9039626740de89a51256077c0f2881e836314fc4da858d0a7e26d40f486d9039606f44d2818f036215140efc80b1086203c41d899d037a26940c78023002224ac09e81df06d20e144d0814b05b20e5c1a941cb841608140fc41398db2082c0118205002204e40e5892b03ee04f40fcc38b068107de36c81bd134a082c102820703be0e141c589a1133a0b640918f171e5608fc79e41df841608141038827068a26844ce836d05b2048c7a641cba8a604e636c820b040a26f437186e1133a26ac0e5892b02720e241a241cb8b2e26f41be81e50f7e06f44d2820b040a0d041a3837f023a26843d38191101d06f6105820900eb0e7c0e88f1d074101560ce805480e300240f881bd00e201d40508c66837b002407d9293017a02820d7c1e9108906863d987ad2b420e8a0cfc7c729a1064638d814b100a20ec461816b2a6a1ce408e93c2831b18ac91e4173ab1648049eb41638e821d243dd414f8d561ac4b18414998de126455440e78e4218da068c7d30eae1aca067c0cf2c0242b422190a0819f42a485a8449213902e68bd909880d7392c72686c31ce9017e2e9904c80af3b9488e81a71ee1015610582090eee0e9a020c1e90b1a125404c87f2804b548cad140218ade15a43b585aa8037069407340138c1219ba004c0090a82152c2a3802100aa0094009801b1282274450e838b1026259c09f9245123204940368dfe8037017c00485410a96151c00d8041038636844d6881305962444036849900d5010602f80090a96006c020892d1026249499d88f8808300242a0854b00aa00941ec801307be02e41c5813f00ae58bc004874d00be49ec0f6854b019e006c02a83d907b649142148163090a54bc020889b00da063441d89130d0a241205cc01b0f92033c0108055139a053494f8952816b180c1f340418036015400487c929ce4c340a4814d13c20e14020406b803601540f5816f100e201433c889b01ca54bc15c402181a20c0400480250026033c05c85710a82151c2a5814302e600845148a17029e049c0c8402182e6004c00480b90042152c01283010a82050c2a383df07ba1584068805507b20f6c0a680b513f62874093819f00ae1d5c214806b02da20041c288372466279a0cfc5f30bc21e44389419180aa00241ec83df1f2e3d943a881f6816b05cc00480cf0172152c2a0857101a2006c0a780b5253a54aa0b9c009019e02e4010854b0a82151c2a7857101a2006c4a0814f2a5622648f38172816b004c00480cf0172152c01283010a82050c2b880d100aa0f641ed814f273a064459b40218012151c06780d106020154004802507b2004c1ed83df004228a451985410a9628740a18941024e12d40cf8f67141a1d5c2339245085100860048541017215c406780d10602006c02a80090be600942f085ef07b217a400983db07be152c0a1814f032210a40358021016a24dc49c893d0a5e12d40cf90fd0ea207e20c8c0d10602015400485e100261d343ab82212205053e00d83db07ba123424c852f0322053c48893bb1409064650384671225053e00d87c900aa07b40a6812728c9034e11d8fb68173033c05c80d1001215041ef83dd0ace1eac9b481d10ba23d3c1ed86410ac20c0400d85f3004a178400981450e26034c0a7848d140a25743748a12829f17cc18085e10e26004c0128145143a2914374896681a717cc18085e10e26004c012814505fa0884a4e40b981a20c0400485f3004a17842f785e9002602e40a785470a96050c0c880d31452285c49c8a250ae6049c7cc41918036125c249891881a7004c01283010012152c0a1854701a201541ec83db01a6287449b8a190aea008487f806b21e1034e00d8055032212d4519893d0f92034a0c8c3d907be44d48b184ef1f2d02e6004814f0a9602e20a7c541001102e61ed80d107ba4eec1808055001200941ec801307be050c2a3814f017210a43a6875700ad02e606883db07ba4eec0048547029e004c01283010286006c2f083d907be109c1108f23017210cc0ef961d0926095c8b3414f87ba28746d68a1881a300242a380d1090a006c02a8009019e15042a58a29143a25040a68127029e246415c81eb02d6201c33c81b4829f00242a08a1d0026) (ReplayFast.packedGroup 6 0x10de5d0858318fd10ce83f90b906263f42218c1ef01c50fb609383ec885f16345b2442d9e963cf41898f1487db01b46fd43e58fa22daa1f1c7b1247506c60d8900087bf0324013416f838e05ba1eec60b0a061b243a7833b0e210f6e40c83f487b3052c09843d78c5a589a004c00919bd0f3e0048d4e8793002437843bf80124a1a1dbc00926e509ee004827a84e3002413840078012001a1dac0090935065e0048196838b00240e243af801249fa1d4c0090c890e9e0048758873f002438f4397801258621cac009258d0e46004870685e300241784133801204ca1c6c0090d190e1e004868e86df0024a50436d80124f621b2c0090e290d8600493ce84eb002413a435f80121dd2050c00901410d4e004926a868b00249154343801222821a0c00923fd0cfe00491ba860f00243b441538012054a013c009004d0c0e00485f880ef002403b8b5f01ed0b8646a8fc685bf1ed4359422d83d208b2114c7c70451090611f824085bb0b2445941f983da07e2018c0310c0900160028d4685b700146bd42d1800a36aa163c0051a190b160028dce858700146e642b9800a3622158c0051b210abe0028d5a855b0014697428f800a370213bc0051b9509be0028dd084db00146db426b86e2555a11ec3ab107108b63e18c8684530dd4ac941f98b0a0b0a0fbc3b92afd07661df937e8397164caef4191a566545209cc37b29ed028e0538fab1f92093470840979d720a5474a4025892e026c45b401fa9de0dd40c8889a8033074c1b34011a41a04e40128019012e00444c8801f0fa24d0c137401f8b5e252c0f4820b041200649368981031e008c1e08205047a0e4c1ca8859045a249c4cb87c7003e0da41bf897d0e36064452882af114d007e00c820b040a0d040fb833e8023025c0128019040a007c00881cb052a0a649a180a31d29072e7ce81ca812f009404b8291051e076204bc019012e4d0c47f409780460334a5840258032008c00f8011012e4d0c01288ff014652c44a5820901323ae204bc229051a082c104801924da008c00f801103f2028c4858097058a3ae2114c209040a08a41d78fc1051a09ac7ce81de84d7082411483af20c908a6114828d0416082400c926d00464d144b4867f058e09ac11e8859045a55cc1bf892312da0da44aa822702961c6c158426b80464d144b482c704124192114c28d0416082400c926d0046007c00880a30452259447d826b047a08b4231896c84d7082404d8eba84530ebc0e541d98046081410382091f963f041568fb080ab00146cf401983f200942f185f10ce2483413b80230782082c00c8207041200443ed82db03b2266c47f82d10f8602c40f7815f00f608a4135897d044e052c7148e250726260402a898d11b6252a135c5f50416178c2f882070bd62d344c5822b13320e14413422b829a1f0c1be87192a364e743be95ae8453008c1058205040e38b470b8229044e0914323897d132e2d348d0898a83b309b416d801900220764115822d04d601ec102801f0412004405182b91cfe0ec404b41d98046082c102801f040e082400883a1073e028c3d981d908d60d9c16e822713d90b7601183bb044e255216dc2db11fe247c16e83bb11f50b6e3ed806d05a20b7416d894728a609ac4eb83b512e10b763ed8023296209ba16dc3bb076e2544491822d04d50b4601185f5041608142f185f1040e17ac4cd892903e6514c13583cd132e1c344bc83830dc625f4113903b208e0c2c7de409792b2025c48542b99336247c102801f041200440518971012e39fa13bca43057209dc1dd8964857309b413bc025132109be00c8205040e00449458fcb205601ec1218e3c84db0a3400f80110146072a135c20b040a0e2442c8dc70de508b610582050716514c19f83410e0608b211ec23d04d626041da895884d70ea41d5894a847b25e44e383af12a108ae1158979138e0ec44eb422b84560eb41db89808457266c1d48a0084530814103929a84271ebc0ea83cc842353bc44d88c3290e053418a81308047008c103820927c2133415d420f8bee378c6f041cb840a08240e581df04073a6c1498fc083bf0a3c14e8eba839708141049364837b048c0b3c06d02d905168918ffd0626433a011c02312ea04e6102820903f2548c15440d5aa6a211c98d402382ce24ac01189a1028a06f44d288ed06e2077c06a838b0272267206ac1671256051400c82050022080c0e5934501aa240a101c145040e08241019027047e4192101c211042623b40de89a5028a008c4d0826f04da0a3c101820f05c20b7c114420f841641f2101c145040e40aa0efc20b040a081c1048feb218a41ac0ef903c8047059c495820b040e2d344d78203070a26f438c837f06d205340a280230bea0064102801103f2240c03d81eb00da4114730951b27e214f44da42038416081c1b0835f0f5a09f20b3c20b040e059c69b89a082cf514c0a281bd134a082c4de8167196e267416c836f2189077e137826d05c20b7c10982110451059e0f98389133a059c99789b882cf06f44d289bd05b2051410586990c7a18c48684145837a26940a281df06d2082c102838b07120dfc49589a1040627044a68167023a04941a387091355080e0de82031349077e0de89a5041608140ef899d06820cfc0fb89c104070ecc4a641f78e12216411640238416081436c80230606)) (q (ReplayFast.packedGroup 6 0x6b6886829d221505de03b828d02ee183421091ee82ef05dc256862282ef01dc1468177035a50f493b837f278106b603b828d242a05dc0c6d507085105de05f80f7017e01dc008828d008a05dc93b80ed23de17740d694a3075e4b340a99491032a07820bbc077051a485414684290c6a05dc96681910a6e06da0bbc28d00ee01149d34151808e1a2ca5180aa80ef0a3403b80a9268a188c14680a900ed05260a48c70811b17d478f4077811a05dc03b82030caa0a3425686730c121a140a88077051a05dc04684ad0406195433986090d0a0a7c33e8423011b05dc8fa808c82ef01dc1018655051a0a6c30488c900ee063414f829b02ee106c74e417780ee063414f829b0c12080c32a808d002205dc6f0802f059e1a2c356863f06061ad42be85830a8a3aa47518e970c06139c083830f016a21444298831115631341d886ec82ef01dc14d8609040619540468011051a0b3c34586ad0c7e077c1af8303247a0ad402e82890a8a1ca4006817724f201ea167c077060a0a6e0c6829f00ee3a9c303842300ee063414f8645031a0a7c64c80770406023415b818d053e3a9c20993911d424c3c146920d0d360b3caa9954c83bf1824008868b23321ab4b19863f03b618720c6c07704061954146818d0c1223240ef80771ff602349c880771d36080c8c784471ff1077e208818d80ee3ffc33e807704061954046828d031a3fdc20c86110ce62f2433b418d80ee3a6c228862880ef0234008828d03be195403b868b031a2d4c14d86090d5a19048cc81db0d01190635786ad0c122d4c3458655002218ac1af83030a7e2acc054429b83be0634042829b051a1904a6185a08d07183cae34641811a2d6c03b4343a1d60ca47ae429da21a1b320c6c08d00ee289c03b81df0caa0a7414d8011051a1904304862b060619dc1a1851d0e52063412a8dea8c3f199c3e6814f0f0e187a338c6110ced01de0468671017e077c32a828d00ee561c160407783be195414695fd00ed0bd617a830280ef077c320808d0ce20a34341807723c917c62f8911e8d9b447422491148b43095c12a8e5e80ef02145a982b7017e004401d80ed00ee06542d081530222544c80e960686830e7c1a046c18f1615f235fc48309611a9e1e2964103aa32a2338c67103be195414695fd0c81077e0ef8e910119077e046828d03be334cac392cc83bf0a6c33881de8d0314fc18186270aa219da182c609051a5114101408d811a4d14311808d851a02345508647036e1a04182867104050c1699781d10caa0c143468b628d1f3ffc33ec2631c2d023633e808c8407080c148829f1d251a167ff829f1d4d05462118606811b19c40a8808d053e1a04322cea70c0f098c6f04151811a1a043038645053e0a441468e93271a02240bb408d8ce21a041468e9b05263f049c68655002a02341428aa102a21aac146868105263f0432a8285271a022400a860702ee1a1482241518d020a3498781511a911a0630386810d1e0a3433881f5268a4d0c1e596070ea6490a347c29b051a077c9c686550c120234142868d28de4d0c550468d8c12004431f87db0d521872341c68301511a1611c86330aa25082341c4ad27651a0632086710cfb4d14311d3430c4519c614680a88c8b00ec1468aa1265e07cc9084641853a0a6c12b8ee881ef07d407b43058c5600449c686550c120054046828506060c143b883a28c630c84800462988463fea311c28d0ce9187e1f1830282a300443da81ad06a6563c0a8461d8a7e0c0a30acea70e6a3aa2303d3c10be7282c55042e18be60b82302c0592a8d17e62fc860514a604a45264605824a049c53545f994b62aa40918a6e8bef0c747e845f5863a0c8480d45f386522d0a2f8c3291ee117be1da856c8bd74094ab141579d924274223909a8237055c08d42e7844e0dcc3c241b1a67204620aac15503623c6a0c2c2e7030917a6308800880cb019403081e08bc7123452f4511891214422f0c603252d177e18a9484898b13cc26292170169145628a9172807b00f425f44e38bbe138c7d084ed1f01138e27084e31f0d177e7c18fa48bb31db43c9435f8c560634356835f06061ca428645d181964f322e6c7c72a4a467467442e98ebe0ecc17445b78652582a2b5c43f087a196c2b544698f6211a21ebc7b107ad05de3d88176829f1ec40a741638f62058a2d4c7b12c7916863d88ce28b3b1ec467944db8f62136a2cdc7b11aad16563d8886e83931ec40e445918f6258da2c4c7b12931020e3d880828b071ec4368457d8f6258c22b9c7b11ea1159e3d896168aaf1ec497d45558f6252a22a8c7b1236915163d886d282271ec4089453f8f624cca29ac7b111a514be3d8874486831ec41a0451d8f6246aa28dc7b1231514363d887ba83c31ec40f0450386d24efca5795d2899b39b473184551bdd12fe3d894da897b143430c44618d76118225dc6bb1ccd12e60368aa8896f179c38844b5803a0a22257c00b26c1129e0058238894b1d349c4449b8a1252aa09ec03d027911de1968357071d11ae01b8b4e82630534098443783da0dec83144158bda177c33943638c2219ca13ec437190906ee06084a1082a12020d0c55f1a1506161bf81a103760d8c3d5827c82ef003400a808d00f606140bb44698fb61b42233c60d23f1119619081650dd51186303803909ce509222fd33905fd) (ReplayFast.packedGroup 6 0x1bae27586ea903705348d8401b806a006a1eac3d5103521be1d993568acf193c2b342f184160bc20d6c1ad268a09fc9be841d084e06b49a2827f261e1a249478157031701dc0c54447a09641242238eb090832c1c1be8cf0835b4d1413f958d03591ec63348011072a0d4c31b41ad835a4d143e986470d6619a413f8689251e1ec4505841d0ea253f496588408eff41541259156835b282c334866b268a09fc0088427083a0b7c3ed930f038a1a24345928f10de5174151832b1976483499783a106de07443bf856d02ae06b43ae8bd70e760b245398af507662b22437d345084e4c3c345866900221f6c0e282df141609fc997886103a224fc1d182f3071d1d662d585b72c421c065e38759178117d6164956682af17d40ab90a908963b322dbc7011e9242842db8fd490db0c8c1928f6884ff00348fd4195832a09fa42dcc2f05922aa2046c08d22051e9e88f910b09e63dc2347c325061e3f922d0c7a70b421a3a427c56f0ada13fc2d543f788ae49541fb475d888a4554783844b226d1116222875c8de3139437891409097394c12a8fee909308c48cc484784ae4402422ce5d212a098c8904841a542110c2fa483f9fd6421412a8e4e84ff004413f83a490731c6ca3546dd8dba07821d0c2ed074120be2c88394905343a484282631c9d209e0068860903f543caf34819a10e114476247f3a31e0aa2173c71b0f7e0b9a221d2a1194a110c65347598b26165c66c46e9889a133217acb0916e22ccc3748b5484ff09fc17a83a28c531d641a34197832e009c2d386288b17162c3f947818f02390c81982431fa91b8692d86e1227e138a40bd1250b4d204612a90208fe71f0c95695848ebb1fcc913875c8b7716ec28642e1823a0b82116c3b30459203e7f19017201e3f0c8148ffa8483029c7e48e1504923eba053c0a7048209541298e2a823713dc284811a8f031e04718823f1c3d202e2ae85a290131db49dc48078f8e1b9c93392648f2b1dac2864523829a07b494f81250f2a148a390c721100e3ffc12c8e5e900f096c1328e168e4343a47f5825d1c9d0e9e35e9258816f0e9c39080b68ff30f8c11b47f3a26e489c77a47c19d4a0a647e2429585420a5475e4297a0da3b9c14b8ffc8f771ddc3e046dd832e1b7237fc6ff0f763a723f6ce57220e09747f847e99e5240b4a459036888b114c222844f1ddd140e28193b68fcb15f438547cf802a4e32395c72b0c6d1b6e39586da8f8315b42b784f7246d1eee37f916e8f631a2cafd44a7abee3a52099c20524de04ccb16421d9f76386a10dc21d0436176c25347a98bb6179c385446580561192142c65d05090146029805120811e9e7e5909704ba38f2099c1f1026649ba3d0c57d0a8a0d1a04bc0770f42025c15082991f7d025e03b80968f4301dc9b2479f8cc2199c183871e8f3b048c7a145f582ae11442218eca811b02342fa831f1f351e6e30486768f2f11a42be85188f0b2aac3718ae88f0309541248fb88eff572c2d3477d8aaa47723bac07325e11dce1248f308ed31f1439e47638f8e1efc67a41378c1615f43864133826e04ca3b0cedf21f2113487f475d88863c023acd3f70a311c4e307814f0e2502ae04180aa855717b4155859c8ea7160c91b44078d12101a16fc7ab05bd1d165eb960c8e772f5c5cb859718ad0f4e1e988948e5b019411a472987c615ca392c4f90c311c8e07880eb03c11c7e353850c8e2b0af415f806104d51c1e030823a880f101c21445618b56169c27b85608d03013c01344078a6e101a1c0c725070202da26ec4dd0d010aae29c873080471a2c15580230fa60e7c286426b87c608ea0d7c1af04d6226a379c6f3201213c480646f389de13cc81146f189de138a370c4e309e6496a36fc6510ee20c0a2ddc5bb0e560c0a36dc4010c6d1b4e56f8aa915ba2ae43cb8ac48da34b343d794d68d9f13eca1446cd822648da353c72d0e520c0a34dca77159a2bcc8bf8af88793124c34d41c98f960aac011874303920f2232dc65b0a191a6e24a94fe8d0b0a0418146818a32153233ecb630579191632a83028c83124c557462982261462311cabf14c254c4578461d94a62aac9e98aae87a72cd463d934919010ec657c8af303ee29da167d4b92a610a7eaa88cd703850a4e3a387550a1906de0db8ee4852319dc3b38302836f4474226911482ef05d40be81e080ef01dc14692d700ee06dc149828d23e60034a5a861d02ee58fc14883b104920f4a148c291053e3aac1248de4852706dc30e8077051a57d4b01800d052506de146807702ee1a9c195838b036e0b0415e8ce703b60b3c5b1461da08601da149d63f0525181e3c987b30be718dc18344ad8b3a166c33b4293895a0ec42f9829304c641ba2f9c2631dd112b6148829f08333afc1318de4856b0ad477243d3a04e0a4c75743b19c6e0a4c6f543af87a60f54889435f8e621672182ca0b24c50b3e3d583a2856b036c06b8e5a82ef05dc03b828d056a17cc30995f5043a002c1bf8234856b01dc14682b514161a2c99781d50c2657d415f821d001a195419593b91cf219da15ac077051a0ad4b2083c5078e07543d782bf0c2651ba15ac077051a184cafa821d00160034195838b06fe06dc11d96070fa239e41e593b91991070631981c0853b590433a429b8b3a0c0a101c5a70b560ed4abb41df8a621494010c0210b49))) (q (q (ReplayFast.packedGroup 6 0x443d580a1011a0044050934520860d1c30793f51966033a22fd3b500f510b620993a086d71b6c183407b803600eca00807a84271b8427184f10de1070661782cb18e106b61be842c827b01dcb0f4115958e29c4574880d15c5044632b843a81ef070c6378c5b2a3a31c2046c1150222078200dc4230035017631e887329dd01661b58b408037084c32988f5112209fc02e83690426194c00d945d01ee104c02c81ad28824e443029641027a33dc046405d8426194c47a801b28ba03dc02c805d084e192207bc0f700b20174844801b28ba3f44213825b216d017602c81ad084e104c00d945d0426194c13f843f08824e4402e92a080b31074213805901ef197c07b40598382006c0d686fb00b2104c9c8964128ba339496f845e80b3070400d881900b2517412d8e9508a23f32229d4f308a622ca0e0c41d01ee197c0d6801b084e03dc2099391038209fc109945d10e2017422f41c1835a109c07b8413272209fc109801b28ba21c4253805d80ba070496f95fb19ca1bfe3e8879481ef084c37d80f70176510237dc21304fe5102253c4a708a2229a32dc9770af9195e32b865a8deb47743e887870aa9197e06080f68bc7178cb10416d824605b22f1c55b1e8d135e2ad84d689371dfc3244213803651740d68427108e084c20e844323ea4b7c9a18ce488fb1bec67b421380365174109841d084e211c37f82570b6d0dde778844d2255084e0d68427108e104c00d849b06d2483c109847d04c20de41bb8cc70bc6150406d82d528ee0a7c746449b883a1bd400d945d083a4834448801b088a126c0d6884708fa06b421388470036347402e81c10e961f5c1c2865f19ca48f23a5c38f24321d2a23ec60508fe1fda109c47d042611ea423c41d02ad1fde6358c690c811dfe13082532031197e3c4859b0cbe0aa40c54759861e0c947f145b7a27216dc8ab474b9a3a1bfc1ab8ccc8bef17dc7a2473b947633da32fc05d2c1e155c1354649908e3fba302c60505920b5461a460595620b2c54945e394c2178c52c45f59e3e406ca45900486533d1419490b88a6b1924afe442d86e62cb2138c74b04e10b86170842c8037107400d4453a9e6527c2779170843307541e2401b803659040d6867503ae4f0436384530ca64fd467b82190692497c3fb44538826006c0d69641078a07540e883c70f5e1eac0eb93c1241e120c25886f5102e1d742b6884087d3447478381a51f3101668518ed108a242da00dc38b08a6483465d803f040a006c0d6861300b24e4c9a1920327ea19bc3d585e5084652cc4718203099e1d7402dc74505961cea02cd603241a06b44558423007e01ec02c805b249a09fc3098413084e14d4a20887127ea12043b587d107d114d63028535088e1dfc12591390b6f112c7844535919217d4a7f44538846109c00d837f08a64e4c29a44538846109c00d841306fe09fc2299441272214d6914845f994e326422892a088a70dfc00d8423084e114c914844288a7006c211842708a6497c221445386fe06b42298c7305521954448845f0a6a110a22fc8a10cde570c1a34453831619d4a7587d1117233241e5401b871606b400d803f19764834211841302ae184c32993f526861f4413f807b087e21c402d80590ed612041f4c7930f6e0fa2048c65f051611d47ef401b884e108c20981570ca623d40ab865306fe0c040d6801104fe10fc43888f32452117c14682a901224834430832f065a0bb400d87590cda23041df401b89be23bc00d8ec9213a13dc22985b688bf224413f837f082a19d4339938d0fa21dac307845f0f2623ac1a344cb88ea132a47acc5101ed02461548157231e02447ef88f308ea218200dc15711de3f7c7a0854f003523ce6b293908e93447478391371f3245a43a490de8bbf49742ef48f18b761532223c4471d66112c82a48efa20a3a542288fd091db1f1451f43e990e2510432994ad0b3e166c1f4854c91d7142492048e9a56648bc6bf48e386c203da3a4c1a509891d063a087490b3a33da470cd7f096122ae01f82a31155236e9a1956091af159cafe48a7914e428a46acc5707663102469c8a92125234646882cb05aa2a8a468cc5905922bda464c2cb05aa2a642468a9e91830e34240863703aa1eb41e548b98fa214d467348b784ea0b02150ced11fae0a8484b48098fa231b229ac7d104fe14d440487d11122497c914960f0a6a31cc2ca8787068d22a67668f45034a22a2117c22f06c922ce8a384f1228522ae92692989153427483f90b9098a3d12453d02d048a3f32452c5db2c99228e02e9229017e2372450ccbb0cea33dc32a82a88fbb17b43ee4891801e48fa447c6552c212236a83863503212216a228096835b108c0d6487f86ae15143d8401b9d923f34846801b213d21be85290b108963b4a326d131202a19348824743a00640447f085ff285e0f9a326d01521b60c447c945e98bd21934804844d1d391936224844b1d4917a674f900308aa404a138c7430b3a09c21edc64d07b513ae00885e888cb13ac23242118f8e0842004c01100110f3e00883ce9037079440d4445890a1112262c03709890ede00883b684f7177413d47638b2e21ba1a2c01106890e863b883a08bb31f143b143c183d246b21bdc7d10bb100e601c93bc85a7199c3308011060508461bd8210804b0b4c012416187820582439c7c52761) (ReplayFast.packedGroup 6 0x3394378403d807a10a2295d2b31fbe35fa13ecbd704f902e605c88731f8e0c3c7ec443988fe05ca119cfcd2146097471f40c999ca12c447e80c9047104ee20688e08227044c2fa41358cda525c927890b012347c429540278cda0824196813b026a142427e80c52b7a073c24182011fbe10e40138233012124363a8941a92171e1c3c586f9116924260ed88fc920f0d5ca0542718fba3394138873a8cb756acaa2810902161c8a2bdc78b0cb61c42088cbbf0af60442482cb352af6317a481cf771c02094479649018c26081467293f5040617ba3d3c25704c6576a0c8c88d03211dfe24b8cd48c4301b45b6445180da2c9a1e4cec7211a11448494345868a3d4c19390e0868b0c341878f9a82e70f240b94191868a179c0c844878f4e447c8668f71062a2aa21edcf43064e21ba1d7c48721323cfc377908c80a30ebc0284201877e0c1c36b4051a132425c71e906520fa40ac84790910bfa014410086bd0c420f6a08bc519264e045c3bf45dfa1323cfc84b908d20fa17f42ef83e68e871d0c7e648ff813234b20a9c19902a523f69bc84b0889f113c96190b4889f57cc764844f1d9923ee6fd8e3f1c72131472348f99bce38fc71c8e4700660c3c8f548e39ce21d72460cfd5217e097472147598c2647e2045c08b28811a7e04c8a5707662992138c27126f512267ff9105221d0c4e70e91051cc90186a8382350c5e01842414309a0ba0c24471844b115e0c4c86543d9818a120a039c3df00e61a7c1ec8b750b1e2c32039c07303da04c4a77801f0972326a039c0730b922fac25c8b6082e705cc568848929fd12061ef933f026201b408a43df8bb21f0c3e48cf8818b03141ef4243832e51cc3ac421dab7a23bc37f83fd08f612040628870831b498c0c6420fa08a083c12188c104391cae8f08346839f1eb40e745b98b72516a202c4050e5522d61f183be843b112c10e48af9d6e3baa3acc75929b922b603694c08487090c1938f2e8feb19b42cd8be92c091a7e5d98ca3076632420d6c7c50d3e1da20b7c8ad23da22d43fa88af107620140d681eb036a01b40b748f7957a5774579452b8a56149420086d7077d23d63c787890cca19b42e5840d096215342d288f711561b5c47a48f78cda134429388f5877e0e3431b48f38aaa490a477c0110cda23ae183879291c73fdc8648313222117ce008866d0be5054e0a983668be71e4c3da85f291b73e8c0d28f1086d71ed41b5487386160c94726825d21cd04465df81108b2716142c98ba08d1f450c788844b22bd15ee2bd859317a112e631e88728567002caf441ad964e06b4a5b8b3c84874034735824320a505266378c710f92070c6378c2f029231c455482b329dd05163478144822f045cae8408d811a12e40e148cb9c460c3c70948c99d06112c7b748c186460c947478f2f08963e521b6c60f0cca0db404f48b98dee1e1c1eb83be8e87112c01987432029159e83890d5225640a489a40138ace004a459cbdd075a2eda3acc7592a2d1a3e347902306164392455c7b30f6e16ea36ec4b10dba35fa0d8c1b127ed1b7632984710db910be6178b9d18e231bc2178aa890572f145e18ba9172620ac53741ad993e3154a4988ca832f06b40cb48a7974632241d98c649037317463c8b3317421c7638e881a888b111466241ad835a406c1938f1e91472bcc04c8bda91433bdc1328dec910f096413290208cbb42f44438f9f09ce3e1225ac65d073a12d42ca47bb876a15ba0ced339186e463c0ce847505d61eea423ca8b01322e1240ccb8d185a026495b4119a7ee1ddc08c42b5856a036c06e8dea901b3b1c84980d91c79158e29f85628fef14ac27847d98a4e136a3cac0d71cd11dfe23881e0891f2e14533848f16f91d767208fd10e97097485b473781161102142c6510ca6205c03d42838a1216aa0cdc2850b4e15840cd8282850b158414288168e0b079c52f407383de07a4526405980b201ca37dd0f31ca209747f646f1a80208e2370c6f70e0a0c0a32fc083014908be345822e84a7094c12f8e1c80930124afa4657813a026c537424193aa0f02053cfd11c82096484440a381460904053950c8c934894ad390888c831bfc7ef45f18f8e4ba22b1d3230605146e3158b0489e314341eb873089c72a2c2458c0c80cb019496d44a78cfe4ae222fc73716420de4589434386863faa02cc73706f20162222c4970c81110e1d583b9196110b61c6847a86ef141c2d5424597b629dc24c8bde83fb06a474641cb8b120d9a0d6c3252af9065e2f88ffa82e7125cac041559e42401a03dc4450eba01ec1bb40e981d2402a089c5b7048a111a088c1cb178103de8b1907722aa40a486f40078cae001c1fe811081db158c0aa40e9a28e44c483981fd1f09028631e8172813f1e2c3c3871e80f71154afc403d88fe493a00dc42700f600f400d80ed0fb102360a480f6807b1074046803d071e110a039c1ad112900f6046801b0076117c03d934500e603b4074809f007a00440508153022607842169343241a153423e8196890f3cfc84c831520f90236046801b00f603a40768073268a00449a1851b014219d2046c08d08874f0403d40cf890e303a046c01b00f603bc067841301d203b403993452086117c1528011014202341a3860f11b603d4a0a837f1146110a067c07b2686006c07480ed00e603bc22f920d2406)) (q (ReplayFast.packedGroup 6 0x76431d815682df56f433280110f6e1e342a684f702de1fd2003c027085200843e883cb03a6199433680112a0e014400382bb071e08441a082a707fa0b060b992a085771f441c286a70e3e0d9c2a6859b0eda1d9ca3988e70a310846008838f0a821d1c1a0829326a6166c37f85e707fa1db408882f902e61d22003c0110cda19943e8802708520084a838051000e044e153929a80a30dac2dd400786fe1e3401384290042541c1b4800725361d6419581130c760144454938b092e084447f8bd882272a7c55e8af115e6089c165863d2069001e089849502261e342a6809108521f441e581e30cda001c2a684df0602541c3bd828d0ae21e242cd850909ee170c278871711361ad42a287a10582230c151842b00a222a42b388d10f8e167c39e85fd0dda22f442a83d1089637c2089c78d0a9a024421483eb0fa20f2c0f183af0ae2166c15d871727161f1c2e2889b1112230c089873d27ae18f457243af8fa219b4003c3e5039e1d9c003807a857715342b887890b36142427887170a8a0aec46888d2840342d478380d71cdd014615a83c8804f008401382a728020144035d0f5253501463e883cb004e00840ea80510122500c47e40518cca19b420680e6804f12c424280210fa20f2c0e881e30cda00441b4806b00a214c401387b70cf60e34348846f2b7a57042b8850909ee1504100838f05e606f414f81d90c760f6c47041d9953e2bc416581d8837b170c16c81bd11a245f457b8b7311fe2f7a0dec5c3113a22c444d88050f8e0ebc1f684d1037a154e4568bcc89eb0b245cc44d18f8e154c26843ed8972170a1d7c4b9023f29d45768ae5023e2b2a16cc8950c0a12e45d18b3511fe2ac20ecca730f3a297a013c05100d602443e883cb03aa19b447e802710e20aa400682208327064c16c81d884232c9c58488ed16d904e654f8aeb157a2b8c5788ac915e61d943e2867f11bd04d624285c31136225c44c889d1076230c421888b10d222c41d783ed026a19045ea41358f8e167c27a8139026a08449e98123064e2eb48e38ba6826b04d464d44f58f8e134427a86a30aa72da4585811f168d13d63208afc89a32d843518b2487db0fb42638aef25ca2b32263c1391576535453643ed94aa29742639186875f121444a83ed0f8e0eba1fbc59b0be50fb644a87c70b922274458889910d2225c445889b1186167c39e85fd07da4c9437683d30d721a8c2a98c3087db22543e383f6875f2ab455387650aea156214fc89518662e8464088ed155d04d63518c3a8227295497b8a5c80a301ac258845d090a00843e883cb03a2078c332866d00220da40a0840d01ce1ed41c6869108de56f42b885a50ade12ccacb84d11cf215343998c4b00c24a6c1518051022604a40e18ad9178218ec47f4129826a18ec1f68b0902523d0a09aca73157a2b8c38e8a5e8227206c21740518d6a19ec2e1889b022604d40e1829f0c4201b447c8050853f29bc56285f915b60eac98e41358b86226c441867b028204d4310805122fa0a7c1d784f48c430b541648c4f0e7e30fa09ac1410bf213d409a8051075f0c3c79e413592060c3c7ac82631bf9044e302917d053e2412073c7d1079607540e9801111fa044c2a68c4b068200f407341138fa222ac29687d90dfe04d2035c4b100421f441e581d503a619b4008878d06fe044c035838d2b7a18bc27b8be902df0cac94d406b8fa20f2c0e881d303aa00843c6837f022610342988301090a078c1b488fd0856009c15492310eb20cac01e809100d6073c2f9406b89be1dec2b8859b09ee1c5c160806b02de23441d78bd516de170c44c886908b202640d292532af62b020b7c6a109b618ec0b786208d43170c15d8899097201b44348b0b0c83026422c459f8f8e1ce2160c2c10b3e23441d787e911f201b45b7825116e61a94595459f8b3e18ec0b78bd911fe2db20b7c63d02de1a8231dc2d50592314a2cfc5c30f8e226c44c88c310d21cf439c863b0dda0fde45e885507ee116401980b485830b0426d82bb0fd22a8c1138ac089b72a7c578867f11ed0b0646882bb153e0b2c57842bb87de1f1c44d84b9100a230c572862314c2261496c419194e629341148a6c807b08dc11a8633002a1bfc438402791fa00f40138fde822712c43e886650cda0044206854d115614b408988fd0dfe136c09ac01d10e1044e3368011071a56f431786d511e900f632088fc80431f441e581d503a2008415292b3057612c4a0a8429032200f2010c7d1079607540e880110042044c2148531026a493c16082ba826b4acc23f83fd04f22c6cae083be822712c434a840d0a56024637f80278b3e073a010c0210fa20f2c0ea81d10cca19b40088141004e10a409a817302260a8c15f82bb0f6a02449274113885219b400882a9231e065c0c8854d007a1ccc45b86b50225064620081df11dd04d68ea869507fa0d042a640278fa21994336801109621a54206852b0dfe1d1c455854c804331cc336801106fe008401384b1085214c409a819105830a8c94d4027a5664d9c15191810a56009c2cf862880430dfc3e8878d079607540e886650cda004416084b1085204d42a68ce705761494ade918f00410b063e893670d2a4604295854d11561bfa031c0630581244688284551d29243e70380d71d152386763908d08964242457c8af22211bc603688fa8beb) (q (ReplayFast.packedGroup 6 0x1a742e0867f186502269f98089026b164c3804089908a2304453816f03810186154804f237e46f40308655011202f4178828a81cf4d249ca40b998fa318c63c822d173d01ce0fa91bf298a15ca034c063000e4d0c67280690282196c8ec4069800e204c0308477253501868df806080c7001c9a18ce506fe4e4c11b806306724a6a031c37f000e4d0c6729393046e480c3d5801100c60a9c309832b0eb2085c8de93f506c232cc267805ba64e016c0d1932704961a3a031c37f000e4d0c672939306d5018690187ab055246f4a62865501121ee2013c2392535001e003931907120e0c67287dd004e31cc089836a804f001c94587af0f56004498c838904e21f74672838305f2150c0c18539004e10a48c080630b561f7403093f50c264a6a030d53309aa084c21780ed054e01ea013c5390a864c6494587ab03e6514c20684b1090a1f7417c85ab004e4fd423886130d9a03b41098c6118ea31bc1168b9c804f16ac3ee82f91afe54cc472811104261b4c217882b01da026415380271d15001e008800700c201a467b82710caa0cbc8c6406980221e1c3c58e7907961b2c19781d103a607541df923107c60f5c15182a50ea2466c034804f05e20e3a030c0070c1e00440398cf704e24fd432a833906fe032425892b300c24a6a039c00700221e443c583cb03a201cc21488b90ea215341fd852502e6464c0888e6f216a098c8b34073800e1e2c1e581d503a607440f187870f221994307801106d212c43a8840d00e6179c34883e30c6e101445b809f01ce23f438b84df0e12143c27d842b0b52464ca0184850f221dec36c80b90272017c0a28135172e2f445e58bb7175e02c40c94135890a04d45e98575094e2e5209cc6d90ef602e40ca81a1027202640ec8581193a33b4655823d16cd07663c885011d160c3476b41a18b1a04d20cac485028a06545cb82cd17b1065609a8bd30aea0b345ca4145827229dc2638a4c8173121444a829f20c604d45cf858118ed01ce33283bf0dc21b2436295d4800f001c05c861327ea0a9c03981450a6216ac03d41458172001c03984290546223430995610cde4fd4153814502e621940ed8284828b111c0ab824b0b6d02e60398429017231cc065d507253502e60398429000e1f7414680cb06fe02e429883fb0a4a05cc0a085ab0426065205cd29b01960e14039854d09be0dfc21480070fba0a341b48357111a0a940ca8445271602e4076811d251a05140d082b501ba21cc46541a183b24e549e9878514e22ba41748ac6832b090c73895fe819701cc064c42923024a6a039c00700e60dfc1c280c90c260a8c3ac866f27ea558406589092645032e67284b105464acc3098221001608e400787dd05fa2d343098221001e1f7433786512ac24fd42a688fd03b6240440b936c819301cc25880070fba33940648c7301960fec29893a125360d5c11c84752995032e0648c7300e6001c3ee8ce525360e141bf8357047211d42658017095e1372064d29b000e339406482390bea005443040c980e60d741ab800719ca0d6c1c2837f0962004414692b30d2a4dac152827901920fec29893a10a5605042698680819312c495982690d2a4dac065848500220da420688fd0a9a14ac0648195009e068436e83c30a1906562a684df050604a415d82d501720d12094c8c1028a06540de40c9804203b408e8283028a0764240939480e712c424280070fba339403985370a620e3c09482a70c260a8c3ac832b0cde4fd4ab092b30ca2032447e81db25f2205c08881a30422017cb10882a82df18f422941298a6e0e3c1d78531096205bc15981fb04764bcc09440738962001c3ee8ce506d201cc1c787550a821d1c2ce85ab26a619bc30983c901da470417c82fb27a231cc00e942310e208dc10743c9811a58841098605246e575c9b3407380e60f24151832b00e90f260038ce500e60ebe639836b846e4a6a1a0c5a70e55045e9fa88fc80e71e342a6800719ca1f7439884b1090a00441b4807302de0a9c30982a3065619bc9fa95612566167406488fd0786076c0ee89010406045c1a08bd70c76136a1a0c1a30423092c1248e76822f045c25841a3a09e418481c8f331d6a13120b7c34705fe007400b9423047604a69b3886080e71e342a684df096212140038ce506d20474141833700e608dc094407386020a34959936704d20a94112816f042201cc0f381ef03d62c22039c3010d36188c31e848900e6068c539421184220d041808345922208ca1a0c2d505770aec5ec859719e90aee1ef93950b1a154a108c69b0bb2188c25c85c903b32bd42cb8a7282df05bc0de81951faa4414850419581ae06520dece69220a387a0cacea504ae3c420b7c69b1182188c31e88111ced04a619b929a823f009c71d8f75061e3d5a089c2a30c26004436f8075032a0bea013ce3b064e0c548674021956a2abc5358cd1154d001e3328021004e10a4003862d0d2e0ffc87a8113004e001cade802108521994a8f83eb0c5a19b400896050d2e0ffc23990f502de4a342b887b50cf61edc3e883cb03a20da408f8c4b0a8216942b784b32b2e06f4222821102521dfc0ec4211892a124c56d8a7515ca148c53041bd837a0d1430288a8837b0f2415a8486823f1f441e581d303a2078c1b4854d071e57041b382f3042206f422284952716124c08f4211853e) (ReplayFast.packedGroup 6 0x3a4003853525ae02a433a80a1027a111402e80970036511430887d1079659040f18369071e04ec222889502920a7c16c95f10b85017644a845f00b903a629e80070cea59041c7836900360514222813d112a14d496b80a900ba025ca2285310c2203a409dc13b02e70d5c94d40e9888a03a202ecb1317ee01745fc4145800e14d496b80a181da02841c7835700364a6a09dce7911a648bc09d40f780ee070c6098bff2a62305a063c0c70926125454640c79516125c61140c5852a0a5a052c309061617a2050c0a1043a02943188f1a814b0c6c18c8f2681430d0c4368ff5064e3c62040c7ad115501660cb84550df500260de88870fd9001e0a28ce50fba1b1c0408613054619bc32880a1243e0884a2e80070016003c1e283c727aa07440ea87ad074a00243b7823900b2207a050c1450102184c33786512ac24fd415182a70d8e1f74906828d00220c0465b8217003602941b4834506c20dfc19580c701ee12140b980c506b64d6c1fd83eb014201a40c6cbd704f503de30c8ce5046e006c309866f27ea1b1c20b95c509f210d40db80f717ae1d140ec82d509b502960a280810c2655849fa920d078a0754052848504e1029604081450c264fd415383c503a207543378651196e006cab0920d014a213c1d785a70ec2210485a825f1cdd029604081450c264fd415383c503a2075467287dd001232dc00d95610d8e483400888fd040606342279059103d02060a286c7241a09d41a2861107e219bcab086550552508ca008047014a0d941d880810bea21941604275828a1b1c9ea8274828b48340a2964084eb006c28142318302006a051c50324c6028a10ec31d062e0c7c7bc41979d323b8c76d84611dc105160a28345243e05143e88361068a18440cb8445043a03b43c488f3083a1414941800b001e0c9494d4197828a1f441b08011068a0bcc1c18417083a102c20d8197046218143ae42318c22199435382310b36141413a854d182a1692118c8ef046217ca074c895053e1f1c0749559113612e444483d318f62cd49eb851f0aed0bce0a282cda6320e3a0a2d20d06fe0e241808361068a0bcc10e82cd054e0a8c19581450c310b363e8879306fe0e241a28347250222441df421d839e1f44242821d02e5051627c95bd0fa20f2c0ea82bf039e1bfc1468417043a516c0db830f11a203dc166814503210efe3e881cf2b7a1bfc3c98665068e4a0400e9423082e106c220821d02e639c41df42f386fe1f44332836100220d143088789078657b427f834727de1364acb85bb0d260bca1e1c7d10712199400883450c221414205854d1156560c29641ad8c7a06b2179c6250c5e4a6a177c011003a005c177942305d609ac45b886084f7165c179404b801e012caaa420f8a82044420e840b0a96083c23d8172818b004465980c502e5031e3378ce50fba09ec0638008877f42d4854844d1d990316062838d10c9015e166805681b3390c06c8ece8763004420483d909610c3e1d7886502e642e483f90a92166419c1879028875f102435f43619b060d121adc0110fba4fd42168172864b50dc2f3943886170c941858a82868b0bf4003431380f63f7c15442fd8312006a17dc07900350be603a83a50ee20bea003d20d000d0bce2c08cee85e329941dc8a4c85d32abc55a8a6b045a2a9a170c61d112909161228a4c856b0ad440642bb9ce6092482d4153849208fc70e401385e6054a003c2bb0026001a15dc0070c120a3498c93430fa20f2c0e881d305c20a9c152942324621d5c15d91d72486189431386ff0b361084a01821d02e607fc1c78589279507fea11830106fe087c2ca834725e6010c0ff81fb101e137c12a831285c31f44003860905761d5c92186250c4e155421086ff0b360874b0d807a859b06a40d58e8685771e1c3be428b850a133437484491bd90a1699382550bd109e684990b9064a3f42138c86502e5091653b8a73107229b2003d20d000d07aea8082e082273d1c3b98e02814309142ec80a104e207ac13c849902262f2a13cc1eb02262f32138cb0909322c2a121c5f90486377c02f806904c6069c746424394da29bc5398a79149a161cabd423d979e2c345f08bdb029a56220d3c1a703563dda074cab1097203a2108c5f92a523d2c70582631f4d03a653580e9155d049e09381931ef1083e7cc82010bf1076681790b704a239020e0c3b114c506867b88f391ea63e348148f96832b110c5f083ad1771064e45983ab195d05be5d98a77161a2f845ed806d2ae9051616a84f4827329bc0c89620822701b45ac40a194e229340508a7481d307a42e44089921e3d22039ca71149a4d245394069908a377c02f826311b5018e0e18bc12a962ea2030c2ed10c1016eb10845304ae1bca003c0072686480c67287af00c20e0c02d82a7054a4b341b5405b8022001c9a18061071209c41c187dd19ca46fc8de94c500e602ec06094412536184c3ac811305f22404101805a803f07b400f4061800e480c3d587ad26861f74672881300c601841538613054646fc8de92bd298a02f41d2838f044208e40078bb080c3001c031881300d20e3c94d800724061ebc03082a5259a00449a182710f7a33940fa8813051a0da41ab8a9d00ea03b424284a1112a505404484df0a6202e438c81450c7a04e4326869d089219fc0744145914e168209cc63d0972))))) (q (q (q (ReplayFast.packedGroup 6 0x198c0138543001e282c1c786a7265e07540f1801b0a6214f414684850d5e127c20b806b00420a9c1529545282a03b403a92b5112a02e4174804f0a3212cc02580d902520b24460404f89be15c427b8129059208cc8828fbf1f963f4c7e790291f8d008600880230cd2198c0138543001e282c1c786a7265e074c357806b06ce089420b849f090a0d2c1b481d503a2078c298853d09be0a340738021041a0a8c1108075256a0034014843f022a013c2b885190966046c2b8801b264e049c16481930b1a04d208dc571112a012c993858d059230ca027c11b0036013c09382c9032a064c09a92ab0756310a09acb9b075a2e4208dc01b112a04a4164811b0bbd04a65c68c33185a30e404c85f08237046c5d088ff1665046eaac889b1046099c0368aff16722cbc34f9384822b006c17481c1022a046c093c04f04f622bc18a8e4904c6434208dc2f10326506421b404f87b6177a010c01b009e0aa40768269231e225401085190966012c1428dde8043006c26f828d0ae2169c27b85610236153c010822f023e0b245c68c33103230b41d98c38823f08cc88287431d29039e2a1801b0a6214f426f811d0a124bbc27e805d087e15a405282e104fa04a206cc0e70b2e3212035c6b10d56103443f405b840200f601e80d8804f008c013806b030e4cba02bc68d0395009e02b80230cd2009c110800d001e4cbc30c9043241a16ac0e987db002215340d1930f0d124a3c03d405780461abc355806b001e4cbc0ea802705464ad430c9043241a16ac0a080110cd2198c1c786a70fb6006c1b4840d10fe01d402b805b023e336c3808bc70dce049c0ef405b8282006c10881c080af16ac09a805705d201a41648b8c804f01ac007920d00464cbc0e98011071e016c3ed801b0cd215340d1930f038a009c34592830816002c87a815a834718fc20886a9105d009e3ed82df261e10a41eb868b0806009a02dc0230d5e1aac035800f241a16ac0a0932f03aa074c00886690cc60e3c35387db0036153420b840d10fe16440768395026a2124460805b10b501ae5058023800e003e2a081d70eae003c33681d70cd60d14941800b28a6006c3e586191896008c3da826b2535008e0eb800f0cd60d14008866d0cca0e7c2059283001a002c90687cb082e51c4645878d07ee166c37f8b23041d003e14f86690cc6191c3e9854b0036003c30c9283082e002c16f86b3004601aa007c29f0cd2191c2a5801b265e1e3462581d103aa090c151904304424ad4005800f25220be40d18407261d068e17b87d30c8e151c2d5854b0282006c29b86ab0ea6084c38081a300d24ffa121c29f0c8e152c625801b01921e3414f86630cd200443e986470a964cbc0ea8c4b0036151c1cf81d706d21214355850d04860a76152940111ba4a6a121c5ab0282006c14682a905b21c04121829d02510b660a0801b105a1e9c229405b88a6016c160c25704c637da14fc1d7068a322c3c6921f111e0aa214ec39d0b510a5e6f08e1b0896386214ac60f0e220cfc2bd854d0d92565213fd395161109ee4648f6a84eb1d04a0d422b8dee1e1c3c588b4835719840d5421d840e242a10bcca100350826348840483fb082432241df82820bd20e1c7cd0f3d06de3ed87968357081c30f41a783da08aa05bc011016d059e8508f49098a42020aac07506560f1c3ef83c48293333ca9d8a8b0922303207bcddf04c6069c0fe8ee881d31f4430340cb819610a206ec37d02cd031606287c1052d036e3ca8ef481a72fd45ce83bb18e902865fe8b790b1e2fda02ec00d2491015e02f96211739012e5cf8ba126922bfa024c05707d100f606e80db1be5002639386d70a5a1eacac1400780ba001c33a8859241a012c6c180070a6a00f4004854d248210a402c8d83015201ec6c19241085219d43e894bf03bd00260258d83000e00f428480a900f60174003867500961424ade809106f602a427e84df1b0614d4024803d114a1dec438922f002a09fc04b8301018e00241bf80d280b307ec2a683fb288100f690680070a6a012c02484b10cea01744528423081a00f46bf81bd2c8100f62068423000e14d40258049096219d402e846f2c820cb41bf80a1007a4a6a004c0a90e42002402c80e91142441475186151bc212ec75440e9908e06ac2ba8b82814314ac23a88e88097483400385350292017445284150cea00440258613242a580c33995a5060e194c07484290fa20dfc050879281d3202447e404b800e052402e88a5082a19d400880e90c22511418387d106fe1e4c28292511652012a074c05d000e14d40a480e906fe006c06440e980ba0d1c00385350292229420a8675090a108c20684b102aa1f441bf81b70a9a085c34a852b26ce23a46bf822505d61f640e180e901ed070e05485e30386087432b82a104e33a5412e8de6843b02a45bf88ff1509085e00388a500ba14d42118149037b0dfc1b541b78a621cc40a287b50d2a065e3fc929a82ab12c4211805d000e14d40a488a506fe4acc1b54145896a1432050c78f0f121fdc2cd405d800e19d498c800700ba14d40a4838f0cea050429e92a5095e004445287d1028a10549468531039e0dec05094730796074c1b3813b04710526003829c828b184428988ea827723a42069362814312c4925405d800e028402e40e98cba055412e8e0281434c6433a405da41a) (ReplayFast.packedGroup 6 0x3c00f832f08ea0664438833900ea0a94007850b0045009e0c68bd717ba15fc5e840238b4e016200fc00f06724cbc3c6837f0fb607440308663001e183c355849f0fca007c00884fb06ee15a4035929a803f473c3f9400f801e007c335800680432304ab7825504c6035c753401f803e0084011801b030206241a440238046007c3348216803f48340088023004e18fc1ca86a90d5e008400f9043054619a400780670742106c208863f0c720c0428d8a0b066e0cac01e8121001315342348008807b282c1b491970d6a004426f85430a624cbc0db81e303a207542b88203279a10ac01e82b5009222a424a805b0de22c2202dc48b11fe2d42024c2c92ace0aec02488d5172d01262e1889910d2116422b8095013203248f5403d848a022456a803d15c62a7c55e82e715e900f606d87c7299e4a12013c021003e0a8c906815500ce008c010801f20860a8c334800f0022018c2a1932f141607541b4833706564ad4013804900be016c242803d261e09fc344836f00da559c27c80d480b705bc03482c900b609fc0368e41082e23ea02dce3b00b6105c0b3406981922e5a02fc0691bbe017c03682c9272a1142024c0270046007c151800f0042410c0338063265e075495a8a0b06560cdc1b481d103c61f6c33480110092121498781c50d120dbc2de84f928b601ea024c54300e61f5402481d9032205ba039c5310a86127c20b80890a3212cc03980f70ba501ce039816e804f008c00f82a3001e0084821806700c64cbc0ea92b514160cac19b836903a2078c3ed85310a86137c1808669051a00442b895c509ee169c1c3930f090a127c2068089004e02c40408b09172e01b406ac2c911f502c65b78c5511460b246f34081907a19a4146809901621fc43f7883b10d2116c22c842b0f7615bc2f3861b0f661ec41128081115e238475d8ed50c061af416483d48163038c06f82c908a1009e00885c3112e22748f68679004e05bc06482c9016203940368b0105ba2c0a064cafd2a962e3a013c89d0cf2009c623809908622794164806d1655009e44e86791136230c3e380c9044a009c38b873d130a092c0708e3d034a37ea064c89910d2226c41d809908b61164215856f0eb60204470858b256e0b2462140818856020406c80d5006e0b2405a8851104a09cc20c408981122b8c5798a9f14e62b2452f8af515a21c640a6818f0ebe1efc0b040898b86226c41d808901b603241138a97045a2a92064c0c927464ea452e40db956e08b456140d99d0239f48148e8881ab180c7a183a71d85032657393a9158102260b78a6d149a236453440819db23c3c8148ec080c718642d5932f14160e240ea8369066e4ad40278701178e588422982631bbe2e5c1648a72809f15343ed8069009e121401e87d5085229bc2928112809f05bc09c804f00c5019e0108d670045013eb108e3b011213cc06d401f8042008c008804f003e18fc35686a90f420e5200fc0670a6214f4010804f068e008c3348011003e0bb41a9930f093e105c040401f8042013c1a4802306fe1f6c00f841700c34c3c16f868b032d007e01187db00ce14c4010804f068e19a4008801f261e012c0e2868b002a5004030401f8046019c29e8021009e0d241bf86290ae20d1c99781d503c61f6c298854305ae0da43318669001e004424286ab093e10342ca8545003a508c1778395087e0aa43d9875b0c6e09a4112801f0192035406c8b71013201b447f80e71be9036606c87bf119e323c5a288c500da23fc073c257052d03663b18cac81ab170c44d88971076210c06c80e71696324caa580d481cf063c1cd40d987321f0c06a834f167622b464640d599220b945a440c9847a03245e58b09175e05340369377069d03261f787c71136226441d88bb069e2e9c5da8bab16021e0c03681a6803f1a6c00f80c9157a297c57a80d5159103261f787c7113620ec1a78ab7119e2b0a00fca7914e629b452687bf003d02060ce834080d7198c35886ab0f420e543bc83e280cf008402783470692008c3318669001e0044997837f071248343ed81d30a9a02040d180c905da1b54033806a819319a43318081072a0d4c20085bb023214b2035c54d27ee14b420680c880cf102c296404f8042008c3318669051a00446c1932f14160dfc1c4920d0fb607440ea832d0506013c27e836f00ce18fc35784110d1a0e549e685bd28b60c4c152851b03fe1e040c68bd7177a122c53940678042008c505832d0cd200441b7932f03aa0dfc987849f053a0aa48c78058809f008c99781d303a21f6c010920d14160e241bf8669001e0044159854d0346013c639893f046a0e541a986da809f008c5058021071207ec97980110fb64cbc0e9800f241a15340d182831b06198c430804f00b30a2c02bc8c10bd2095c347404f83f601642e8843e804f143431b83b48043009c0118669001e00442a1801b14160e3c010804f243e106c27c930f02e60dba027c0210022008c3348663004e150c0078a0b071e1a9c99781d503a607443ed801b0a62013c152940128464ad402592db0d52015a027c6690cc61a9c2a1801b0a6214f402780130c7e1aa428e8395076a169c0db40138fb610a498781c500961a2c005801500ce08840098860809f150c00d85310cd2142497784af009618fc28e83b50625012e2148b57261d008600880230cd2)) (q (ReplayFast.packedGroup 6 0x1d44004854b003600542148009070a4604006800f25ae4a6a00ac0090042003c00680150a82108c2a387470f960e1496b80a900460dec0a08369002e20b404681eb2b7a16a200bc18b0b52005a011d2d709624a6c2cd86950c5d008601480158012003c00887d309521aac24f800d25ae00543308667073e12b42a082930ed610ec00d8020802b003424f84a90012003c2a087d30e8e1674355850d28424b5c00d8385002a030cb1a800b051205142658777004304440548056802b0e1496b801b009d00361c5800880174ad438382bc8013002c0049319003500260108009001e008c00684290042002c3c587870012183c007801507960f5c0ea8027082a1c42013c7910dee0f3ca7580a9089d005600684290042002c3c587870012183c00780110df20f5c18181fd0c9e009c0548014804f53ac1bf871480430024003400b8052002600680110012183c005868b0d520d4c36582fd0852009ca83802102420e3a013c0090016003c327860f00220e4433b40218f6e2d341b3815916ad002e004800d001e0044010800b0c1e51e438640218012003401087cd0df21acc31f82d280430084004860f001e51e4385853100b10086006930e80130bf4007800925ae009c006801100161a2c35480ca80171f34359863f03860b32004c2fd004e0044005863f0d52070c1698411072e18e418086670cc21f340068369001e4c6490684690b7614742a28793265e00240548021007a1c5c73c857103aa024493a8b630cfa4f3421d805100962c2457d8afd149a118c586404b82ae01dc0258a4f09162c62028c0a900a2091437880772ab501460ab807700962b54a3584e2809701dc0d084470492396c0d28df08017009c33387cd001a003c008842917921acc06595f50656002c025404982fe006a013c2fd004d00f63d087310535009e02d800f25ae012431f86090022483499781d100a21e6c329803d0bde009c3c0405b8092016c006800f0a6618243cd8653002200f4054807a80b7012402cc6ad0c7e003c3cd947906fe0d7a028c0490d5a1aa4028800f0f35014632a859d06ba146a025c36f0a4a2d5a024c00f28f200343ed8011261e07143458613019500a6007867480471bd443a400d801e02a40064015801e10544528011000e1e440269326801b005400687d10796483400381d5001e1054307800f00222294ad2804d11f9005e03b81eb0f4e114c5fa400d802a127c35586670cc21f3400780110242003400b838f0d4e12b437f945b264d003699781d5024212142108423081a0054254849f0d56003433386610f9a003c0088017071e027c0e186a7109212b42a886ff0c6e17ac483945b0149005e99781d5024212142108423081a0054254849f0d56003433386610f9a003c008837f253606ac00b8021039e1bfca2d805880431e2428488f0802f1f341a387a105a618cc1f181452502005c46e400d8cce19843e6877b001e0044afa92d7065647e4005800d00520c0419c837f071239e499794412772075495a88dd00a203a42a684f700422384857886f1e8617f401181a511f61ff412890308047379c1288eac804301dc01180212ab9008e03b82632446092473d80d7108e3cd482886ef14fe08a45274021a4c2092c6fc4015801e19d4024842308421214254849f0d621aac025800f28f24cbc09081d500b64dec1c7801519ce58d495a83570caa008c144805d01da0ba41458020802b0e3ca3c937b2842017c94d823906ae0d7400a80750b3a0a1a02fd4212622025c94d8239120e005425780ed2882028402b405ba65e0754025800f28420dfc0279635256a030c32a828900474b3c011404fa8420daa025c04b0c1e141c3f2404b801e50841b48011265e04840ea85ab050614c401e804b233258d42b094bd068e03b444a82e90172013c03b82a1013609c2027cb13272e2fda025c1bd071e012c587850d06ba4a6a025c5a70a9e16ac27b84df0506066c04b929b06ae03b42f5811e807b508433b865300790126007867508461084254849f0d621aac024861323f2003c33b92d70caa1944afa800d28825084a3c833906d24cbc1bf83890b3a074438a87310ada14c4013804e8093003c30995f5001a5104a108011007b4cbc0e88202803f16bc2d985b51971006605382531095004e24d90b71fa2096c844400f8026590400993190026003c00f80110f0e19940e4866b068a1e2c3078049013e1a9c1b694a7007a0adc00c83ca80931e1c33281c90f160e3c10e83b719cd007e00993190026590400787510022003c0098665003e012433583450f160dfc90683cb03a6142c14a40498cd60d14307838f065e1c2473c8c8b104e4a0a00fc0132c82003c009866b068a142c30c4013803e003c009847d0a821cea01ecc8b0c320aa200fc01f0026003c3c6941a803f150c0078703003e004c307801b007a0a9c051403d801e141c01e850b0026183c9fa807a807b003c29e801f0026183cab08219022d007e0078013068a142c48640139416003c009833b284e003c2878013801e007c009874f0d5a1aa409b4013803e003ca1382fd001e1d4400f800f0c1e4dec362814f0022142c2988543071e012ca008012803f003c008801f0c7e1ab4354857d0729007e17e920d001e0cbc00f803d05be0e8c0e8932e807b003c008814f072a00f43a887a8807b) (ReplayFast.packedGroup 6 0x36401680d280bb0ab4161845505a101662dd80590abe0ed42ae863500b9044e2118d0681c71aac35880e281b3003c9a280d881df02d4061d1af27f902261368109058d015e02b8cff04ca358202bc25b04b2344a016c1110186044c153805705b635a46a88d73014203bc680802d0b8e2074419807f1aee03e4a0a40578226003c08980890b6a16bc08a81170942330416580571889045e255811582260a9c15782fb04aa0b1a089c0890cea4d0c054411184de04442118d1482235914210826e821716d42d793450952127c0078c0c804b1e942d881bf039a1e642d78c1f15d6009467541098b6a16cc20f40f98942003a02ed3a100b9015e9a1934501ae334c02b86d081ef0cd4a4040ed8b1e07a445f91e903650386345853f0c8618fc34280e081d313ac00440e59e4a382206ec0dd00364f5417e80dd81ca4a6c074825f01b903a6072929b01d2039494d8e33048e0372074c26101b9039e36486ce81cb4a6c07280dd04ca093481a40e5a536389c722824f01bb011c40f40c381ae4c2a05dc10d0a2902963c88274812b059406e401d8a4a13dc26b801d0bf5019e15380668097012c004406780ce003a023c095268a011c82180a48047008c9a280ba80f7010c07280c3021601eca1140e5808602aa05ec0bd1539023e103822a804307a40104015811e005206bd34501ad038e3ec875281c300442b140dd8642518a02dc05b0d65036e9a2805a8197032c47940d7a686035c33a40d9868a4f0206bd3c12686195402bc0570cdd035604888d681a70294007408d8c2250aa044c08d0111033e01d950a80b301642dd40cba68a002450540c9854e02a2061c509027d02f605f8068817755ac2458495181902e626c90b2816f194c1b140b18f22141c34194792842193ca09860f02c6194414840ab804e05f40ba865e814f13cc2f040a5882e019a051c4fd2471028600780a8813f009c00740958012003c90a408da68a003a027c05f0689002e17e80950316002c027838f0a5e19443cd404f8cea002c04a94530fb618fc155879a8017025433a818b268a013c04685e50caa002a027c09525ae013a04ac6750fb64b5c9a28d630036025494d835d0b3a023204ac67501234d1420d8008811b19c40044089a68a02a2041c50d02c6274c19f4081a4ce53ba028c05103c101ee084872280f31d44a534075884200f601e821e80e71abcafe407180e201ec57d407180e62e1c0388079171501ce0398b8900ea01cc5c4920d01024d145338b8500e22e2c0a6806d2ae20dc46258b7a80e74834040934514ce2e140388b8b00e62e040a6806d06fa55c2039d20d01021f6c9a28a67241a2e140388b8b0f8607b42e4889b100a552c06e8b7b0a62020a038c07301122e24ad6837d241a2e143e381ed011a2faca60863d00da01c2044c54100e74d0c04680891712299c03687d1241a2e140f68073129602445c387c92c56226c44e88050cf206d40e3930d02d20dc4a698b7b0aae0ea41c04091a68602340448b8914ce01b49068b8516fe07b4323853717020244402889b0b0a170a048c14d241a2e140f6816925b2534c1b480b6811b4834040408986fa4d0c533806d241a2e143e387d12a964cfc5bd8083967e534a03ac537170101ce03980750a962e2203ac07300ea009c2a4848f170a2df40488a6680e72bec906807280eb14e40444073970a01cc03a8b8880e72e140c58073170e1a240418b7c80e701cc533849901220252039c1ed031619ec9a28075170e2e2431e8073260902265c0845d0d12027c5c28073170e022438c809514ce009c57d94ef1136230c31e837d0ed102265c4808d14ce009c57d8075811201d2046cb89170e02342a58afa813f152457d8689170e2e040c5867b0a8e2e2438c837d035902565be869516ee1a245c387c503de4c54aac4091831607bc04891c900f601b457d40918cf22274aac408980e616fc0488089170d02463e4808d14ce14dc5c0962f09be0da4098838b29a502360f687c9093258ac44e8679031601b498a91c916ee1a545be4089970a07b40c593450d12299c2478b7d016601b40728679113a07e2041d34514ce1f1c0369300810301cc5c2407b80f601e498c8b8a80f704845c340798ef61a6433a40758a822dfa039c493092a01c65c3934514cd01ae32987a280d3009c00d80f880cf009c00d80fa80c713f49a9406183ea0bec973405fa68a002202ecd7f0906076c0ea81dd0dfa1ca202dc4170011016610483b480af18441a240518a521b32025d345008f0d149d9403d82a638ba013d3d50a72152403c80270a8607c401e8417083600441c48383268647948e59203243e16aca718775156601c43d58047046a133c088905e808f02ec628856b0bba17b4a04403da68a0d14013c0790a964f0401381f102f200f402280aa807b07c401e8ab323c6011c1c1872d2535011e9a28534807b009c01e8389243500f62a4802702f207c404183830712108407581830a86460ca1a80ab008e14e4a71929b11ba08ec192918f0bca179c01e93190b420a2436680ed0ac2084c069402781f610840f880f3017a02ec95e80270266140a013c38901f6108496b81f10706009c94d403d8bb612da013d4c5237e1cb2011c511019e308a010c1e50e09005e1ac8550802b159421e400d9846309c58f93991801002600487570012))) (q (q (ReplayFast.packedGroup 6 0x1f8c01dc109022500b608e80010b6216cc2d78d8522f20434a3693a1005a4f442a48cdc805b0054000801f0086050c19a85171b09007e00a800128fe3502001c00309c213a426f801f005a013200fc01f007601241318d3a809300540008043009201ec07b8d8a8093005400082b905860cd405d403b802a000401d8043009201ec07b82b8809300046ec8d8b0c16129201dc0590009007e0288049002a00ec00081810846007c15c4051802a0b1c67e807b1a2101262118004803f0cd4a194003800621443f0801e800716c42d9802d0986130400185d507cd00b643c87e3003f4ff400f8109005a1084163401f8846109c162401580ba007c2e5801500921154028405988423532028c0591a9601ac02e804900a23764053807e80d70124000806b09de13a46e980511bb2020c68882651b2a039c12e8d5e8107108c02e406b80b2012400a84551a950146210805c803f0054035809d003e017404180510001020e00a8049089601646a281a51b3901ae02e85b50b5e2ef403584a114e501ae00f8001019a00a42d785b5177a127c02e401f80ba005400f9345093e16d42d78bbd01322b4200fc01f051a0004035808e803f017404180270942016402480150b6a16bc00f8bbd16a2217422a81251a95020e00a85af001e211a02cc00100b2022c0418087011f012400a844b08aa3712045c05900ba12a42558049002a0004225845500523712044c0f900d5016602e80590029020e287800080bb005402480010c1e01743c8844b051e4fd43299345001e1a0a02ec04907c20172024c0150092020c044808f011500a63c88028811f350429985b50b5e026c0478bbc813712842d7808f14e6026c07c8070811f06946cc408b810600542d985af01162f2c00f84a101322b8a045c5b50b6612ac24e8bbb01322b3a044c41701070b44000807da7d60b1c28586190836007600e82ae80a3183c0858b5c80930004024851705a10126024805100fa1094683407d80a200046ba825523ee3552024c05100fa36c40418d5504b601246c6408380020cf49f2407d80a2046202cc0010a1e183c329807d0ce603e4007843f004e07ea028c517000100b69fe81091a250056000802d1a2e005428b8d26809b1b0c08384c8802b00040168d170a1e0ab400a842104ea34d40a78d1f197a095c68c4015802a0004307802d1a2e143c3c887870f1634cc008844909c234ac6988653119a50349f385bb0d221594045843f02ee07ea00ac0010c1e00b468b850f055a16d42d7804d281a1b2429380590f221e1c3c58d330a1a0044224838d1a56022c65a80150b9e014202cc02d1a2e0004a06850f0a6e4fe2026c0010c1e00b468b850f055a16cc0448d2b0ca6016404787870f1616e4008846f0e3e16ec360850d010632548bc804d0c660cec6908d1b069a348a047c0010c1e00b468b850f055a4fd438986b106760f1a02cc0010c1e16d42d985af014a172c3c886ab0d5e1ac450d85a3196a01646654089800200b468b850f055a112469985cb010f1e442d5402d810e347c0448d2b0ca60004307802d055a036411f8d1b04ae023c5188d34810f00b426f800109f634c4a30887b112622043ff8105014634cc0438d27006e16c42d78d191a4a06a42cc812f0ef60c3418c8d211a461d4490e40a3805a141c0004089805a000404485071a65022604384491a4d021e016850b000100b6156802d011234cc0518d29010e349c27780a681130ab404484171a4d022604484e91a620ab400080ab8b961b243c882752826202c355816281130ab40438d27011233ec0518d29084a34d4053c0c3297502260448d29014710341564089810e349c15681090fc22144a5d802c810f105c1564085881a369a019cd7504c600ca03fc40d1b7501ce043808500fd00ce2108db0806300bc01b8cfc805b108469a4025808602acae7401d84ba0b12000c111005a034c08f811b003a00940008033089601f43728dc30ca647343398dd50c263574211825d1a1d00062da85b31a62139c3728db3000200bc43c8cfb0fc6103c1f98d28804b044401680d3023e046c012801d006200246918421084634d41328cfa806316d42d784ab0942045c60640258222034c08f811b005a00742da85b10b5e00c4329807d0ce6184c22a802501ae12ac2508cbf181a156c06240258ca6108c20a80730012022424e80250ab6376468882651b290226258808b0a7a14cc2e786cc80fb16d42d793450216127c254809b15a100c6088811f0236112c01680d3003a00c408a810a8063044408f811b089600cc0698d9d011202d44288857104a20840188d590c2619cca22864b1ada0a6403e839300e2361c0d288348113034c088811f023610542798d45014614dc9da8006803b0ab401986e504ee112c1478653014e0b14044800501de13b4161855b1b92007421d8737279a1052053d5fd0f3618fc3e682d30d52160a044c0330dca09dc225828f014e13cc42887e101de0b142138411011103be01980ef04da007422a82c2823f04442d884170836107420582c5058e09b49fe885f10fa360c002825d08f20abc392827680ff35ac03f8da882370b4421084230233219c6d8411780ee347a08ac0771aed03660c580770b6a16cc2d786730cee1ac400880d90ed616ec60484a3183103662da85b10b5e302c2518c1e81a7) (ReplayFast.packedGroup 6 0x1c2003c03300ee0044006800b184e000c6008373241a001c6148071002e007603b8c2303d21f1c0d78b1e802f01dc9068c23071256c45fc4007802200340058003006639e498c9343071e0cbc0034003a41a00cc03b8011001a002c613818517f20de400e8147003e0e0c00b801b0842000c01e401f801a061400e8147006601dc008800b184e2fe41bc93d52c82006c6148071077220fa00ec03300ee0044006800b184e06145fc8379241a037400b93d52c82006c6148071077220a200bc077030a2fe461183571cf230a4ad88070801700cc0c58121003a0c04505838f0016005c73c401da41a1f6c09093450316007c00e804c803f1f6c9a28033031601dc00f8a8f059200745f8401f82424d1403b802114fa2a2c0c2801e80431f6c9a2818b00ee0b24036802117da17ac0c28be51416173431c805a80431f6c9a2818b003b282c02d87db265e0744070400d80ee01c402180a9008600cc03b800d0242483400e8b21149e2c5c58e804d031e1f1c0108b19016656e444d88c3122e01041d5826304be282c589819f06fe2c52010c49f26c5007600687db0316007424f803b0d65007603b8043001a4834090801d06fa00845408a8b000a29fc0288a7d06fe59041168a9080a31f1c09183ab0e1d0086906801d06fa01b401087db0316024402d40218242006c04c8de8803b04840108033031601dc5478c07184a304403680b31416063c1de8369003a052c0a68c03183a0dfc397889503ee0eac0b68c2b10061bfc8f3815d1841013603b8b10801b010c03b94eb180a003458f81f3241a308c09d8149009a01dc5468369079a46143e88c28809b07cc03b8a8d03ce00cc53d8c2302921f1c2e4889b1076230c02683cd0fa20904614404d806629ec03b8389070604f4600819f04964f7a006c07700862a340198a7b29d6057c1be806d003600349b18649241a308c0a487c7009a4cfc1bf81230279007600e9474801b01dc6028a7b29d6062c2428051057e09a4906815f00ee308c00687c722fe4cfc614812317f201561bf964080a3121453d8077015e014461187c72982320c8d94051890a01dc54681e70132037c3f8880525b214cc60d404380ee4d140b88077268a30140fa85bf0086024c028848500d20304011405180ee4d140768050808701dc9a2805517de009c58f8033184e1f1c0f28c05031e0ef400d81f501e603ec05780c1090a4a2460785c9009a306c44b886b08da0fac9d0842101ba4eac10d8bf902f6048c031804280ab01dc9a28c0503ea062c96680bf04d206e4028d3431851013603b8c010452309a024c07729d9011635e83152915010e16080e4806701140eb8043031603440eb8385006501163eb83c7070a036c01980439026003a019c8a50316105446b80dd046e1c1c01980e8807702445054035890a4c3a019c0d7259900c685b802d84ca3902014c23901b9007e0028a7e8003000440a401d80021f9a002c7c7149e07b40a583750e36001444d85c50ae200545488071253e15e45428a890ed60f9453e812302d655a440086d9106e0dec8ca9534802b0f0403840058e360dd40a587c7100a20ec461939d130a0d42001c077004601840634001800210440008003084209b2000c003000a36f401980010cb100160198001081a0072000c0030002007c04282d08003081400a8001000a0a9c0584005806600ec016803100060014014807e800b0ac402a82c3006a001201dd1f7000100d62ff8034805300cc01685ff0062000c014840d1a86366c6c7803582ca0c6427781a908d500b6001802c8067000c0198d09081a0b1a019c0030826108c136403180020054022884c805b36f420682c480530054021800101920cf401380f101d612fa001c003005a35f401484231a1e098c2108dd4805b007c0168029007600cc683402d8052108c0148421005a000468980311b2e039c6b082551b0100c6689825f1b0100b6016800109f61b2431c803b00621c4401a875100ae354c12e8d02806300c4000804d009233fc19d825b1a05013601893fd0fc2214400084fb00520f4412e804d1a7213bc0558d5e809b0974018800109f600a400a807b021e357c2248d59282a038c0444031a7fa1f8442885ff0002039c19e803b006201241f3804d04ca34f2026c00109f600a413284ef01563652024c00109f600a467e80a709de02ac688403b884600a201ac223002900b6307800080530004307801f05a200a417d8001005a0b0c008800f016100b617d801508920a3c00780ce80530004001827709f6007c1f584290e9a4fe4000874d0f161e1c06540038006007e000841700f9000e0018001003e3504287802c803f007ca3088790fc6000c01d401f80060b4400085af09be00b400f810509ca36bc2e58d9900923614365804d0052108c01d8d0710c6217c015882110fa13242ea80351aaa50a41998d8d02ca2cca01ac059042900a600184df005a007c00082d1002a13946d78d9900923614365804d0b9604142da85b3004e01446aa8059005200d410a881d0fc220cc43b8073099256342eb8d0700a60fe2014c2d1000218046d886af005101660008011051a02c2028c0010d9616cc2d7861706661c4429d8c78809b000419183191aaa50a46c640498006013443c87e3007700ec168402d80060b4425983eb002a01ec016804d10f2)) (q (ReplayFast.packedGroup 5 0x5401b88570fd621443f08011216e183420890a700a601bc023800b217242740098e410822429c00d87fb005612cc6bc908906420254126812b020203fc81781e7000247ac39983048003014c2eb86b706aa0fd429080b31112000200ac013008e106c00a401b805a214c0098e411fa200c412e801a806300e484e402d90a6004c720802b005a42e401b80470062422201bc0b5213900b600584fb0d92039c016802100671d34a0940318836099485b402da086113c00584fb0c31003601e805f23ad002e0188f45005a0034009800b11c500c601680310026238a018c0132166003485c802d083600c400c909d09ce10cc7e89105051a0352004c41b002603ec0048018806300b4009803100321d5c0c184768063004c01e402da086003485c802d1e8a004c01890b3213a139c00890b708ce4224849831b0c1a390401786bb01f602d4733885110620dcc171907f001e0cc2018c02d097a3d12016c00d005a002e20d800a805b004c00890b6804f004c00c400d8026009c00e8f45008e238c20d800c804f004c7209089003200c4126874d205e185c18240218026005200ec1830039007e08e8fd10bee0c44844807920fd006e20d90b680270bf420e908904623d1484e8427216e007c83f801321721cd40224013884e004c01f801b013e02b200fc4270026007ca3d90b8803f42741188f45084e42dc2ff803721120c8439a801b02be1bac2a1853901710076287833b0281005e0d490928023011c008401580624222008c02d21110036213800b0e9a182c01e809124c5002e30490b92166109c720909d0c06002c0068047007a017c931400da13a42cc27481051c820254844400b8e661d5c2329088800f003c0464005882e028420d81f526864d1406e8ce50179000e01980030d32001c53d920d00ee0b54545800b0c7a0b5403b800d14fe0dcc002819f10b2231c548889f0029003603b8055030a2a44540822d00e1002e03b800305aa001c53e800b149e1a6453d8379241a2a2c31e8071100e150c024400b80061a640038a7b06f2483403b82d5151618f43e2818b02be07b40028a7f00162a443e880710246540c543872f0a1a1bfc3b68a89291e2a02005c007241a01dc00182d515161a6453d83790c7a1b8c2498080800f07d41e29393000e0894013800329d24d0c1b4920d00ee0b2c5f68bf117e618f41678be506fe086c5f1800b0dc61214040400b80060b2ca838027003607d40c58077156603d40328be7091a39c2003c0270006006c0fa920d031601dc16580dd17da011c0dd8be7091a01d2001c03300ee0044006800b184e48340018c01000e4f54b208c29003a) (q (ReplayFast.packedGroup 4 0x3c06a8003009602840038611008e003c004800b0d121a1c01180290f9e025a005c003001e012c0238611014200d4004c885018d001e0058003001e012c2428bc902a2001c23f80030096003c308802322ee0022005c003001e012c24280b7087100260238096800b003c001d3c126862e9417d804f082e001407d40018006004c0008011083642740068009216a13b485c91f7003a0062004c00d00160094008800d002a0022006c0110836427400084df00163d14b1284f321721b240194001802200340008f45004e005603385ac801b004c72080011e8a106c84e802f00160f7423390b91fa200e442b8821212609e46b785c7220a3b34833828d01ae4642000c0131c8200040b29089008e004c720800102ca4224008875708360032008c0131c8242dc008825d1fa100060098e4100023f443a5801f0016004c720802b00361fec0008fd1023a0054194812d020641fc07e812b002e1b54105803d003218ac1ab830305fe48d414081b0802f002c27b80172169007e0008fd10026390412e8609216d00560008013002a182c3ae4015801613ec000801b0ff6004c720802b003e04b4081907f00f20062000c01b0ff6004c720802b0016000427d86c901ce185c00a87110e9a008200ac301066604b4081907e8003004c720802b2172) (ReplayFast.packedGroup 0 0x9641000a19d45058001a41a000c003800f0096105c00040078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31631 : (runProg 6 (evenMask 217) (s31631,get4 s31631 0) p31631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7247 u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4510,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),Z5349,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2545 49),(R Z6737 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3706,(R Z7497 u88 88),(R u65 Z221 65)⟩,⟨Z1064,Z4787,Z1064,Z1064⟩,⟨Z2028,Z5581,Z2028,Z2028⟩,⟨(R u63 Z2820 63),Z6888,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3988,Z7670,(R u1 Z411 1)⟩,⟨Z1288,(R Z4908 u78 78),Z1288,Z1288⟩,⟨Z2169,(R Z5975 u88 88),Z2169,Z2169⟩,⟨Z3006,Z7012,Z3006,Z3006⟩⟩,⟨⟨(R u108 Z606 108),Z4266,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1424,(R Z5082 u78 78),Z1424,Z1424⟩,⟨(R u38 Z2357 38),(R Z6391 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z7131,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,Z7287,(R u65 Z30 65)⟩,⟨(R Z914 u84 84),Z4668,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5410,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u49 Z2598 49),Z6761,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z285,Z3763,(R Z7527 u88 88),Z285⟩,⟨Z1093,Z4810,Z1093,Z1093⟩,⟨(R u100 Z2063 100),Z5650,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2882 u54 54),Z6910,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z470,Z4048,(R Z7727 u94 94),Z470⟩,⟨Z1304,Z4950,Z1304,Z1304⟩,⟨(R Z2212 u44 44),Z6051,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z7047,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z677,Z4318,Z677,Z677⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5111 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2386,(R Z6511 u94 94),Z2386,Z2386⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z7344 u94 94),(R u65 Z65 65)⟩,⟨(R u20 Z972 20),Z4716,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1922 u102 102),Z5450,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2681 100),(R Z6799 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z7563 u88 88),(R u79 Z335 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4836,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2104,Z5832,Z2104,Z2104⟩,⟨(R u49 Z2929 49),Z6945,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4108,Z7758,(R Z508 u78 78)⟩,⟨(R Z1336 u94 94),Z4989,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6131,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u108 Z3100 108),(R Z7085 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5174 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u44 44),Z6603,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),(R Z7191 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7394,(R u65 Z126 65)⟩,⟨(R u20 Z988 20),Z4748,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1983,Z5525,Z1983,Z1983⟩,⟨(R u118 Z2781 118),(R Z6838 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z376,Z3883,Z7617,Z376⟩,⟨Z1248,Z4889,Z1248,Z1248⟩,⟨Z2141,Z5855,Z2141,Z2141⟩,⟨Z2977,Z6976,Z2977,Z2977⟩⟩,⟨⟨Z567,(R Z4168 u78 78),Z7814,Z567⟩,⟨(R Z1389 u95 95),Z5044,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,Z6223,Z2330,Z2330⟩,⟨(R u63 Z3136 63),Z7109,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4448,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1712,(R Z5192 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2528 113),Z6714,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7219,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7253,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1845 100),Z5391,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6745,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7505 u88 88),(R u65 Z232 65)⟩,⟨Z1074,Z4794,Z1074,Z1074⟩,⟨(R u38 Z2033 38),Z5585,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2840 127),Z6895,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4000,(R Z7689 u94 94),(R u65 Z434 65)⟩,⟨Z1292,(R Z4917 u78 78),Z1292,Z1292⟩,⟨(R u108 Z2175 108),Z5995,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3010,Z7019,Z3010,Z3010⟩⟩,⟨⟨(R u108 Z611 108),Z4288,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1432 96),(R Z5086 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2361,Z6423,Z2361,Z2361⟩,⟨(R u118 Z3211 118),Z7139,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7308 u88 88),Z35⟩,⟨(R u20 Z925 20),Z4680,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u100 Z1867 100),Z5416,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2623 113),Z6766,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3774,(R Z7539 u88 88),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4819,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2073 100),Z5694,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u118 Z2886 118),Z6916,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z478,Z4060,Z7740,Z478⟩,⟨Z1308,Z4963,Z1308,Z1308⟩,⟨(R u108 Z2219 108),Z6067,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),(R Z7054 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4340,Z690,Z690⟩,⟨Z1505,(R Z5120 u78 78),Z1505,Z1505⟩,⟨(R (R Z2399 u78 78) u102 102),Z6539,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3247 63),Z7173,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7354,(R u65 Z69 65)⟩,⟨(R u20 Z976 20),Z4728,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1929 38),Z5490,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2695 u84 84),(R Z6807 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R Z7578 u94 94),(R u79 Z344 79)⟩,⟨(R u20 Z1188 20),Z4845,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2109,Z5838,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R Z6949 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4120,Z7769,Z512⟩,⟨(R Z1340 u94 94),Z5000,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6147,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7091 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4376,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5178 u78 78),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2479 u44 44),Z6627,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7203 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7407 u88 88),Z139⟩,⟨Z1023,(R Z4753 u78 78),Z1023,Z1023⟩,⟨Z1996,Z5562,Z1996,Z1996⟩,⟨(R u118 Z2792 118),Z6844,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z380,Z3894,(R Z7640 u94 94),Z380⟩,⟨Z1265,Z4893,Z1265,Z1265⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨Z2984,(R Z6989 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z587 u44 44),(R Z4178 u78 78),Z7829,(R Z587 u44 44)⟩,⟨Z1394,Z5048,Z1394,Z1394⟩,⟨Z2343,(R Z6295 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z7117,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1763 u102 102),Z5320,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2532 113),Z6719,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3335,Z7226,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7266,(R u65 Z22 65)⟩,⟨(R u20 Z876 20),Z4644,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5395,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6750 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R (R Z7514 u88 88) u94 94),(R u65 Z239 65)⟩,⟨Z1078,Z4798,Z1078,Z1078⟩,⟨Z2040,Z5596,Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6901,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4024,(R Z7696 u94 94),(R u65 Z446 65)⟩,⟨Z1296,Z4937,Z1296,Z1296⟩,⟨Z2179,Z6015,Z2179,Z2179⟩,⟨Z3015,Z7031,Z3015,Z3015⟩⟩,⟨⟨(R u15 Z622 15),Z4298,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R Z5090 u78 78),Z1447,Z1447⟩,⟨(R u38 Z2365 38),Z6467,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u118 Z3220 118),Z7148,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R Z7314 u88 88),(R u1 Z41 1)⟩,⟨Z961,Z4694,Z961,Z961⟩,⟨(R u38 Z1875 38),Z5426,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2634 113),Z6775,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R Z7545 u88 88),(R u15 Z308 15)⟩,⟨Z1151,Z4823,Z1151,Z1151⟩,⟨(R Z2080 u102 102),Z5707,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u118 Z2899 118),Z6922,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z485,Z4072,Z7745,Z485⟩,⟨Z1322,Z4972,Z1322,Z1322⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6079,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3068,Z7062,Z3068,Z3068⟩⟩,⟨⟨Z694,Z4348,Z694,Z694⟩,⟨Z1509,(R Z5124 u78 78),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6559,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7177 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7359,(R u1 Z91 1)⟩,⟨(R u20 Z980 20),Z4736,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z1937 38),Z5499,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6819,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z356,Z3874,(R Z7585 u94 94),Z356⟩,⟨(R u20 Z1195 20),Z4879,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2121,Z5842,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6956 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4134 u78 78),Z7793,(R u79 Z539 79)⟩,⟨Z1363,Z5032,Z1363,Z1363⟩,⟨Z2302,(R Z6179 u88 88),Z2302,Z2302⟩,⟨(R u108 Z3113 108),Z7097,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4408,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5183 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2504,Z6651,Z2504,Z2504⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7208 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨Z172,Z3689,Z7446,Z172⟩,⟨Z1038,(R Z4762 u78 78),Z1038,Z1038⟩,⟨Z2007,Z5569,Z2007,Z2007⟩,⟨(R u118 Z2801 118),Z6866,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z394,Z3950,Z7646,Z394⟩,⟨Z1273,Z4898,Z1273,Z1273⟩,⟨Z2155,Z5868,Z2155,Z2155⟩,⟨Z2992,Z6994,Z2992,Z2992⟩⟩,⟨⟨(R Z591 u44 44),(R Z4186 u78 78),Z7850,(R Z591 u44 44)⟩,⟨(R u20 Z1402 20),Z5053,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2348,Z6335,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z7121 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4484,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1786 u36 36),Z5325,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2536 113),Z6724,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,Z7234,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7275,(R u65 Z26 65)⟩,⟨Z908,Z4656,Z908,Z908⟩,⟨(R u100 Z1857 100),Z5404,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2577 113),Z6754,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3759,(R (R Z7521 u88 88) u94 94),(R u38 Z262 38)⟩,⟨Z1084,Z4805,Z1084,Z1084⟩,⟨Z2050,Z5639,Z2050,Z2050⟩,⟨Z2859,Z6905,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z4036,(R Z7708 u94 94),(R u65 Z452 65)⟩,⟨Z1300,Z4944,Z1300,Z1300⟩,⟨Z2187,Z6035,Z2187,Z2187⟩,⟨(R u63 Z3024 63),Z7041,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4308,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,(R Z5099 u78 78),Z1471,Z1471⟩,⟨Z2371,(R Z6495 u94 94),Z2371,Z2371⟩,⟨(R u63 Z3235 63),Z7154,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z7328,(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z4708,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,Z5430,Z1912,Z1912⟩,⟨Z2647,(R Z6793 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z320 15),Z3842,(R Z7551 u88 88),(R u15 Z320 15)⟩,⟨Z1174,Z4831,Z1174,Z1174⟩,⟨Z2087,Z5824,Z2087,Z2087⟩,⟨(R u49 Z2917 49),(R Z6932 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z501,Z4098,Z7751,Z501⟩,⟨Z1329,Z4978,Z1329,Z1329⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6103,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3094 u44 44),Z7075,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4358,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1519,(R Z5136 u78 78),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6579,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7184,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7380,(R u65 Z115 65)⟩,⟨(R u20 Z984 20),Z4743,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5506,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u113 Z2739 113),Z6826,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3879,Z7608,Z366⟩,⟨Z1236,Z4885,Z1236,Z1236⟩,⟨Z2133,Z5849,Z2133,Z2133⟩,⟨Z2965,Z6970,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),(R Z4142 u78 78),Z7802,(R u79 Z555 79)⟩,⟨Z1371,Z5040,Z1371,Z1371⟩,⟨Z2319,Z6203,Z2319,Z2319⟩,⟨Z3119,Z7104,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z747 79),Z4420,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5187 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6691,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z7214 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3699,Z7478,(R u100 Z185 100)⟩,⟨Z1052,(R Z4767 u78 78),Z1052,Z1052⟩,⟨Z2022,Z5573,Z2022,Z2022⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6880,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R Z404 u88 88),Z3976,Z7660,(R Z404 u88 88)⟩,⟨Z1283,Z4903,Z1283,Z1283⟩,⟨(R u108 Z2164 108),Z5872,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2998,Z7000,Z2998,Z2998⟩⟩,⟨⟨(R u108 Z601 108),Z4258,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u20 Z1409 20),(R Z5074 u78 78),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2352,(R Z6373 u88 88),Z2352,Z2352⟩,⟨Z3175,(R Z7127 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4498,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1791,Z5337,Z1791,Z1791⟩,⟨(R u113 Z2540 113),Z6732,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z7240 u94 94),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7249,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4512,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z5350,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2549 49),Z6738,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R Z7500 u88 88),(R u65 Z225 65)⟩,⟨Z1070,Z4791,Z1070,Z1070⟩,⟨Z2029,Z5582,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R Z6890 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3990,Z7672,(R u1 Z414 1)⟩,⟨Z1289,(R Z4913 u78 78),Z1289,Z1289⟩,⟨Z2172,Z5983,Z2172,Z2172⟩,⟨Z3007,Z7015,Z3007,Z3007⟩⟩,⟨⟨(R u108 Z607 108),Z4268,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1426 96),(R Z5083 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2358,(R Z6399 u88 88),Z2358,Z2358⟩,⟨(R Z3201 u54 54),Z7133,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,Z7289,(R u65 Z31 65)⟩,⟨Z915,Z4672,Z915,Z915⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5412,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u49 Z2610 49),Z6763,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3764,(R Z7528 u88 88),(R Z294 u78 78)⟩,⟨(R u118 Z1109 118),Z4811,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2064,Z5652,Z2064,Z2064⟩,⟨(R Z2883 u54 54),Z6911,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z471,(R Z4050 u78 78),(R Z7729 u94 94),Z471⟩,⟨Z1305,Z4959,Z1305,Z1305⟩,⟨(R Z2214 u44 44),Z6055,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),Z7049,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z687,Z4320,Z687,Z687⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5112 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2395 u102 102),(R Z6519 u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3242 63),Z7167,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7349 u94 94),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),Z4718,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1925 38),Z5453,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u100 Z2685 100),(R Z6802 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,(R Z7565 u88 88),(R u79 Z340 79)⟩,⟨(R u20 Z1183 20),Z4837,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2105,Z5833,Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R Z6946 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z509,Z4112,Z7763,Z509⟩,⟨(R Z1337 u94 94),Z4995,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6135,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3101,(R Z7087 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z732 15),Z4368,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u96 Z1651 96),(R Z5175 u78 78),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2476 u44 44),Z6607,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),Z7195,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7396,(R u65 Z127 65)⟩,⟨(R u20 Z989 20),Z4749,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1984,Z5526,Z1984,Z1984⟩,⟨(R u118 Z2783 118),Z6840,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z377,Z3884,Z7622,Z377⟩,⟨Z1259,Z4890,Z1259,Z1259⟩,⟨Z2142,Z5856,Z2142,Z2142⟩,⟨Z2978,Z6981,Z2978,Z2978⟩⟩,⟨⟨Z568,(R Z4172 u78 78),Z7819,Z568⟩,⟨(R Z1390 u95 95),Z5045,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2338,Z6231,Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z7110,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨(R u38 Z1729 38),Z5313,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2529 113),Z6715,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7220,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7254,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4634,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5392,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2569 113),Z6747,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7509 u88 88),(R u65 Z233 65)⟩,⟨Z1075,Z4795,Z1075,Z1075⟩,⟨(R u38 Z2034 38),Z5586,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2841 127),Z6897,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R Z7690 u94 94),(R u65 Z437 65)⟩,⟨Z1293,(R Z4918 u78 78),Z1293,Z1293⟩,⟨(R u108 Z2176 108),Z5999,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3012,Z7021,Z3012,Z3012⟩⟩,⟨⟨Z612,Z4290,Z612,Z612⟩,⟨(R u96 Z1433 96),(R Z5087 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u38 Z2362 38),Z6435,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u118 Z3214 118),Z7144,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R (R Z7309 u88 88) u94 94),(R u1 Z37 1)⟩,⟨(R u20 Z926 20),Z4684,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,Z5417,Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6767,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3823,(R Z7540 u88 88),(R (R Z298 u78 78) u102 102)⟩,⟨Z1129,Z4820,Z1129,Z1129⟩,⟨(R u100 Z2074 100),Z5698,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u118 Z2888 118),Z6917,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z482,Z4062,Z7741,Z482⟩,⟨Z1316,Z4964,Z1316,Z1316⟩,⟨(R u108 Z2223 108),Z6071,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),Z7055,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,Z4342,Z691,Z691⟩,⟨Z1506,(R Z5121 u78 78),Z1506,Z1506⟩,⟨(R (R Z2400 u78 78) u102 102),Z6543,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3248 127),(R Z7174 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,Z7355,(R u65 Z70 65)⟩,⟨(R u20 Z977 20),Z4732,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1931 38),Z5491,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2700,Z6812,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R Z7580 u94 94),(R u79 Z346 79)⟩,⟨(R u20 Z1189 20),Z4846,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2110,Z5839,Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z6951 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4126 u78 78),Z7772,(R u15 Z518 15)⟩,⟨Z1341,Z5001,Z1341,Z1341⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6155,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3110,(R Z7094 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z738 15),Z4392,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5179 u78 78),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u108 Z2491 108),Z6631,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3291 127),(R (R Z7204 u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7423 u94 94),Z141⟩,⟨Z1025,(R Z4754 u78 78),Z1025,Z1025⟩,⟨Z2001,Z5563,Z2001,Z2001⟩,⟨(R u118 Z2794 118),Z6847,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z383,(R Z3902 u78 78),(R Z7642 u94 94),Z383⟩,⟨Z1267,Z4894,Z1267,Z1267⟩,⟨Z2146,Z5863,Z2146,Z2146⟩,⟨Z2989,(R Z6991 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z588 u44 44),(R Z4180 u78 78),Z7837,(R Z588 u44 44)⟩,⟨(R u20 Z1396 20),Z5050,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z7118 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4464,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,Z5321,Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z6720 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z7227 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z7268,(R u65 Z23 65)⟩,⟨(R u20 Z877 20),Z4648,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5399,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6751,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z247,Z3745,(R (R Z7515 u88 88) u94 94),Z247⟩,⟨Z1079,Z4799,Z1079,Z1079⟩,⟨(R u38 Z2044 38),Z5597,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2850 127),Z6902,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R Z7697 u94 94),(R u65 Z447 65)⟩,⟨Z1297,Z4938,Z1297,Z1297⟩,⟨Z2180,Z6019,Z2180,Z2180⟩,⟨Z3016,Z7033,Z3016,Z3016⟩⟩,⟨⟨(R u15 Z634 15),Z4300,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R Z5095 u78 78),Z1452,Z1452⟩,⟨(R u38 Z2366 38),Z6477,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3226 u94 94),Z7149,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7316 u88 88),(R u1 Z42 1)⟩,⟨Z962,Z4696,Z962,Z962⟩,⟨Z1891,Z5427,Z1891,Z1891⟩,⟨(R u113 Z2635 113),Z6776,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7546 u88 88),(R u15 Z309 15)⟩,⟨Z1154,Z4824,Z1154,Z1154⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R Z2910 u88 88),Z6925,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z488,Z4076,Z7747,Z488⟩,⟨Z1323,Z4975,Z1323,Z1323⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6087,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3071,Z7064,Z3071,Z3071⟩⟩,⟨⟨Z695,Z4352,Z695,Z695⟩,⟨Z1510,(R Z5125 u78 78),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6567,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z7178,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7361,(R u1 Z92 1)⟩,⟨(R u20 Z981 20),Z4737,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u38 Z1939 38),Z5503,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6822,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z357,Z3875,(R Z7587 u94 94),Z357⟩,⟨Z1198,Z4880,Z1198,Z1198⟩,⟨Z2122,Z5843,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R Z6958 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4136 u78 78),Z7797,(R u79 Z543 79)⟩,⟨Z1364,Z5036,Z1364,Z1364⟩,⟨Z2316,Z6187,Z2316,Z2316⟩,⟨Z3115,Z7100,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z743 79),Z4414,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5184 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7209 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3690,Z7450,(R u100 Z174 100)⟩,⟨Z1046,(R Z4764 u78 78),Z1046,Z1046⟩,⟨Z2015,Z5570,Z2015,Z2015⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6868,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3954,Z7649,(R Z400 u88 88)⟩,⟨Z1274,Z4899,Z1274,Z1274⟩,⟨Z2156,Z5869,Z2156,Z2156⟩,⟨Z2994,Z6995,Z2994,Z2994⟩⟩,⟨⟨Z593,(R Z4188 u78 78),Z593,Z593⟩,⟨(R u20 Z1403 20),Z5054,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2349,(R (R Z6359 u88 88) u94 94),Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R Z7122 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4488,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1787 u36 36),Z5326,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2537 113),Z6727,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7235,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7277,(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z4658,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5405,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2594,Z6756,Z2594,Z2594⟩⟩,⟨⟨(R u38 Z263 38),Z3760,(R Z7523 u88 88),(R u38 Z263 38)⟩,⟨Z1087,Z4806,Z1087,Z1087⟩,⟨(R Z2055 u36 36),Z5640,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,(R Z6906 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z455,Z4040,(R Z7711 u94 94),Z455⟩,⟨Z1301,Z4945,Z1301,Z1301⟩,⟨Z2189,Z6039,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z7042 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4310,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1473,(R Z5101 u78 78),Z1473,Z1473⟩,⟨Z2375,(R Z6499 u94 94),Z2375,Z2375⟩,⟨(R u63 Z3237 63),Z7157,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z7331,(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z4710,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1918 u102 102),Z5437,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u20 Z2662 20),(R Z6794 u88 88),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R Z7553 u88 88),(R u79 Z328 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4832,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2089,Z5826,Z2089,Z2089⟩,⟨(R u49 Z2920 49),(R Z6935 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z505,Z4100,Z7753,Z505⟩,⟨Z1330,Z4979,Z1330,Z1330⟩,⟨(R u108 Z2278 108),(R Z6115 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3095 u44 44),Z7081,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z727 15),Z4360,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1520,(R Z5166 u78 78),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6587,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7185,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7382,(R u65 Z116 65)⟩,⟨(R u20 Z985 20),Z4744,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5514,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u113 Z2743 113),(R Z6832 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z369,Z3880,Z7609,Z369⟩,⟨Z1241,Z4886,Z1241,Z1241⟩,⟨Z2134,Z5852,Z2134,Z2134⟩,⟨Z2966,Z6972,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z557 79),(R Z4144 u78 78),Z7804,(R u79 Z557 79)⟩,⟨Z1375,Z5041,Z1375,Z1375⟩,⟨Z2326,Z6207,Z2326,Z2326⟩,⟨Z3124,Z7106,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),Z4424,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5188 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z6699,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7215,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3701,Z7485,(R Z188 u84 84)⟩,⟨Z1053,Z4784,Z1053,Z1053⟩,⟨Z2024,Z5574,Z2024,Z2024⟩,⟨Z2806,Z6882,Z2806,Z2806⟩⟩,⟨⟨(R Z405 u88 88),(R Z3978 u78 78),Z7663,(R Z405 u88 88)⟩,⟨Z1285,(R Z4905 u78 78),Z1285,Z1285⟩,⟨(R u108 Z2165 108),Z5955,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3002,Z7002,Z3002,Z3002⟩⟩,⟨⟨Z602,Z4260,Z602,Z602⟩,⟨Z1410,(R Z5075 u78 78),Z1410,Z1410⟩,⟨(R u38 Z2353 38),(R Z6375 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3177,Z7128,Z3177,Z3177⟩⟩,⟨⟨Z811,Z4500,Z811,Z811⟩,⟨(R u100 Z1796 100),Z5338,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2541,(R Z6734 u88 88),Z2541,Z2541⟩,⟨Z3417,(R Z7241 u94 94),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,Z7250,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4624,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,Z5360,Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6742,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R (R Z7501 u88 88) u94 94),(R u65 Z226 65)⟩,⟨Z1071,Z4792,Z1071,Z1071⟩,⟨Z2030,Z5583,Z2030,Z2030⟩,⟨(R u127 Z2834 127),Z6891,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3992,Z7677,(R u1 Z415 1)⟩,⟨Z1290,(R Z4914 u78 78),Z1290,Z1290⟩,⟨(R u108 Z2173 108),(R Z5987 u94 94),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3008,Z7016,Z3008,Z3008⟩⟩,⟨⟨Z608,Z4282,Z608,Z608⟩,⟨(R u96 Z1427 96),(R Z5084 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u38 Z2359 38),Z6411,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3203 u54 54),Z7134,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z7291,(R u65 Z32 65)⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨(R u100 Z1863 100),Z5413,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2621 113),Z6764,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3765,(R Z7530 u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨(R u118 Z1112 118),Z4812,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2065,Z5687,Z2065,Z2065⟩,⟨Z2884,Z6913,Z2884,Z2884⟩⟩,⟨⟨Z472,(R Z4052 u78 78),(R Z7731 u94 94),Z472⟩,⟨Z1306,Z4960,Z1306,Z1306⟩,⟨(R u108 Z2217 108),(R Z6059 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z7050,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z688,Z4322,Z688,Z688⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5113 u78 78),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6523 u94 94),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3244 63),Z7169,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7350 u94 94),(R u65 Z67 65)⟩,⟨(R u20 Z974 20),Z4720,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1926 38),Z5484,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u100 Z2687 100),(R Z6803 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R Z7567 u94 94),(R u79 Z341 79)⟩,⟨Z1185,Z4842,Z1185,Z1185⟩,⟨Z2107,Z5834,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z6947 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4116,Z7765,(R Z510 u78 78)⟩,⟨Z1338,Z4998,Z1338,Z1338⟩,⟨(R u108 Z2284 108),Z6139,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3106,(R Z7088 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z734 15),Z4372,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5176 u78 78),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R Z2477 u44 44),Z6615,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),Z7198,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R (R Z7400 u88 88) u94 94),(R u65 Z128 65)⟩,⟨(R u20 Z990 20),Z4750,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1989,Z5529,Z1989,Z1989⟩,⟨(R u118 Z2788 118),Z6841,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z378,Z3885,Z7629,Z378⟩,⟨Z1260,Z4891,Z1260,Z1260⟩,⟨Z2143,Z5857,Z2143,Z2143⟩,⟨Z2979,(R Z6985 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z579,(R Z4174 u78 78),Z7822,Z579⟩,⟨(R Z1392 u95 95),Z5046,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z6255,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z7111,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4454,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1730 38),Z5314,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2530 113),Z6716,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7223,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7256,(R u65 Z20 65)⟩,⟨Z864,Z4636,Z864,Z864⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5393,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2571 113),Z6748,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7512 u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1076,Z4796,Z1076,Z1076⟩,⟨Z2038,Z5592,Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6898,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4004,(R Z7693 u94 94),(R u65 Z440 65)⟩,⟨Z1294,(R Z4919 u78 78),Z1294,Z1294⟩,⟨(R u108 Z2177 108),Z6003,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3013,Z7023,Z3013,Z3013⟩⟩,⟨⟨Z618,Z4294,Z618,Z618⟩,⟨(R u96 Z1439 96),(R Z5088 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u38 Z2363 38),Z6455,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,Z7145,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R Z7310 u88 88),(R u1 Z38 1)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨(R u38 Z1873 38),Z5419,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2632 113),(R Z6768 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3826,(R Z7542 u88 88),(R (R Z299 u78 78) u102 102)⟩,⟨Z1130,Z4821,Z1130,Z1130⟩,⟨(R u100 Z2075 100),Z5703,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u118 Z2896 118),(R Z6918 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z483,Z4064,Z7742,Z483⟩,⟨Z1317,Z4966,Z1317,Z1317⟩,⟨Z2241,Z6073,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z7057 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z692,Z4344,Z692,Z692⟩,⟨Z1507,(R Z5122 u78 78),Z1507,Z1507⟩,⟨Z2401,Z6547,Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7175,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7356,(R u65 Z71 65)⟩,⟨(R u20 Z978 20),(R Z4733 u78 78),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z1933 38),Z5495,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3868,(R Z7581 u94 94),Z353⟩,⟨Z1192,Z4847,Z1192,Z1192⟩,⟨Z2115,Z5840,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R Z6952 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4130 u78 78),Z7784,(R u15 Z519 15)⟩,⟨Z1343,Z5029,Z1343,Z1343⟩,⟨(R u108 Z2291 108),Z6159,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3111 108),Z7095,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z739 15),Z4400,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5180 u78 78),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u108 Z2492 108),Z6639,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3292 127),(R Z7205 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3682,(R Z7440 u94 94),(R u20 Z158 20)⟩,⟨Z1031,(R Z4755 u78 78),Z1031,Z1031⟩,⟨Z2002,Z5564,Z2002,Z2002⟩,⟨(R u118 Z2797 118),Z6859,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z390,Z3915,Z7644,Z390⟩,⟨Z1268,Z4895,Z1268,Z1268⟩,⟨Z2153,Z5864,Z2153,Z2153⟩,⟨Z2990,Z6992,Z2990,Z2990⟩⟩,⟨⟨(R Z589 u44 44),(R Z4182 u78 78),Z7839,(R Z589 u44 44)⟩,⟨Z1397,Z5051,Z1397,Z1397⟩,⟨Z2345,Z6319,Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z7119 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4466,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,Z5323,Z1782,Z1782⟩,⟨(R u113 Z2534 113),Z6721,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z7228,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7269,(R u65 Z24 65)⟩,⟨Z889,Z4650,Z889,Z889⟩,⟨(R u100 Z1854 100),Z5400,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2575 113),Z6752,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3756,(R (R Z7518 u88 88) u94 94),(R u38 Z260 38)⟩,⟨Z1081,Z4800,Z1081,Z1081⟩,⟨(R u38 Z2045 38),Z5632,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2852 127),(R Z6903 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R Z7705 u94 94),(R u65 Z449 65)⟩,⟨Z1298,Z4939,Z1298,Z1298⟩,⟨Z2181,Z6027,Z2181,Z2181⟩,⟨Z3017,(R Z7039 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u79 Z656 79),Z4304,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1456,(R Z5097 u78 78),Z1456,Z1456⟩,⟨Z2367,Z6479,Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z7151,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7317 u88 88),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4700,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5428,Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R Z6779 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R Z7548 u88 88),(R u15 Z315 15)⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨Z2084,Z5819,Z2084,Z2084⟩,⟨Z2912,Z6928,Z2912,Z2912⟩⟩,⟨⟨Z495,Z4092,Z7748,Z495⟩,⟨Z1324,Z4976,Z1324,Z1324⟩,⟨(R u108 Z2275 108),Z6091,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3086,Z7065,Z3086,Z3086⟩⟩,⟨⟨Z696,Z4354,Z696,Z696⟩,⟨Z1517,(R Z5126 u78 78),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6571,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7180,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z7370,(R u1 Z101 1)⟩,⟨(R u20 Z982 20),Z4738,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u38 Z1942 38),Z5504,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6823,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z359,Z3876,Z7590,Z359⟩,⟨(R u20 Z1201 20),Z4881,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2130,Z5847,Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R Z6960 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4138 u78 78),Z7799,(R u79 Z544 79)⟩,⟨Z1366,Z5038,Z1366,Z1366⟩,⟨Z2317,Z6195,Z2317,Z2317⟩,⟨(R u108 Z3116 108),Z7101,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4416,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z6663,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z7211 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z178,Z3691,Z7452,Z178⟩,⟨Z1048,(R Z4765 u78 78),Z1048,Z1048⟩,⟨Z2016,Z5571,Z2016,Z2016⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6873,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z401,Z3958,Z7651,Z401⟩,⟨Z1280,Z4900,Z1280,Z1280⟩,⟨(R Z2159 u44 44),Z5870,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2995,Z6997,Z2995,Z2995⟩⟩,⟨⟨(R u108 Z595 108),Z4254,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1404,Z5056,Z1404,Z1404⟩,⟨(R u38 Z2350 38),(R Z6363 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),(R Z7124 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4492,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1788 u36 36),Z5333,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2538 113),Z6728,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z7237,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,Z7279,(R u65 Z28 65)⟩,⟨(R Z912 u84 84),Z4660,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5406,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2595 49),Z6757,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3761,(R Z7524 u88 88),(R u38 Z267 38)⟩,⟨Z1088,Z4807,Z1088,Z1088⟩,⟨(R u100 Z2061 100),Z5643,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2880 u54 54),Z6907,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z459,Z4044,(R Z7714 u94 94),Z459⟩,⟨Z1302,Z4948,Z1302,Z1302⟩,⟨Z2203,Z6043,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z7043,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4314,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R Z5108 u78 78),Z1491,Z1491⟩,⟨Z2377,(R Z6503 u94 94),Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R Z7332 u94 94),(R u65 Z63 65)⟩,⟨Z969,Z4712,Z969,Z969⟩,⟨(R Z1919 u102 102),Z5439,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u20 Z2665 20),(R (R Z6795 u88 88) u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R Z7556 u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4834,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2095,Z5827,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6942,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4104,Z7755,(R Z506 u78 78)⟩,⟨Z1334,Z4987,Z1334,Z1334⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6123,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3096 u44 44),(R Z7082 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z728 15),Z4362,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5168 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6591,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7187,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7387,(R u65 Z117 65)⟩,⟨(R u20 Z986 20),Z4745,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z5517,Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R Z6835 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z372,Z3881,Z7611,Z372⟩,⟨Z1242,Z4887,Z1242,Z1242⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨Z2968,Z6974,Z2968,Z2968⟩⟩,⟨⟨Z562,(R Z4160 u78 78),Z7807,Z562⟩,⟨Z1376,Z5042,Z1376,Z1376⟩,⟨Z2327,Z6211,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z7107 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4440,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5189 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),Z6707,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7216 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3703,(R (R Z7490 u88 88) u94 94),(R u1 Z200 1)⟩,⟨Z1057,Z4785,Z1057,Z1057⟩,⟨Z2025,Z5576,Z2025,Z2025⟩,⟨(R u63 Z2814 63),Z6886,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,(R Z3980 u78 78),Z7667,Z406⟩,⟨Z1286,(R Z4906 u78 78),Z1286,Z1286⟩,⟨(R u108 Z2166 108),Z5959,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3004,Z7009,Z3004,Z3004⟩⟩,⟨⟨(R u108 Z604 108),Z4262,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u20 Z1414 20),(R Z5080 u78 78),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2355,(R Z6379 u88 88),Z2355,Z2355⟩,⟨Z3196,Z7129,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4504,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),Z5339,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2543 49),Z6735,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R Z7244 u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,Z7251,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4628,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5361,Z1817,Z1817⟩,⟨(R u49 Z2551 49),Z6744,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R Z7502 u88 88),(R u65 Z227 65)⟩,⟨Z1072,Z4793,Z1072,Z1072⟩,⟨(R u38 Z2032 38),Z5584,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2837 127),Z6894,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3996,Z7682,(R u1 Z426 1)⟩,⟨Z1291,(R Z4916 u78 78),Z1291,Z1291⟩,⟨(R u108 Z2174 108),Z5991,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3009,Z7018,Z3009,Z3009⟩⟩,⟨⟨(R u108 Z610 108),Z4284,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1430,(R Z5085 u78 78),Z1430,Z1430⟩,⟨Z2360,Z6419,Z2360,Z2360⟩,⟨(R u118 Z3208 118),Z7136,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7296 u94 94),(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z4678,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5415,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2622 113),(R Z6765 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3773,(R Z7532 u88 88),(R Z296 u102 102)⟩,⟨(R u118 Z1121 118),Z4814,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2066,Z5689,Z2066,Z2066⟩,⟨(R Z2885 u54 54),Z6914,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z475,Z4058,Z7738,Z475⟩,⟨Z1307,Z4962,Z1307,Z1307⟩,⟨(R u108 Z2218 108),Z6063,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),Z7052,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,Z4324,Z689,Z689⟩,⟨(R Z1499 u95 95),(R Z5115 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6535,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3245 63),Z7171,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R Z7352 u94 94),(R u65 Z68 65)⟩,⟨(R u20 Z975 20),Z4724,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u38 Z1928 38),Z5486,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u100 Z2690 100),(R Z6805 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,Z7577,(R u79 Z343 79)⟩,⟨Z1186,Z4843,Z1186,Z1186⟩,⟨Z2108,Z5835,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4118,Z7767,(R Z511 u78 78)⟩,⟨(R Z1339 u94 94),Z4999,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6143,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7089 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4374,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5177 u78 78),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨Z2478,Z6619,Z2478,Z2478⟩,⟨(R u63 Z3270 63),(R Z7202 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R Z7404 u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z991 20),(R Z4752 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1990,Z5530,Z1990,Z1990⟩,⟨(R u118 Z2790 118),Z6842,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z379,Z3886,Z7631,Z379⟩,⟨Z1262,Z4892,Z1262,Z1262⟩,⟨Z2144,Z5858,Z2144,Z2144⟩,⟨Z2981,(R Z6988 u94 94),Z2981,Z2981⟩⟩,⟨⟨Z586,(R Z4176 u78 78),Z7827,Z586⟩,⟨(R Z1393 u95 95),Z5047,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,Z6279,Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z7112,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4456,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u36 36),Z5319,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2531 113),(R Z6717 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7224,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7265,(R u65 Z21 65)⟩,⟨(R u20 Z875 20),Z4640,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1851 100),Z5394,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6749,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,(R (R Z7513 u88 88) u94 94),(R u65 Z238 65)⟩,⟨Z1077,Z4797,Z1077,Z1077⟩,⟨Z2039,Z5594,Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6900,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4020,(R Z7694 u94 94),(R u65 Z441 65)⟩,⟨Z1295,(R Z4920 u78 78),Z1295,Z1295⟩,⟨(R u108 Z2178 108),Z6007,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3014,Z7026,Z3014,Z3014⟩⟩,⟨⟨(R u15 Z621 15),Z4296,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1444 u84 84),(R Z5089 u78 78),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2364,Z6459,Z2364,Z2364⟩,⟨(R u118 Z3217 118),Z7146,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R Z7313 u88 88),(R u1 Z39 1)⟩,⟨Z960,Z4692,Z960,Z960⟩,⟨(R u38 Z1874 38),Z5424,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2633 113),Z6772,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z300,Z3828,(R Z7543 u88 88),Z300⟩,⟨Z1145,Z4822,Z1145,Z1145⟩,⟨Z2076,Z5704,Z2076,Z2076⟩,⟨(R u118 Z2897 118),(R Z6921 u94 94),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z484,Z4068,Z7744,Z484⟩,⟨Z1318,Z4971,Z1318,Z1318⟩,⟨(R u108 Z2269 108),Z6075,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3063 127),Z7058,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z693,Z4346,Z693,Z693⟩,⟨Z1508,(R Z5123 u78 78),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6555,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7176,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z7358,Z87⟩,⟨(R u20 Z979 20),Z4735,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u38 Z1935 38),Z5496,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6818 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z354,Z3873,(R Z7584 u94 94),Z354⟩,⟨(R u20 Z1194 20),Z4877,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2116,Z5841,Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z6955 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4132 u78 78),Z7791,(R u15 Z531 15)⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨Z2295,Z6167,Z2295,Z2295⟩,⟨Z3112,(R Z7096 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z741 15),Z4404,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,(R Z5181 u78 78),Z1659,Z1659⟩,⟨(R u108 Z2498 108),Z6643,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3293 127),(R Z7207 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3684,(R Z7441 u94 94),(R Z163 u36 36)⟩,⟨Z1032,(R Z4761 u78 78),Z1032,Z1032⟩,⟨Z2006,Z5568,Z2006,Z2006⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6865,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z392,Z3918,Z7645,Z392⟩,⟨Z1271,Z4896,Z1271,Z1271⟩,⟨Z2154,Z5865,Z2154,Z2154⟩,⟨Z2991,Z6993,Z2991,Z2991⟩⟩,⟨⟨(R Z590 u44 44),(R Z4184 u78 78),Z7841,(R Z590 u44 44)⟩,⟨Z1398,Z5052,Z1398,Z1398⟩,⟨Z2347,Z6327,Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z7120 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4468,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,Z5324,Z1783,Z1783⟩,⟨(R u113 Z2535 113),Z6723,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z7231,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7272,(R u65 Z25 65)⟩,⟨Z907,Z4652,Z907,Z907⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5401,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2576 113),(R Z6753 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z261,Z3758,(R (R Z7519 u88 88) u94 94),Z261⟩,⟨Z1082,Z4801,Z1082,Z1082⟩,⟨(R u38 Z2046 38),Z5634,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2855,Z6904,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z4034,(R Z7706 u94 94),(R u65 Z450 65)⟩,⟨Z1299,Z4940,Z1299,Z1299⟩,⟨Z2182,Z6031,Z2182,Z2182⟩,⟨Z3018,Z7040,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4306,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R Z5098 u78 78),Z1470,Z1470⟩,⟨(R u38 Z2368 38),Z6483,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),Z7152,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7319 u88 88),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),Z4704,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,Z5429,Z1911,Z1911⟩,⟨Z2645,(R Z6782 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R Z7549 u88 88),(R u15 Z318 15)⟩,⟨Z1168,Z4826,Z1168,Z1168⟩,⟨Z2086,Z5823,Z2086,Z2086⟩,⟨(R u49 Z2914 49),Z6929,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z499,Z4096,Z7750,Z499⟩,⟨Z1328,Z4977,Z1328,Z1328⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6099,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3093,Z7067,Z3093,Z3093⟩⟩,⟨⟨Z697,Z4356,Z697,Z697⟩,⟨Z1518,(R Z5134 u78 78),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6575,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z7181,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7374,(R u1 Z104 1)⟩,⟨(R u20 Z983 20),Z4739,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5505,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u113 Z2738 113),Z6825,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z365,Z3878,Z7596,Z365⟩,⟨Z1235,Z4883,Z1235,Z1235⟩,⟨Z2131,Z5848,Z2131,Z2131⟩,⟨Z2961,Z6967,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),(R Z4140 u78 78),Z7800,(R u79 Z550 79)⟩,⟨Z1369,Z5039,Z1369,Z1369⟩,⟨Z2318,Z6199,Z2318,Z2318⟩,⟨(R u108 Z3117 108),Z7103,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z746 79),Z4418,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5186 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6671,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7212 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3697,Z7470,(R u100 Z180 100)⟩,⟨Z1051,(R Z4766 u78 78),Z1051,Z1051⟩,⟨Z2019,Z5572,Z2019,Z2019⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6878,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3959,Z7656,(R Z403 u88 88)⟩,⟨Z1282,Z4901,Z1282,Z1282⟩,⟨(R u108 Z2163 108),Z5871,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2997,Z6998,Z2997,Z2997⟩⟩,⟨⟨Z599,Z4256,Z599,Z599⟩,⟨(R u20 Z1408 20),(R Z5073 u78 78),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2351,(R Z6371 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7125 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4496,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1789 u36 36),Z5336,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2539 113),Z6731,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,(R Z7238 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,Z7282,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4664,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1860 100),Z5408,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2597 49),Z6760,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z276,Z3762,(R Z7525 u88 88),Z276⟩,⟨Z1090,Z4809,Z1090,Z1090⟩,⟨(R u100 Z2062 100),Z5648,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2881 u54 54),Z6909,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z460,Z4046,(R Z7717 u94 94),Z460⟩,⟨Z1303,Z4949,Z1303,Z1303⟩,⟨Z2204,(R Z6047 u88 88),Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z7046,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4316,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5109 u78 78),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2380,(R Z6507 u94 94),Z2380,Z2380⟩,⟨(R u63 Z3239 63),Z7160,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,Z7340,(R u65 Z64 65)⟩,⟨(R u20 Z971 20),Z4714,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1920 u102 102),Z5440,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2679 100),(R Z6796 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R Z7561 u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4835,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2096,Z5828,Z2096,Z2096⟩,⟨(R u49 Z2926 49),Z6943,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4106,Z7756,(R Z507 u78 78)⟩,⟨(R Z1335 u94 94),Z4988,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 Z2280 108),(R Z6125 u94 94),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3097 u44 44),(R (R Z7084 u88 88) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z730 15),Z4364,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5173 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6599,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z7188 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7392,(R u65 Z118 65)⟩,⟨(R u20 Z987 20),Z4747,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1978,Z5518,Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R Z6836 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z375,Z3882,Z7614,Z375⟩,⟨Z1247,Z4888,Z1247,Z1247⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z2976,Z6975,Z2976,Z2976⟩⟩,⟨⟨Z565,(R Z4164 u78 78),Z7812,Z565⟩,⟨(R Z1388 u95 95),Z5043,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2329,Z6219,Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4444,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5190 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z6713,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3704,(R Z7494 u88 88),(R u1 Z213 1)⟩,⟨Z1058,Z4786,Z1058,Z1058⟩,⟨Z2027,Z5577,Z2027,Z2027⟩,⟨(R u63 Z2815 63),(R Z6887 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3986,Z7669,(R u1 Z408 1)⟩,⟨Z1287,(R Z4907 u78 78),Z1287,Z1287⟩,⟨Z2167,Z5963,Z2167,Z2167⟩,⟨Z3005,Z7010,Z3005,Z3005⟩⟩,⟨⟨Z605,Z4264,Z605,Z605⟩,⟨(R u96 Z1421 96),(R Z5081 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u38 Z2356 38),(R Z6387 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3198 u54 54),Z7130,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4508,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),Z5345,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2544 49),Z6736,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z7245 u94 94),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31631 ok31631)
