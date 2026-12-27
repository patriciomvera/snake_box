import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s34980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 9002920912068589207564) (lf 57349)) (node (lf 270365) (lf 963865988708352046) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 7600878305864728363048) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 860285396771553322) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3490135) (lf 120957285662756) (lf 11476770955)) (node (lf 57728185999399) (lf 1080983768276009050) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 8265069182209072152622) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 1062954527768805432) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 107214597963811) (lf 120958225186866) (lf 10403094675)) (node (lf 32439284424723) (lf 8855446040869469945872) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407790235) (lf 134153237332063) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018041) (lf 129757338239080) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 837759151358033948) (lf 1062964968028782660) (lf 1269787)) (node (lf 12416639129) (lf 9298275989428408090648) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1098989367538040840) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3195187) (lf 7748380189865518874644) (lf 1597579)) (node (lf 303139) (lf 963877534855512118) (lf 303139) (lf 303139)) (node (lf 1495254456089526340) (lf 9150539916047970631720) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 132507057823917) (lf 1564742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020136461) (lf 3162467) (lf 1098968476817063972) (lf 3020136461)) (node (lf 32438613270539) (lf 6346364587667236257808) (lf 32438613270539) (lf 32438613270539)) (node (lf 121510330785941) (lf 8264979114614571089974) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306045013) (lf 6980100164) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046451145187346) (lf 878301992559493136) (lf 852036) (lf 10182981046451145187346)) (node (lf 12013838485) (lf 6420223625954293252120) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605853) (lf 101161445556232) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 1062926485121237000) (lf 16846250171) (lf 16846250171))) (node (node (lf 10477894764999764770828) (lf 774711505823563816) (lf 8707854105766852788298) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 7822194192156302082076) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 9002677717688710758412) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 7748461254658811691028) (lf 11074117765)) (node (lf 125905692598437) (lf 1008913531397734458) (lf 125905692598437) (lf 125905692598437)) (node (lf 1974479) (lf 8264925065921484406828) (lf 1974479) (lf 1974479)) (node (lf 7449927727) (lf 15839518828) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973579) (lf 3457393) (lf 8707628905994274553894) (lf 1140973579)) (node (lf 59926403964941) (lf 6420223621556246741008) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761493) (lf 9298276008120105762874) (lf 1761493) (lf 1761493)) (node (lf 139104664461525) (lf 14966128710) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910035) (lf 1134996725959720976) (lf 129757136912476) (lf 1677910035)) (node (lf 31339772796951) (lf 6715398552731947221016) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103053766813) (lf 122610311200776) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 990882084149297160) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832378013) (lf 1008898686447255592) (lf 14832378013) (lf 14832378013)) (node (lf 21475295264) (lf 9150404801462079504412) (lf 21475295264) (lf 21475295264)) (node (lf 7986815079) (lf 14966620196) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 765688909446594572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3490125) (lf 9003001981259928535060) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 1135020368882270286) (lf 127005338443943) (lf 127005338443943)) (node (lf 63227757748243) (lf 9298113870836938735660) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323242088) (lf 1062972119552196658) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 97867943788586) (lf 7600842263877932630150)) (node (lf 1433647) (lf 6862972500923845558288) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 990907373118521426) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 981891931351760920) (lf 8117513249515194957880) (lf 1253401)) (node (lf 9076653869361651925142) (lf 9297996766251510611992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 860285394758287372) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 851976) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 981891932693938220) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 9298275991627431346204) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605860044840) (lf 990882084351082532) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375385) (lf 8117396131735627300876) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 990868890815528972) (lf 155655)) (node (lf 6509830169) (lf 1008901984982138926) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 9150404808059149271080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 105014769516586) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 3473755) (lf 7453286336677250744356) (lf 11476885643)) (node (lf 57727112224777) (lf 1135026965952036954) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 8855392014166615818286) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 12818366532) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 138549404860483) (lf 12348588088) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 6198808653873847435288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 105013292728328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 1099008066416705644) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 954870333855924252) (lf 1098999263142838340) (lf 3959644171)) (node (lf 12416524441) (lf 7600815248872875294748) (lf 12416524441) (lf 12416524441)) (node (lf 1876131) (lf 14966489108) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 1062970465587003400) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3424567) (lf 765693307493105684) (lf 1089541)) (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 1495254456089477132) (lf 9298122875837170237480) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1080994218402152620) (lf 13556768842) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049483) (lf 3342691) (lf 909817291662245924) (lf 95118293049483)) (node (lf 102816082665643) (lf 7822104113566684741648) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416725) (lf 9150539923744552026166) (lf 16443416725) (lf 16443416725)) (node (lf 13724936101522781798484) (lf 129757338239044) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657363) (lf 927848735286345744) (lf 14764703814) (lf 86321931657363)) (node (lf 1515669) (lf 8264898033328603856920) (lf 1515669) (lf 1515669)) (node (lf 8389402717) (lf 14965833736) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084845) (lf 81368424022024) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164980977407000588) (lf 837761900606865448) (lf 990907373722501202) (lf 10478164980977407000588)) (node (lf 2072763) (lf 8855211860285916020764) (lf 2072763) (lf 2072763)) (node (lf 7852630117) (lf 990873288258060308) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 738667309266403340) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 945837291111743508) (lf 1006706695)) (node (lf 15369347237) (lf 1116999922454822970) (lf 15369347237) (lf 15369347237)) (node (lf 16174932113) (lf 7822239236948668891180) (lf 16174932113) (lf 16174932113)) (node (lf 16175194343) (lf 105015306387506) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3178869) (lf 11140644902) (lf 3154239499)) (node (lf 1351139264859242508) (lf 7822176171160722800656) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 2040023) (lf 8855392031758801862734) (lf 2040023) (lf 2040023)) (node (lf 2023543) (lf 134153237332038) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 878294296514854936) (lf 134156257230956) (lf 5838659603)) (node (lf 65424633159703) (lf 8855220865286147522584) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232520916) (lf 129749620613128) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050861) (lf 828753594659684360) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832345229) (lf 1080971124227833896) (lf 14832345229) (lf 14832345229)) (node (lf 175930450837536) (lf 8043735265026314502172) (lf 175930450837536) (lf 175930450837536)) (node (lf 7986798631) (lf 90166329376804) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 101164465455116) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098951421956) (lf 3457359) (lf 91270471270436) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 8855446056262632734764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723048) (lf 101161445654584) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 3506557) (lf 120957688315946) (lf 1224996691971784716)) (node (lf 1360147563759878158) (lf 9150368766067990708240) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 67626072694811) (lf 9298276022413756923988) (lf 67626072694811) (lf 67626072694811)) (node (lf 9150697582724241866934) (lf 122609640210514) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 1134996726496591896) (lf 9003002001051137835064) (lf 31337759285257)) (node (lf 3825655849) (lf 9298086838244058185752) (lf 3825655849) (lf 3825655849)) (node (lf 1585337444088922204) (lf 122604942311436) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105595) (lf 990889780730806280) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 1080958479508570156) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 7822194198753371848744) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 1062954526426628132) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 909804095509397516) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1098955282677825548) (lf 1204357)) (node (lf 10805813401) (lf 1116988376039227438) (lf 10805813401) (lf 10805813401)) (node (lf 5033730061) (lf 8855274917277769089064) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 1098983323848310826) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3318163) (lf 828752498369429540) (lf 1155085)) (node (lf 101166412513444) (lf 1135030262339436640) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995510293) (lf 9298122879135705120814) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 111057050353732) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 120958627840056) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 6862891440528599253016) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321755) (lf 90166329114632) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 765688905285599240) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 1008895937198424092) (lf 990902974870536262) (lf 10537361547)) (node (lf 1531963) (lf 8264898035527627112476) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1004403881905946644) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 6051198665889813790732) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 9932685332) (lf 4630585349)) (node (lf 1351717) (lf 1135007172595253302) (lf 1351717) (lf 1351717)) (node (lf 12322848423038629232654) (lf 8855446054063609479208) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 14966997074) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 3309929) (lf 990882084955062308) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 9297843639466133225488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 65426780905495) (lf 9298167919530025418806) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 122609103093830) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537345173) (lf 981874338628845584) (lf 120959835799626) (lf 10537345173)) (node (lf 16443187349) (lf 6420241640352802766872) (lf 16443187349) (lf 16443187349)) (node (lf 6241820701) (lf 111063492804616) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619436) (lf 747687700647411720) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361549) (lf 954855485616750627) (lf 1098999263142936668) (lf 10537361549)) (node (lf 1417373) (lf 7600842270470639566876) (lf 1417373) (lf 1417373)) (node (lf 7852564517) (lf 1062954525352886292) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8707601870102859120652) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 1098959680724041748) (lf 4764917767)) (node (lf 56628003282983) (lf 954876383787122766) (lf 56628003282983) (lf 56628003282983)) (node (lf 16175079569) (lf 9297978762848117375020) (lf 16175079569) (lf 16175079569)) (node (lf 16040943791) (lf 122607492448306) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3252619) (lf 828753597881057318) (lf 5301985295)) (node (lf 11611234445) (lf 9297915697060171284496) (lf 11611234445) (lf 11611234445)) (node (lf 16711950549) (lf 8855446074954330406990) (lf 16711950549) (lf 16711950549)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 878297595049787416) (lf 945857082321043512) (lf 12282175639)) (node (lf 101717107859607) (lf 7822239225953552613400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 666609717040283660) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980549853) (lf 11408850952) (lf 16980549853) (lf 16980549853))) (node (node (lf 270351) (lf 783720904101576748) (lf 270351) (lf 270351)) (node (lf 614467) (lf 9298113862040845713436) (lf 614467) (lf 614467)) (node (lf 135255904018598) (lf 122606552924196) (lf 135255904018598) (lf 135255904018598)) (node (lf 3457297) (lf 115458116829196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3195219) (lf 93469494558756) (lf 5033271307)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133604958691475) (lf 9298276000423524368428) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541484) (lf 122607895101496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10805715085) (lf 3408255) (lf 6789203553321033809962) (lf 10805715085)) (node (lf 131403384971407) (lf 8855274904083629555728) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 9298167939321234718810) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621024313) (lf 1098993770618060882) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10330428900450345598996) (lf 756690503801831452) (lf 120952453644356) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 9150548914451132366872) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 76972794044428) (lf 1843421) (lf 1843421)) (node (lf 2105535) (lf 101162049536008) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 1135001675037114412) (lf 1237135) (lf 1237135)) (node (lf 7181295691) (lf 9297933724652820332584) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 765703202493775910) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 1062926485121695756) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 8117306064141126238228) (lf 1204359)) (node (lf 15100813465) (lf 837769597188259894) (lf 15100813465) (lf 15100813465)) (node (lf 7315628101) (lf 7896161319033439420456) (lf 7315628101) (lf 7315628101)) (node (lf 110016824881924623630630956) (lf 14966784056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3020038157) (lf 3473761) (lf 945846087204765732) (lf 3020038157)) (node (lf 12349415588) (lf 1135039060579942512) (lf 12349415588) (lf 12349415588)) (node (lf 14832804051) (lf 9150666020136072118318) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867123) (lf 122609640030276) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496389) (lf 878296495001272336) (lf 573508) (lf 15944596496389)) (node (lf 16443187379) (lf 8855139800492854706200) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605909) (lf 1826824) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 76970377445384) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 1116982328255512604) (lf 8117513259410799607882) (lf 14698373275)) (node (lf 1414197357163397146) (lf 6420241642551826022428) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1990851) (lf 105013293137940) (lf 1990851) (lf 1990851)) (node (lf 1056865) (lf 7453151215494289850380) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 9932963860) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 963872585778118714) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 9298239969427482083368) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 1564776) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523466) (lf 3211631) (lf 93469628776486) (lf 774704907479523466)) (node (lf 8633913991695749628042) (lf 7822122127965194256400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650899) (lf 8265123232001670463546) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028053) (lf 120959097602118) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312389) (lf 1080953530431176720) (lf 120960372670546) (lf 10537312389)) (node (lf 16443023509) (lf 8264916047727113371672) (lf 16443023509) (lf 16443023509)) (node (lf 139103322218715) (lf 115455096930312) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 90164517175304) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805813397) (lf 963877533915988008) (lf 10805813397) (lf 10805813397)) (node (lf 138550948757660) (lf 8855220867485170778140) (lf 138550948757660) (lf 138550948757660)) (node (lf 16443547813) (lf 1099000914557960212) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 747674510937079820) (lf 3449251) (lf 3449251)))) (node (node (node (lf 91269532598407) (lf 3293511) (lf 9002920916466635718676) (lf 91269532598407)) (node (lf 88859811084653856798556166) (lf 1008919579315667022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63227757764691) (lf 7896161321232462676012) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 990889780932476978) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3506553) (lf 990883183661203494) (lf 13892722831)) (node (lf 15906218149) (lf 7895981161854204739600) (lf 15906218149) (lf 15906218149)) (node (lf 1843353) (lf 9298122900026426048596) (lf 1843353) (lf 1843353)) (node (lf 16712130791) (lf 1062960569982378058) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 927848735823216664) (lf 1098979471933341752) (lf 12282159239)) (node (lf 135801968418983) (lf 9297978751853001097240) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1004392886252634124) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 557064) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 878304193461829676) (lf 188431) (lf 188431)) (node (lf 6778691653) (lf 9150593952646429409308) (lf 6778691653) (lf 6778691653)) (node (lf 66528037642281) (lf 945860936114782244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 134149814779916) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033385995) (lf 3359063) (lf 11006410788) (lf 5033385995)) (node (lf 31338833174565) (lf 1135024764781297750) (lf 31338833174565) (lf 31338833174565)) (node (lf 8043744303020015894674) (lf 8264979110216524578862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896979) (lf 1004418177973239864) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 107212584542232) (lf 101167015591986) (lf 3422724115)) (node (lf 1071961176664260750) (lf 8855391997673941401616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733373595) (lf 9298276037806919712880) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130805) (lf 1062970471157170268) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805780629) (lf 774704902311346204) (lf 111057654333508) (lf 10805780629)) (node (lf 8120639513) (lf 9150593950447406153752) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 1098983321835044876) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 129749620391944) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 878304193596047406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 8264925063722461151272) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 122606687141926) (lf 15906726059) (lf 15906726059)) (node (lf 3522847) (lf 7748542315054057996300) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 8117513225325939146764) (lf 90117)) (node (lf 6509830173) (lf 963877534318641198) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 7822239234749645635624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 801734198536060970) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3359067) (lf 11006705700) (lf 13624254603)) (node (lf 57727112241161) (lf 1080983770423492698) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 9150512897748741242926) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1062950674377728056) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 102265520676922) (lf 11946229810) (lf 12013707411)) (node (lf 63225878470707) (lf 9150593946049359642640) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 105012755791880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 134153237332072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 878304192388087836) (lf 1098993765584617540) (lf 3959660571)) (node (lf 16711622839) (lf 6346436651858344083484) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 990907372917112840) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3309875) (lf 8707610881700160389140) (lf 1335443)) (node (lf 319523) (lf 981884785264377910) (lf 319523) (lf 319523)) (node (lf 1495245658788495372) (lf 9298113868637915480104) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 139104396091565) (lf 778310) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 80999653353768227677749252) (lf 3195235) (lf 990882084149575716) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 6420151563962208682000) (lf 58827831877675) (lf 58827831877675)) (node (lf 134704470319253) (lf 9150512902146787754038) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389332) (lf 14966128708) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981044251920580612) (lf 837759150552727568) (lf 15838576708) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 6715371531134182948888) (lf 16443138213) (lf 16443138213)) (node (lf 6510321749) (lf 122607894986760) (lf 6510321749) (lf 6510321749)) (node (lf 16846119099) (lf 1098955282677071880) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 783718705078321192) (lf 9003002010946742485066) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 7895981168451274506268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 1004413777510744084) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 6272631652368769122316) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 8117396136133673811988) (lf 11074183301)) (node (lf 11342749829) (lf 1080966176089964602) (lf 11342749829) (lf 11342749829)) (node (lf 1695889) (lf 9150368781461153497132) (lf 1695889) (lf 1695889)) (node (lf 7449731119) (lf 16376127604) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3482023) (lf 97867675353126) (lf 1140973575)) (node (lf 59926403915789) (lf 6715371526736136437776) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711868629) (lf 7896161339924160348238) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 129755190755398) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 1135014318145765392) (lf 134155183489116) (lf 3691192343)) (node (lf 31339772698647) (lf 7600842268271616311320) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218709) (lf 6980100104) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719085) (lf 90166933094408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312397) (lf 1008898681950724136) (lf 10537312397) (lf 10537312397)) (node (lf 21475885112) (lf 8264979100320919928860) (lf 21475885112) (lf 21475885112)) (node (lf 7047274567) (lf 1004400584444756004) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 8707628891700623392780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061023700435124228) (lf 3359055) (lf 1062930883168501780) (lf 9740061023700435124228)) (node (lf 100616656707719) (lf 981901273039798307) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222141603906) (lf 8265105209906579554348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 1098983324385181746) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3391869) (lf 101166478721066) (lf 1187857)) (node (lf 61026049777679) (lf 7822203192758487072784) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278219) (lf 9298167936022699835476) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 1004423677276291154) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 9002956965054864048184) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7822347312344609701912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 76972189843468) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 15838576648) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 1008900880973791267) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 6420241649148895789096) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 1004423674189283364) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424537) (lf 828739304229896204) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8707854071681992327180) (lf 77978150488493595035746308)) (node (lf 270353) (lf 1008913530592428078) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 9297978760649094119464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 122606955561002) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624369291) (lf 3490139) (lf 828752495953510436) (lf 13624369291)) (node (lf 57728185999369) (lf 1080987066810892384) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 9150539919346505515054) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 6375915588) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 734170311808974864) (lf 12348604472) (lf 12013756563)) (node (lf 12550856883) (lf 6346382606463792283672) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956382669815962) (lf 81370235961352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 666609712007053320) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107127819) (lf 963877533110681628) (lf 129749620686916) (lf 6107127819)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 1098999263142838280) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3506487) (lf 97866467393556) (lf 872488965)) (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 8265123222106065813544) (lf 1695823) (lf 1695823)) (node (lf 1135039063399415980) (lf 14966931530) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 86321394720901) (lf 3178857) (lf 8707773020082839044132) (lf 86321394720901)) (node (lf 96218878664843) (lf 8264825971336519286800) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206549) (lf 8265105215404137693238) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250566740) (lf 134153237332036) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876947) (lf 954870333050617872) (lf 852038) (lf 10268876947)) (node (lf 2007225) (lf 8855193843688383250456) (lf 2007225) (lf 2007225)) (node (lf 6510321693) (lf 12818366472) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558125) (lf 945837291111350280) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164982626875768844) (lf 878304193193394216) (lf 8707854110164899299410) (lf 10478164982626875768844)) (node (lf 12550774941) (lf 9150359765465805717532) (lf 12550774941) (lf 12550774941)) (node (lf 7315693637) (lf 1004423673115541524) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 7453223273088327909388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 990873288056537108) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 1135009371618508858) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1974497) (lf 7896026213243641315372) (lf 1974497) (lf 1974497)) (node (lf 16175194319) (lf 97862910771250) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3195253) (lf 11140923430) (lf 5301723147)) (node (lf 11611234469) (lf 8264898028930557345808) (lf 11611234469) (lf 11611234469)) (node (lf 1761433) (lf 9298113889528636407886) (lf 1761433) (lf 1761433)) (node (lf 8121147507) (lf 134155384815686) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 774708756306296856) (lf 97861233049650) (lf 5838921751)) (node (lf 11437512781245968695318) (lf 9150368770466037219352) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1008927827197329564) (lf 129757338238984) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050845) (lf 990883183660941320) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117288054694580748428) (lf 1116985077504344104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 8265096193911231774748) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 122606552907812) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 9395798028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3490127) (lf 6789149506826970382372) (lf 1138699)) (node (lf 127005875298439) (lf 1080980471888609364) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020456222074355730) (lf 9150593961442522431532) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200706664) (lf 122607895085112) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 3539325) (lf 11409358890) (lf 1224996691971784712)) (node (lf 1360147563759845390) (lf 9297942718657935556624) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 1062964973599031378) (lf 2039929) (lf 2039929))) (node (node (lf 31338296188937) (lf 1135014318682636312) (lf 1062950674377801784) (lf 31338296188937)) (node (lf 3825655833) (lf 8265096191712208519192) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 909804096918732812) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 97863514603528) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 1080971124496269356) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 8264916056523206393896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 1062939679261450276) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 945832893065232396) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 9003074034455920082956) (lf 1335429)) (node (lf 10805813393) (lf 1116999921649516590) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 9150422822457658785832) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930605) (lf 12819251250) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140957195) (lf 3375457) (lf 8707691955289546227748) (lf 1140957195)) (node (lf 11342758052) (lf 1135030264486920288) (lf 11342758052) (lf 11342758052)) (node (lf 64327672045589) (lf 8855446057362144362542) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 122609103093828) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 756694357259911184) (lf 12348883000) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7822122132363240767512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 122606552645640) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 9395339272) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 990907372917112902) (lf 14698127515)) (node (lf 32439015923739) (lf 8855193845887406506012) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 105013293121556) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 81373255860236) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 111060607123476) (lf 1409392645)) (node (lf 24741763391493) (lf 1135014320695902262) (lf 24741763391493) (lf 24741763391493)) (node (lf 12322920488879339945998) (lf 9150593959243499175976) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 14765514844) (lf 7584211051) (lf 7584211051))) (node (node (lf 6346382602072256233604) (lf 3342697) (lf 8707854084876131860516) (lf 6346382602072256233604)) (node (lf 8633913991695816810658) (lf 6198808649475800924176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12617996332616565440534) (lf 9150666024534118629430) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549875) (lf 115461539381318) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525703317) (lf 981891930814890000) (lf 13556842570) (lf 117108525703317)) (node (lf 1351829) (lf 6715389545532692463640) (lf 1351829) (lf 1351829)) (node (lf 68725718556701) (lf 111057050353672) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 765702099425329160) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506572230797) (lf 954855490918711336) (lf 9003074078436385194076) (lf 121506572230797)) (node (lf 2072749) (lf 7822203199355556839452) (lf 2072749) (lf 2072749)) (node (lf 6778560549) (lf 1062930883168428052) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 91268860657676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 7748542319452104507412) (lf 4765048839)) (node (lf 30239321546759) (lf 963883583041880142) (lf 30239321546759) (lf 30239321546759)) (node (lf 131956429406352) (lf 8264979109117012951084) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040911055) (lf 909832140035276850) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3375481) (lf 945847186716393510) (lf 9731956875)) (node (lf 15906218155) (lf 6420241635954756255760) (lf 15906218155) (lf 15906218155)) (node (lf 2040021) (lf 9298167932724164952142) (lf 2040021) (lf 2040021)) (node (lf 7986798647) (lf 1004423676739420234) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 878301993096364056) (lf 990893079265837112) (lf 14429659287)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 1004384090159480844) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980484317) (lf 1062942977795899400) (lf 16980484317) (lf 16980484317))) (node (node (lf 778273) (lf 819749701120606252) (lf 778273) (lf 778273)) (node (lf 680003) (lf 8265123215508996046876) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 909832139095752740) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 120955675049996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885804043) (lf 3277139) (lf 6789167521225479897124) (lf 2885804043)) (node (lf 8486322021408760414342) (lf 1008923977362178134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 7822239238048180518958) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 909832140437930040) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170764) (lf 3473791) (lf 8707691958588081111082) (lf 87970662170764)) (node (lf 131403384938639) (lf 8265069165716397735952) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139091) (lf 9150666047623862812768) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 1099000918718709842) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598984) (lf 878294296783290396) (lf 129749620408388) (lf 10330428900450345598984)) (node (lf 66524279136281) (lf 8265123213309972791320) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 122604942589964) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 111055641018376) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 819750800632234030) (lf 1564823) (lf 1564823)) (node (lf 5302214667) (lf 6862972514117985091624) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 12819152934) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 1098955282677530636) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 91269397528596) (lf 1597575)) (node (lf 15100813457) (lf 878304194132918326) (lf 15100813457) (lf 15100813457)) (node (lf 6241689613) (lf 8043735271623384268840) (lf 6241689613) (lf 6241689613)) (node (lf 139104396091627) (lf 1564740) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888517) (lf 3490145) (lf 990882084149559332) (lf 24740957888517)) (node (lf 1400875) (lf 1135043458626453624) (lf 1400875) (lf 1400875)) (node (lf 16443416787) (lf 9298239972726016966702) (lf 16443416787) (lf 16443416787)) (node (lf 66528306159701) (lf 120952655151172) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190542357) (lf 783715955024183312) (lf 13556596804) (lf 46731190542357)) (node (lf 1466533) (lf 9150287705672744402968) (lf 1466533) (lf 1466533)) (node (lf 51133398294557) (lf 105015306240008) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 909804095508938760) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 8707809069770579001418) (lf 8043618171440365453450)) (node (lf 12550824107) (lf 6715389547731715719196) (lf 12550824107) (lf 12550824107)) (node (lf 1990819) (lf 81370236370964) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 7748299120674179547148) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 129752305074196) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 963877535123947578) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197967) (lf 9298275998224501112872) (lf 13893197967) (lf 13893197967)) (node (lf 7449960527) (lf 852063) (lf 7449960527) (lf 7449960527))) (node (node (lf 774704907278172292) (lf 3285391) (lf 6567806593440074252326) (lf 774704907278172292)) (node (lf 1417261) (lf 8264843985735028801552) (lf 1417261) (lf 1417261)) (node (lf 14430134423) (lf 8855446063959214129210) (lf 14430134423) (lf 14430134423)) (node (lf 16980582645) (lf 120952655151174) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474325) (lf 1080971122617221136) (lf 129756465823826) (lf 14295474325)) (node (lf 1098979476094877844) (lf 8855211858086892765208) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 123709890977949) (lf 122609640030216) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 90164651393032) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682645) (lf 981877088682983464) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 9150368772665060474908) (lf 1564859) (lf 1564859)) (node (lf 134156258156708) (lf 860280998322323492) (lf 134156258156708) (lf 134156258156708)) (node (lf 3482023) (lf 93467883945996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 8117513229723985657876) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 1080977171206242382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834460741651) (lf 8265096202707324796972) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 105015306682418) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3539321) (lf 9002956955159259398182) (lf 11745222795)) (node (lf 130303739076749) (lf 8264916043329066860560) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950489) (lf 8265123246295321624660) (lf 16711950489) (lf 16711950489)) (node (lf 16712130775) (lf 1062972121162809418) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 954870333587488792) (lf 990893079265853496) (lf 14429642887)) (node (lf 135801968320663) (lf 8264979098121896673304) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 12818939916) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 573448) (lf 1056863) (lf 1056863))) (node (node (lf 778255) (lf 927836092177694764) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 9298167905236374257692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 945846088077295652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277077) (lf 801717706465624076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3408215) (lf 11006427172) (lf 5033517067)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 8855274920576303972398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 990896933730746424) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 107212852977692) (lf 11945934898) (lf 5570207763)) (node (lf 1071961176664227982) (lf 9150539902853831098384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 105013293342740) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130745) (lf 1062970465587028060) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393365) (lf 783715955829489692) (lf 1062960569982206020) (lf 12416393365)) (node (lf 66524279021593) (lf 9298167903037351002136) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 860277698713649172) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 134148203773960) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 927848737299611694) (lf 1318945) (lf 1318945)) (node (lf 58829174300683) (lf 9150368779262130241576) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943819) (lf 91266445205542) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 8117477196528920117260) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 945832894541742092) (lf 155653)) (node (lf 2214797329) (lf 981880387217866798) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 8264961092519480180776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 860288695306485802) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3391835) (lf 129753378816036) (lf 11476787339)) (node (lf 31338833158153) (lf 1117012567442522202) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 9298086850338686091310) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1098983324787834936) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 119857706909763) (lf 129754318340146) (lf 14161191059)) (node (lf 11289668611578869858322) (lf 9150666003643397701648) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191345281055680184474) (lf 76972189384712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 134155384815720) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 120953259130948) (lf 6107144219)) (node (lf 101717107875993) (lf 6420223628153316507676) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990885) (lf 12819005460) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1098993765584617480) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3326259) (lf 9002758786880050085908) (lf 1597587)) (node (lf 352291) (lf 981891933365026870) (lf 352291) (lf 352291)) (node (lf 1495254454881517580) (lf 8265105207707556298792) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1135039063399416036) (lf 1826886) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3260771) (lf 7748542328248197529636) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 6715299469142098378768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443482325) (lf 8265096208204882935862) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681444) (lf 129755190755396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046450943836164) (lf 878304191582781456) (lf 16375513156) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 7600815246673852039192) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 12818350088) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298289549712696230074) (lf 738671705165299720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875818004) (lf 819747502097350696) (lf 1062960569982451786) (lf 10478164982626875818004)) (node (lf 1532077) (lf 8043555121041219354652) (lf 1532077) (lf 1532077)) (node (lf 7047258181) (lf 945860935041040404) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281824) (lf 90169349013516) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 90169886736517) (lf 3506497) (lf 9002839851673342902292) (lf 90169886736517)) (node (lf 15369314469) (lf 1080971125435793466) (lf 15369314469) (lf 15369314469)) (node (lf 16175079631) (lf 9297942734051098345516) (lf 16175079631) (lf 16175079631)) (node (lf 110620845065368920025317422) (lf 16375513183) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3154255887) (lf 3506545) (lf 101166210285606) (lf 3154255887)) (node (lf 1351139264859291684) (lf 6862945479326081286160) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1843415) (lf 8043735292514105196622) (lf 1843415) (lf 1843415)) (node (lf 16980549845) (lf 129749620613190) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 15838576744) (lf 5838675991)) (node (lf 30239992635415) (lf 7822203197156533583896) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218653) (lf 14966128648) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 1062939679260966920) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572181645) (lf 1008913530189774888) (lf 121506572181645) (lf 121506572181645)) (node (lf 175930450837536) (lf 9150422815860589019164) (lf 175930450837536) (lf 175930450837536)) (node (lf 7047274535) (lf 1004403882979688484) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 9002776796880513089548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098481635332) (lf 3408207) (lf 1098959680724336660) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 981901280086278228) (lf 127005875314855) (lf 127005875314855)) (node (lf 102157552558725185994768402) (lf 8855401020266358947884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657386792662171752) (lf 1099000916571226162) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 11409063978) (lf 10035172900632860393480)) (node (lf 1360112928808026126) (lf 8264925050528321617936) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 67626072694859) (lf 9150666041026793046100) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 115461539561554) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 1080971123154092056) (lf 990893080071340088) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 8265069170114444247064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 122604942295052) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 16375513096) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 1008900885470511148) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 6715389554328785485864) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 105014367158308) (lf 1925227) (lf 1925227)) (node (lf 3473689) (lf 8707691942095406694412) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 9003001976861882023948) (lf 1106053)) (node (lf 6509830161) (lf 1080959579020197934) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 7822257249148155150376) (lf 6241738821) (lf 6241738821)) (node (lf 8389501035) (lf 122606955855914) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 3539291) (lf 828752496087728164) (lf 13624500363)) (node (lf 101716168335525) (lf 1080987068958376032) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135158293) (lf 9298113871936450363438) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 14965850180) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 878285499884830736) (lf 111063023042616) (lf 14161240211)) (node (lf 12282388627) (lf 6420169582758764707864) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 122605478772744) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 738667307118723080) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 134148204068932) (lf 6107389979)) (node (lf 16711622809) (lf 7895963154052764991516) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 129749620686856) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 101165002326036) (lf 1409359877)) (node (lf 1400995) (lf 1080971125167358006) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 8855419032465845207080) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598572) (lf 14094426194) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95117487743109) (lf 3211625) (lf 8117513238520078680100) (lf 95117487743109)) (node (lf 129204361732267) (lf 8855121781696298680336) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098999269653364884) (lf 8855446061760190873654) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 134155384815684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 963859940119330832) (lf 15838576710) (lf 10537312403)) (node (lf 12416491669) (lf 9150341748868272947224) (lf 12416491669) (lf 12416491669)) (node (lf 68725987057693) (lf 6375915528) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 990873288056143880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 927833893154439208) (lf 9003002015344788996178) (lf 86322065875085)) (node (lf 16980074669) (lf 9297933718055750565916) (lf 16980074669) (lf 16980074669)) (node (lf 7315693605) (lf 105013293416468) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 8117306059743079727116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 81370840334356) (lf 4764803079)) (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 1843345) (lf 8264961094718503436332) (lf 1843345) (lf 1843345)) (node (lf 16175194287) (lf 122607492431922) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239495) (lf 3277173) (lf 134151559610406) (lf 3154239495)) (node (lf 95119232770189) (lf 8855193839290336739344) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868569) (lf 8265105228598277226574) (lf 16711868569) (lf 16711868569)) (node (lf 8121147495) (lf 945866978798223434) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893331) (lf 878296495538143256) (lf 945853783786160178) (lf 10268893331)) (node (lf 11437512781245968597014) (lf 9297942723055982067736) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9298167940976811344028) (lf 134153237331976) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527069) (lf 91266444738568) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 1134999476013858856) (lf 270363) (lf 270363)) (node (lf 565315) (lf 8855392004271011168284) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 105014366879780) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 9395814412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812045835) (lf 3539279) (lf 8117315080136474017828) (lf 1812045835)) (node (lf 6715398561535624495238) (lf 1117009268907638868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 9298167914032467279916) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194349) (lf 105015709057080) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 3359103) (lf 129753781469226) (lf 1224996691971768328)) (node (lf 96218744414351) (lf 7822239221555506102288) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 1062964968028889170) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84626873552489231146975240) (lf 756690501989851164) (lf 111055641034820) (lf 84626873552489231146975240)) (node (lf 8120639543) (lf 8855392002071987912728) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 945832893937762316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 101159633616904) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 1116987276527599660) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 8855211866882985787432) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1098983323445657636) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 990868890010025996) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 90169885884436) (lf 1597573)) (node (lf 15100813469) (lf 1135002774548742190) (lf 15100813469) (lf 15100813469)) (node (lf 6241738765) (lf 7822347321140702724136) (lf 6241738765) (lf 6241738765)) (node (lf 7584194605) (lf 12819300408) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 3408225) (lf 9002839860469435924516) (lf 24740957921293)) (node (lf 101166412513444) (lf 1117024662070427760) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327135043605) (lf 9150593962542034059310) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 115461539381316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 878294295977984016) (lf 129754720993336) (lf 15944596496403)) (node (lf 1515699) (lf 8043483061248158040088) (lf 1515699) (lf 1515699)) (node (lf 53332555816989) (lf 105014769303560) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 801717702841434120) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1080953531236483100) (lf 1062970465587003462) (lf 14698111123)) (node (lf 1414197357163462698) (lf 9150341751067296202780) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1925315) (lf 81370236354580) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 666609715228344332) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 115458653700116) (lf 2483134469)) (node (lf 55528357437477) (lf 927848738104918074) (lf 55528357437477) (lf 55528357437477)) (node (lf 12322920488879339913230) (lf 9298167911833444024360) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 14764728412) (lf 7584211047) (lf 7584211047))) (node (node (lf 702640716170477700) (lf 3178861) (lf 9003001990056021557284) (lf 702640716170477700)) (node (lf 8633859947400709554314) (lf 6346382602065745772560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248672278) (lf 8265096210403906191418) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662549) (lf 115455096930374) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 129755928952906) (lf 10268876933)) (node (lf 2007205) (lf 7600833261072361553944) (lf 2007205) (lf 2007205)) (node (lf 8389369885) (lf 122609103093768) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227553884) (lf 11006148616) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14832345243) (lf 954870334661230632) (lf 1099008059235991656) (lf 14832345243)) (node (lf 2072733) (lf 7895990175650529263644) (lf 2072733) (lf 2072733)) (node (lf 16443613413) (lf 1062972117538930708) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 6789149493632830849036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 8117477200926966628372) (lf 11208351879)) (node (lf 56628540153895) (lf 981897981551394894) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 8265069181109560524844) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 945860937054306354) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3424633) (lf 1062940778772856870) (lf 9731956871)) (node (lf 130303739125901) (lf 6715389541134645952528) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745049) (lf 8043744303011894837332) (lf 1745049) (lf 1745049)) (node (lf 7986667575) (lf 122609103339594) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 837759151089598488) (lf 101162049634360) (lf 12282159251)) (node (lf 135802102669463) (lf 8855256894083166552088) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 860277698176778252) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 11945787400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 878301994438541356) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 9298140883638609985564) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 909817291058266148) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522833) (lf 9396092940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033287691) (lf 3342675) (lf 97867541135396) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 9150404811357684154414) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 1004413779926663224) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3506559) (lf 93465468239914) (lf 1204243)) (node (lf 855780147877691534) (lf 7896161305839299887120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 9298240000213807661152) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515448) (lf 120953259155548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893333) (lf 774704900767768604) (lf 945866977925742660) (lf 10268893333)) (node (lf 3825541145) (lf 9298140881439586730008) (lf 3825541145) (lf 3825541145)) (node (lf 2105569) (lf 1062926485121916940) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 115454224400392) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 878301994572759086) (lf 1826967) (lf 1826967)) (node (lf 7181393995) (lf 7600842277067709333544) (lf 7181393995) (lf 7181393995)) (node (lf 16846266603) (lf 91265841004582) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 990868890010042380) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 747678906567671828) (lf 1204363)) (node (lf 1008894837687255184) (lf 927848737836482614) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7315431437) (lf 8265096200508301541416) (lf 7315431437) (lf 7315431437)) (node (lf 132507057873069) (lf 778308) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946263557) (lf 3514795) (lf 90166933356580) (lf 1946263557)) (node (lf 32438747504683) (lf 5756068777307456864272) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916693) (lf 9298276001523035996206) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867109) (lf 122610311200836) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182728842672787832836) (lf 878297594512916496) (lf 14093533252) (lf 10182728842672787832836)) (node (lf 1466517) (lf 9297861658262689251352) (lf 1466517) (lf 1466517)) (node (lf 8389369947) (lf 122607492284424) (lf 8389369947) (lf 8389369947)) (node (lf 16846315707) (lf 990868890009567240) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 9002956974950468698186) (lf 1286173)) (node (lf 12550758555) (lf 6862963500321660567580) (lf 12550758555) (lf 12550758555)) (node (lf 8929278100447367282850) (lf 122605479182356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 666609717644263436) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 134150351650836) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 981891933633462330) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998050958) (lf 6862972516317008347180) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960495) (lf 15839256684) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907479523460) (lf 3375473) (lf 6789167522324991524902) (lf 774704907479523460)) (node (lf 24741897609229) (lf 8855139796094808195088) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650839) (lf 9150593969139103825978) (lf 16577650839) (lf 16577650839)) (node (lf 16712114405) (lf 122610311200838) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822122132367603810436) (lf 1116982327450206224) (lf 134154512400466) (lf 7822122132367603810436)) (node (lf 1499191) (lf 9150359763266782461976) (lf 1499191) (lf 1499191)) (node (lf 139103053766869) (lf 120959097602056) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180253) (lf 909817289648668680) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805813389) (lf 981891932425502760) (lf 10805813389) (lf 10805813389)) (node (lf 1564855) (lf 9297942725255005323292) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 12819136548) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 6567806579146423091212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 9002956945263654748180) (lf 13745036271621)) (node (lf 100617059377319) (lf 1080977173353726030) (lf 100617059377319) (lf 100617059377319)) (node (lf 63228026216531) (lf 8855392013067104190508) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856946281) (lf 122607492726834) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3187075) (lf 990883184466690086) (lf 11745222791)) (node (lf 15906218125) (lf 9150359758868735950864) (lf 15906218125) (lf 15906218125)) (node (lf 2039961) (lf 9298140914424935563348) (lf 2039961) (lf 2039961)) (node (lf 16712130743) (lf 1098989372571549770) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 963859940656201752) (lf 8117477220718175928376) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 8855274908481676066840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 9396019212) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 13556596744) (lf 1007735) (lf 1007735))) (node (node (lf 10551960966120767406094) (lf 954870334929666092) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 56630687948871) (lf 9150666010240467468316) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960349040680) (lf 1004418176631062564) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293461) (lf 828739301813977100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3424599) (lf 111061680865316) (lf 9597722763)) (node (lf 57727112241189) (lf 1008926174237950042) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 9297996778346138517550) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332435) (lf 990893079467360312) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 89620667195420) (lf 11945951282) (lf 5570453523)) (node (lf 8781505959233624260750) (lf 9298113855443775946768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 105015306608690) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 1062972122370768988) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416458905) (lf 819744752848519196) (lf 1098989367538040900) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 9150666008041444212760) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 942183) (lf 738671709124853780) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 990902974870536200) (lf 2023615) (lf 2023615))) (node (node (lf 2214830105) (lf 954858789453594670) (lf 2214830105) (lf 2214830105)) (node (lf 58829979607051) (lf 9297942731852075089960) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943787) (lf 1099000915765919782) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 909804097522712588) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 9002956940865608237068) (lf 286725)) (node (lf 270361) (lf 981891932828155950) (lf 270361) (lf 270361)) (node (lf 1053955576127045770) (lf 8855256902879259574312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 828755796300333098) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3440987) (lf 134151425392676) (lf 13624270987)) (node (lf 57728185999397) (lf 1135026963804553306) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 8265096203806836424750) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 138551552344099) (lf 134152364916786) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 9298239956233342550032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 122604941836296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 1099008064269221996) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 1062970465587003460) (lf 3959644179)) (node (lf 136901614297257) (lf 6715371533333206204444) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876163) (lf 9932890132) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 120953259130888) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 93468420816916) (lf 7158066364012550996100)) (node (lf 417827) (lf 1008906383028650038) (lf 417827) (lf 417827)) (node (lf 1495254456089526284) (lf 8855401018067335692328) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 9298240007368016167084) (lf 13557555274) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743115) (lf 3309923) (lf 8117477209723059650596) (lf 95117487743115)) (node (lf 90068884532266470469812234) (lf 6862873421732043227152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832803989) (lf 8855392018564662329398) (lf 14832803989) (lf 14832803989)) (node (lf 13724918087124272316500) (lf 129749620613188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046451145187332) (lf 927831143100301328) (lf 14093533254) (lf 10182981046451145187332)) (node (lf 1515685) (lf 7822176175558769311768) (lf 1515685) (lf 1515685)) (node (lf 53332555767837) (lf 6375899144) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 9932275720) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 878301994170105896) (lf 9003074068540780544074) (lf 10478164982626875817996)) (node (lf 1532061) (lf 8264916049926136627228) (lf 1532061) (lf 1532061)) (node (lf 7047258149) (lf 945837291984273428) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 6789140486433576091660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3522881) (lf 909808493555908628) (lf 1105927)) (node (lf 11611185285) (lf 1116994973108994106) (lf 11611185285) (lf 11611185285)) (node (lf 15101190289) (lf 6863008545114027376684) (lf 15101190289) (lf 15101190289)) (node (lf 16175194347) (lf 860288695843356722) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3539313) (lf 11140628518) (lf 5301739535)) (node (lf 1351139264859291660) (lf 7600815242275805528080) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15101255833) (lf 8265096221399022469198) (lf 15101255833) (lf 15101255833)) (node (lf 9298276040563618513108) (lf 129757338239046) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691175955) (lf 756694357796782104) (lf 16375513192) (lf 3691175955)) (node (lf 65424633258023) (lf 8264925054926368129048) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053717661) (lf 129755190755336) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 11140382728) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832345237) (lf 1080956280485314600) (lf 14832345237) (lf 14832345237)) (node (lf 21475885088) (lf 8265069172313467502620) (lf 21475885088) (lf 21475885088)) (node (lf 7449927719) (lf 105014366863396) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 97865930522636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098951421958) (lf 3440975) (lf 6272640672762163413028) (lf 9740061028098951421958)) (node (lf 100617059360903) (lf 1008922871206674467) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 8265123224305089069100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723052) (lf 105015709040696) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 115460130095146) (lf 1224988445433233416)) (node (lf 1360147563759878182) (lf 8855220860888101011472) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 50033349713947) (lf 9298239993616737894484) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 115455701016658) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 1116999920173121560) (lf 8707854095871248138296) (lf 18143619751945)) (node (lf 1515577) (lf 9150512885654113337368) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 76972189859852) (lf 1843297) (lf 1843297)) (node (lf 14093889000144529899614) (lf 945853783786012680) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1826977) (lf 1008913530458210348) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 7600833269868454576168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 122606553202724) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 76970512121868) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1062926485121990668) (lf 1138821)) (node (lf 794657) (lf 1080971124630487086) (lf 794657) (lf 794657)) (node (lf 7315480645) (lf 8264979106917989695528) (lf 7315480645) (lf 7315480645)) (node (lf 7584194661) (lf 1062972119015325738) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 3178845) (lf 8117396144929766834212) (lf 7453250302387237781643)) (node (lf 101166412513444) (lf 1117015865977405536) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327672045637) (lf 8265105211006091182126) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 111063492804676) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 115461069619256) (lf 14161436819)) (node (lf 16308953267) (lf 6715317487938654404632) (lf 16308953267) (lf 16308953267)) (node (lf 53332555817045) (lf 105014366601224) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255266907) (lf 747674506507681800) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 1099008059235991620) (lf 10537361555)) (node (lf 1116994424628641944) (lf 8043537106642709839900) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1892547) (lf 860288693830090772) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 1099008059235991560) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3326265) (lf 9932668948) (lf 2483101701)) (node (lf 1466531) (lf 1116999922186387510) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339946054) (lf 9298140890235679752232) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135039063399366828) (lf 14093639762) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 95118293082253) (lf 3260777) (lf 9002956954059747770404) (lf 95118293082253)) (node (lf 129205167055019) (lf 9150269686876188377104) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 9150593966940080570422) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 111057050353734) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321931657349) (lf 963877532305375248) (lf 16375513158) (lf 86321931657349)) (node (lf 16443187365) (lf 9297915701458217795608) (lf 16443187365) (lf 16443187365)) (node (lf 8389369941) (lf 14965850120) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 1098959680723648520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 927848736896958504) (lf 1062970465587101788) (lf 121506572230805)) (node (lf 16980074653) (lf 6862972507520915324956) (lf 16980074653) (lf 16980074653)) (node (lf 7852564549) (lf 122605479460884) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 738667311682322444) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 1062930883168206868) (lf 4764852231)) (node (lf 30239724216359) (lf 954876376337989667) (lf 30239724216359) (lf 30239724216359)) (node (lf 1974417) (lf 9150404810258172526636) (lf 1974417) (lf 1974417)) (node (lf 16040943823) (lf 105015306403890) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3309941) (lf 828753595465138214) (lf 5301723143)) (node (lf 130303739125925) (lf 9150341744470226436112) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843413) (lf 8265123242996786741326) (lf 1843413) (lf 1843413)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893319) (lf 783715955561054232) (lf 909828284765208632) (lf 10268893319)) (node (lf 101717107957927) (lf 7600878297068635340824) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 134155384815624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549869) (lf 1062940778772611080) (lf 16980549869) (lf 16980549869))) (node (node (lf 270359) (lf 1135014319756378152) (lf 270359) (lf 270359)) (node (lf 581699) (lf 9150539909450900865052) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 90166329393188) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 111060070252556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2885787659) (lf 3162451) (lf 747687705076613156) (lf 2885787659)) (node (lf 8486322024707362447522) (lf 1135023667417153620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 9150666019036560490540) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952557) (lf 101161445670968) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 3383707) (lf 134151828045866) (lf 9731956877)) (node (lf 131403384971431) (lf 9150404794865009737744) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 8855446081551400173658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330320810210796666888) (lf 756694358065217564) (lf 115454224416836) (lf 10330320810210796666888)) (node (lf 31339772715033) (lf 9150539907251877609496) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585337444088922144) (lf 990868890211549196) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 990893079265738760) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 1116999921515298860) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 9150359772062875484200) (lf 6107553867) (lf 6107553867)) (node (lf 8255266859) (lf 1099000915631702052) (lf 8255266859) (lf 8255266859)) (node (lf 3490077) (lf 76972793823244) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 7748371182666264117268) (lf 1138823)) (node (lf 10805780625) (lf 1135014320159031342) (lf 10805780625) (lf 10805780625)) (node (lf 7315480589) (lf 8265069178910537269288) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 12348809272) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946296333) (lf 3440993) (lf 909817289648930852) (lf 1946296333)) (node (lf 12349415590) (lf 1135039058432458864) (lf 12349415590) (lf 12349415590)) (node (lf 12544308438262509879316) (lf 9298167915131978907694) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 115455096930372) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 774708755769425936) (lf 134152767569976) (lf 46730922074131)) (node (lf 12416606373) (lf 8264843990133075312664) (lf 12416606373) (lf 12416606373)) (node (lf 6241869909) (lf 1564680) (lf 6241869909) (lf 6241869909)) (node (lf 16980599003) (lf 828739301008310280) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 1098999263142838342) (lf 14698111115)) (node (lf 1414197357163462682) (lf 9297915703657241051164) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1925283) (lf 122605479165972) (lf 1925283) (lf 1925283)) (node (lf 1056881) (lf 666609715362562060) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 120956211920916) (lf 4630618117)) (node (lf 10773096719422698307588) (lf 954870335869190202) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644899552838074382) (lf 9150666016837537234984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 14967079004) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 3244397) (lf 1062939679261524004) (lf 774698310208405636)) (node (lf 8633913990596238000266) (lf 6420169578360718196752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104422856248573974) (lf 8855392020763685584954) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028069) (lf 122609640030278) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295441557) (lf 1008913528579162128) (lf 134153975529546) (lf 14295441557)) (node (lf 2007189) (lf 7822194189957278826520) (lf 2007189) (lf 2007189)) (node (lf 105181121531399715726983196) (lf 115461539381256) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 14020102025498824900700) (lf 828752495148040200) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88521223348365) (lf 963862690173468712) (lf 88521223348365) (lf 88521223348365)) (node (lf 16979959965) (lf 8264925057125391384604) (lf 16979959965) (lf 16979959965)) (node (lf 15906676901) (lf 1098983322371915796) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 8117315066942334484492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 8707773011286746021908) (lf 11208417415)) (node (lf 56628540137479) (lf 1008919577168183374) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033618231379) (lf 9150512896649229615148) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 990896933328093234) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3449251) (lf 1098969576328691750) (lf 11745239183)) (node (lf 11611185293) (lf 7822194185559232315408) (lf 11611185293) (lf 11611185293)) (node (lf 2040033) (lf 8265105231896812109908) (lf 2040033) (lf 2040033)) (node (lf 16712130803) (lf 1062960575552520266) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 878304192119652376) (lf 1062950674377506872) (lf 14429642899)) (node (lf 100617327796375) (lf 9150404799263056248856) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 738667311078342668) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 12348489736) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 837764099630121004) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 8855446047466539712540) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1004413778584485924) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 129751768203276) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885902347) (lf 3424597) (lf 101166076067876) (lf 2885902347)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 7822257252446690033710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 945860937456959544) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 89619861889040) (lf 1098971775352242218) (lf 1812111379)) (node (lf 1071961176664260774) (lf 8265096187314162008080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 9298276029010826690656) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 122610311299164) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393367) (lf 774708756574732316) (lf 990902974870536260) (lf 12416393367)) (node (lf 8120639529) (lf 8855446045267516456984) (lf 8120639529) (lf 8120639529)) (node (lf 1843361) (lf 1062972117002059788) (lf 1843361) (lf 1843361)) (node (lf 2056383) (lf 120952453627912) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 837765199141748782) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 7822203205952626606120) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 122606687125542) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 1098955282677547020) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 7453232284685629177876) (lf 1335435)) (node (lf 1335331) (lf 954870335600754742) (lf 1335331) (lf 1335331)) (node (lf 7315628045) (lf 8855392010868080934952) (lf 7315628045) (lf 7315628045)) (node (lf 139104396091621) (lf 1826884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020005381) (lf 3539297) (lf 1062939679261229092) (lf 3020005381)) (node (lf 58827026571307) (lf 6198790635077291409424) (lf 58827026571307) (lf 58827026571307)) (node (lf 134705007206611) (lf 7822257256844736544822) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 12818645060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 819744752043212816) (lf 14764703812) (lf 83418980732527781374738436)) (node (lf 2007219) (lf 6346436649659320827928) (lf 2007219) (lf 2007219)) (node (lf 6241869853) (lf 105015708942344) (lf 6241869853) (lf 6241869853)) (node (lf 16846250203) (lf 76972793364488) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1135014318951071772) (lf 990902975675990090) (lf 51129237020685)) (node (lf 16845856939) (lf 7600833263271384809500) (lf 16845856939) (lf 16845856939)) (node (lf 1876069) (lf 909832138022010900) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 8707529812508821061644) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 828743699860488212) (lf 10000375941)) (node (lf 11611218085) (lf 1008908582051905594) (lf 11611218085) (lf 11611218085)) (node (lf 1843407) (lf 7822203208151649861676) (lf 1843407) (lf 1843407)) (node (lf 7449927759) (lf 15838576735) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 3408241) (lf 765703200681836582) (lf 1171471)) (node (lf 59926403964965) (lf 6346436645261274316816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553951382) (lf 9150666026733141884986) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 6980100166) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 14764802140) (lf 1237015)) (node (lf 31339772796967) (lf 9297933715856727310360) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733455517) (lf 120952655151112) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599021) (lf 945846087204503560) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506840682637) (lf 1008898681950502947) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 8264961085922410414108) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 11006631972) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 6789167508031340363788) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 990873288862040084) (lf 22541666230281)) (node (lf 96218610196615) (lf 1117005970372755534) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618214931) (lf 9150539918246993887276) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926084186217) (lf 1062954527366152242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3219847) (lf 1062940778773151782) (lf 13892968591)) (node (lf 1062944631225090188) (lf 9297933711458680799248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1117015867253227672) (lf 8855446078252865290324) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577880279) (lf 1099000918181838922) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 963877532842246168) (lf 8707773031077955321912) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9150422813661565763608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 14966423564) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 14764703752) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 981879287706239020) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 9298239962830412316700) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004648) (lf 990896932388569124) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326229) (lf 7453313345080875483148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10403029131) (lf 3473751) (lf 115459727441956) (lf 10403029131)) (node (lf 31338833174537) (lf 1008926176385433690) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 7822347324439237607470) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 122607895380024) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 95668450910254) (lf 115460666966066) (lf 10134659219)) (node (lf 1466419) (lf 8265123208911926280208) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 12818571332) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114361) (lf 129749620686943) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302635278484) (lf 878301993364799516) (lf 990907372917112900) (lf 828750302635278484)) (node (lf 12416639145) (lf 9298239960631389061144) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 1062960569982205960) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 954870335063883822) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 6863008542915004121128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 12819185706) (lf 16846250187) (lf 16846250187)) (node (lf 3227941) (lf 8707773006888699510796) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p34980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11de1eb847687470eec1d14273845609ca137c22b04dd09d61158274856f08b415b447f87ae11fa23cc3d708f109b6115826c897f158c25f435d877a0d721b0c3bd06c10c4e1178312857308b415c440787aa101a204c3d5081111f61eb847c8a17158428545078ac2141a282c5610a0914262b08508a51716dc945527d87ae49f2937c22d24dd47fe1de91fea49703e4183924b02494b9602a8270a5c705c4970c8970fc7235c3f152df853a41c217cc26d04e6173417c52dd89ea07e23fac7f503b94b6e29292aca5b300ec1ed52d7824a4b5692f83da91032274440482991ae20a2969c05503f14b463268670a59f017c7ab52cd8d4e4b2e1ed8851119d409607c90daa043408481252c98fba233a963c61b0c3e1672962c19723c90bce3c182f303f14b0e06e80db004d0f6e1e683daa58300542c380bca57f163c00d8270a57b155c3cc856aa5771e64293811b254248dc959447b87ae11ea810d2bb2042125486952bb891a122480e52b98a4e4ab295bc3bf01ae47b295ac58101794ace100818303494ac6246917e90f71e442ad92ab08ae220c44288ef11ca224c43d856b039e12d2957c7910a4e4a84101889f034a1fc642487f0a55b083c94752ab831a1c4422b84eca553085c0bf456f8aae15ba953c6490c8e1672952c3bd02a20d72951c89711ab235c46a52a18aae080c293856a96470ddc1bc836d16454a7e100928f18394a76207841d20014a6e40f884aa53341848c4848b23594a163b587730ea9436e1e6803b0246497c1ed447b8d2611ea5abd28516ad409681290db0916435a94bcdb91de6122c7565295a24a40f4245913c88f7043c23d529398422dbc02f8afaa52314c42918bd8a51f155c3cc856b251b488c1e3528b80820b6c05e528983be07a40bf52878bd601bc2bf82a51152203e41d880ea50b0dd41b58c08a507079c0fa817e96af2d5c1b48b2ca503041423e527f8ac6157c26f527d8ac2158c23b527b8b9e17343c14307844e0c1a93cc21102fd40661eb810508f5405e93c90170906406293cc491091642b290fc79d243d49de1eb847aa4eb170c02685df00ca49ce45887c591221f1242ac9af06ea256240bc855102d49c606282eaa4df180c04682b685f70efc17d52698b4a177a933c2f720171954328859c9fe3499c7f88fed081e402a7f8d26724d210347f8526d8b4a0f6a935c229051a0d8413a52698826499e7ff8ffb08323fa2932c4150822461a428c89110a1498e07d8039091a47ec8fb81228fbb22443ee526186f61a9a92fc8530fbf20ec3ef4f839f063e2c2448f76a4bb162c2c68724a4b718e406282e8a4b31e2438386110a3a1cd4333925791c6239445f52558f16083c1e352538c72184c33352518f1a0f122b6c5570f2a15b27c8c0af01523e4402a8026a49f16b42f5822500de2344152924d90161fea925c81f0fad48ce919879b0f05219e03d82a4903f237440f47bd8c2a184463647b98f7216c42d6918e8f73427c2d490a0886b155c43c887d0f7a1ee444988670ada074421a5249821e11fa923c7c11099491601391d106220d82921c041017949060418404a47f064c0c88404a47b20f491dc8ef102d48e62ab856d034648de44a87eb91ca1faa91ac85510c548ce38a87130b39092e2fd8658817b08a412540b98172003c05e4271845609c2918c083080d48be2ff84070806007c38d859ca45b075c074522b830a13ba914c6390cd1489e0418408a44b1c6c2378506a447211444dc89d113548861b491b6a3d700fc8f58026a43f191c3c1521d8ac20eec3918782a437125407c8124a433169c11d52178b96014c1f4521584f6484e11c921180c6483e3fe87c191be1f02906c04d02c20192905c2210ff608ea904c79d0ea9481e1448238a40b1ea442552038ea618aa900c72d09261aa2468c221006a0b0c11e48b791a222da3d8c7b1119a1aa28ffc6e702ba0d8242ec85d11ba1fea8fec48d01f604928fdc5b1047947e609291f790021f6e45d87daa3eb13bc0ee888511ca1fd28f9c1450d9e05cc37b91f18fce227446c51ef83c6078417d877906c547b632682faa3cb1c5c28347b587aa180c04684068f5b168c3e087c50f5a1ed446588b10d4e15f42ef4007800e00148f251eb820203fc0fc51df903e23744644807a3be201a8f4c3bf05f1479e2b2865708793e460d681b7015207e407f822b016a009c0d681b71f21479633b8306a3c705441c0817e90b3224442c485591de22f23d4c7a910a9478642a91df91ba22aa405c8dd101520be209911e82a7054c0fc47b78f6e20ba439c7b110e547762e183e6a3b7177c456c7ad1159215e3d68856a3b300c4017907885eb0efc17a51d7866640ba8eac8dd100d474e2e285de8fa32264317c8c30fa1055e0ab815b004d18ae31785830c5547460ac8155004d473e0a7814d004d473638b81930a0d472e06280ea8f7718e43ca8559018a08342b6889311321ef43dd88830fa2230427780e9082e199a8e4c09501c9471e7dd82c321d947167d29085058241c28e1c2c31fb147068e09153082245728e0c4150836453a8dfd1bf22be10748a751bf882e10448ab46a38b461bbc35151bd891e120c8b14239844208e28ddc7710ede46e602a8f9180ae07e2792d1b91e4a00ac0178f909e4b46e479280351e1546e6016803300723c328dbc20f0789) (ReplayFast.packedGroup 6 0x7c41b1530381be4c0a9efc5df115a21329eed2f325d54f6e43e8896a60f4c1c21953d9910a22529ebc83b09dd4f561e381a727a71fbc42253d1818e03a29bbd37707b54f3e31b93cd818e49929e5c61127454f2643c88930add4f1e10980af01e506460c78191004d4f161268296a787050c0b953c18d0e4062432c88510c91f3e0b987cf01d54eae31c80c51126226491d862f1182496c9d580e8a77f1e349c453bd8f1a4d5a9ddcfd31f9610347e753b990c610ca9dbc41122454ed636f8782a7670fbc9d8c64308651a363468782a75f190c17453ad84764e9c93453ab8582199a9d4c5df274f22b43fe53a5a74a106c20a911aa74b447c2089130a747031431c9264a7431e341e35307a60e03a29b0c1ff26c248ba9cfc62f11324af29cec0c501d14e6e3c592eaa7332264460862f112648ec0628639245249c414180eaa72f060c3848398a72b17e41595393841e1e642b741538ac6054a9c8c78d271f0f1c9c6c735271722ec41f5389841602649ab5387825e04a40135385853a0e62335c0bf03ae19aa970c56f25c205ca9a8c79726a14e0e1268292a7030bd417d8651056d1f3e3f187cea6ff075c9ab537d83064dee0d387eb112a4af29bcc23b26ef201442953758fa215ba9b9d23b0f954dc610b935f26df07c40bf536d8e220fbc277536b878a1f9c0b953698e46142a9b3c6210b394d9605680a7004d4d8e285850908da154a9b0c1830a5a080c44a87eb012e069a9afc21701e54d760a88360a64b18dc992535b818a4d5a9acc03f01694d5e1e3932d01d14d5631c9350a6a7035c15491e8a6a34cd49a7d3170ccd4d363f687e302e14d2e39a88eb8fe223aa9a4c18d0e220e62072c27b01c94d1e0c684eea68b0a6c16f534382a20d8a9a0c7ef10554cfe15a83a2a45b48b40d3533d828a05ca99dc1930a114ce638384eea61f20ec4744133842204cc0e5530da61e199a45ec709239218e414e88bd247620c498682e8a66f046c0d2466b87320a6c8f446658cd61d64332533584024cba999d3292663211444d856ea65f1e5c1e3532d8fa62112995c0d723d14ca63cc83c6a64f035c9825325818e10ca991c8c10cd14c860c181a6a63f020c05d531d834e48de91b92eaa6371c5c28453198eae0f1a98bc847118d4c563d3884aa627028430a82c8a6230dd41e0530f918a15ba3f3c7e710894c360eb8398a6170614383845709d94c2631b8668918b226c462530790c61f2a982c64d23d14c0e32b91e8a603190c17552ff9eb23d9424a8f26a5fb21cc42747af91721eba97dc70709d94be692b8734a5ef4bac97ac73525e722ec44a52f18506420a977c84525db226c97452ab90a21fda943c8a5112549b63d98892a4d7002c3fb526783ba229a932c0e90cce1f563ea88c6a4c716bc96652538e0e237a927c0c701d5491683c92398b5e421a917c78b0a5a4baa915c489205d48867898f6305823d4290fcfd5228a0b04875521b8c9a0bda41cc3991072227a90cc7330b521cd27c8c03f1f21482e2d7920a85e70efc1795215844a4a1a900d26b04e147ee1de92448f7714443dd42f984560be243dc6cf10f547be1df9266a3bb080c91c51cb805e48522b5c7910ad547263c4925296af16a490048f583fe4722479c559255523c620b926491df00c493647158e2a487a476cb2316ad2396110926291c70b0c92748678be2219a46fc559245523760f291ee91af0f3c8ee48cd807247ea461c221243122763cc922091230f54917488b8076486a182c227060908de1108236854f089415342a5844a0a921ffc3d107fd212610591ca87c70f3c1f143e9879e0fa212dc22304b5096611182588477088411d423d844208f2184c2270611119e1e9846687cb0f3c1f243e7879e0f9a1f5c3cf07d5118e1e9846288d70f4c235446587a61192275c55909d513be2ac84ee8867157421947f390921fca423c849108d20e64248838905b212441647d590921f520eec89d03b91fbe44e87ee90c32274430486b913a21aa41dc89d11151f4e44e87d28fcf22743f34805907620123e3c83b0f8d209641d88248017224400548c191862302434c8c310d12056461881490ef235c43b487d91ae21f245dc8e511c52216472888490bf239442f483391ca20ca409c8e51025229647788a48f6723bc3d9488391de220a43cc8ef10f1218e4778862906323bc418482791de209a45cc8bb1199191646f86449143237445047a791ba1e9a437c8dd10dd1d9e4798766915323c43b348a791ea1d9a452c8ed0ecd191645c86448aff22942bf48a3914615fa450c8a10afd1fe6454857e8fef229c2bf41dd8fee07723f9c7f903b91ece3f981dc80171ecc00547af8f5e002a3d5c7ab00151e9e3d3800a89db156427644b58ab612d2259c55b096512de2ad84b68863157421844378aba10da217c55d085d11a61e98468a5d7155c2b545698aae15a2962c56125894ba610792bca3cb15848f2528187ae4a02973c20d0ad946de3cc91b6a47f0f5491f524187aa4902924c6932491489e1ea922691a316b4468523187aa48c290bc3cf242d48962b09224a3db0efc8f651cd8a82473217bc3bf05ed0bf61df82fc887b159421e42b1845a0ac215ac22d05690ace11682b28a071584281440b87aa102a202c3d50809100e1ea840286bf0ef41af4363877a0d8a1b2c3bd06c9)) (q (ReplayFast.packedGroup 6 0x38e2680c42b07cd19ee33d8d011a4a351c2078d31292a4f042f58d14a783103c69893070ce61a041de83bf1d4a09dc136826f002e162c69b840909e2106469e4ea5a92a00f41de83bf1a2a34dc15f8239100621441ed8419083a120469e8ea51a054c1e207803d079a355411388a30ff2215c4028ddf04ee230a6efc3bd077e09b41378047002e162c6958d31080e10ac46b4d558b8634aa680cd0f0cf7089c1dd83bd077e19ec13b828904da09bc6e38dcd1bda37a402380170b1616342de83cd057236ec2f5840f1ba6101c21588d710ae3554451467b9a02388433d8dc71bd2103c6e985c3079e089ca4a8dbb0bd63a543fb86731aab1a046ec83bd077e106420e8ddf1aaa127c752c4f1010611f420480190b1609d274ad4951b7617ac01885c3009a0f3c11388590f8a214446b83e900ca0f6c21584af02c2120420c94c31bbe13c42b88dd909be1a0437588a11156522267fc031083a103c983467b8b8601341e782270eee1e040fb81ed005e4f0467f8ea5118619ec3fd88030ffa38243d487c5115a52541f480630bba10f474784af01c6196c2f488a108a619cc34084cf0ae23a5428484768cff00bc33f53c1805e170c02683cf278223bc4258853109a1ea43e38805115a235c0328063047217742ef8205018e02643c786150c6e49929e0c02f2782538620e840f11864c1e2e1804d0ff6200c3fe87a90f8a22b446b806500c6177410280c70cba4c1a9e0c481005e170c02694df0f520fa425788c310061ff43e288ad00ca177c0b086eb09be15c477c8491090636c49e08eeaa9bf00bc3fd88c2a92b0eec1df8edd8c06023415c4d0187760efc7558ec91a0237b478383cd007a19ec708841d081e35e476e8083292919fe4298805118519ee2e1804d044e17ac15f82390ff6200c3fe87a911421f1445688d707d21a0433f867b00ca17742ef863728ba1e3c44088a6a9bb00bc46154db8b860f3c3d488a111ae17c42f5842b080e3b5aa6cd3a70bb9535e2c68312a9ab10ac2f283f1246234c2a69c5a72752230a3ddc18d0e221eeaa68c5b10475533e9078064a99b483c11c54cb8aba03440ee47ab90ae1eaaa64c36d1549524607c9490a98f002c40154c5807205a4a4854c3877a0efca60c403080a52fe2c594bd802e09d2913c5f7244d52ee00b80b4a9734ddc11e54b78b860f8aa5ac4f1244d52ce2b884dea9631d4c0e483b8a95f12541ed54ad833a1c9c1dc54ab900222e435254a98d0e1b1aa53c3bb077a043c3498312a94b17dc312534581224d12a51c8b70c31528619a8702a93f0eec1df9492a93b05a493a549b86d6313a930c3bb077e4e521b8c67701f20dc41838823103e1f74464812306f21a9a1b8c36d06d652621b7c67701f20dbc1838823103e1f74464926102450dbe1b783712933048c96486a6a92f15c42a954958c060ae2a49c0810561524609191f71185523e2e1804d07d1523601c8123291747dc11d54898b8649a2a43c23d0d4e521645c8800a90719dc35354818c72199aa3fc709114951f6413883ca8f71e5c9abc20b26ad51e6116822b05ed51de22b83ef0a2e4662348c79f0ce11a36348868ca8eb1c2439a53e7804e4b0c9f353b1812e07fc0d3487381a24ec22bfc8730afd51ce3b587790ce14ffe3678145096d48be3c5820327fe48baa02c20d018e50142b75471805e0a142d8946f80ca483c11d546d841251ae0b887e3112e15baa34c1990e46141aa00c78b2801519e06980d5004d4cb699683c8a8cb060c3848396a8c708349e854618daa052c1a6545f8a5a069aa2ec1450d9e12d2a2dc285210551662d983daa8af42148a282891ec551567ab9113051241da416c2091059514e29486110e124bda416c56f289620b444f5451a3a2009c1868360a3d7020411691eaa89f020405d5445a88a1ef4634544d8406061428a931ca8770dcca1d48398306080c91787091071512e1b9814328931b441a654479f920b0c83b54458f7a185c67a54438d9e50f446c889b110215bc0e784b4a6131764984544182ba12faa1fc20902e550f636786f49897050c0a28c4aa877050ca1851a19fe223c48bb841d23410426086810903f150e630a861118e12f56294852b0a222f52a1bcb3f0c222ceaa1ac6170c2a2dfaa19c5290a562c725e8c5290a56148c5e854318f224b8610492e0a85f003400b80baa85b1e34383851d271d50ae15e8dbca7e3052c9f85349853a4d22a14c399106620faa13c5f90569204631c829d058e204440a923b10860ba40e8932ea653083c9945425812a3e92a11c1ff0f12025c9e5522d83fe1f4c3f7922ca84348bca0fc7d101d14f3e3ca820d279d037606e826705f55076106937501d549b62ab814524da15baa0dc04b04b550663ba8506a82f0b4c31553f78cae4fdaa0ac4cf1841504e30082b6a823114ca07d30301be195c937843ca81b080c917540b8e0e1cd29a6d34d03555026294853517b1501e0aa835ca80b10cc4348898a80705140ee5401a5d64ffe97987329907031c0628c82a5ef1e2c97b53fda5860bea9fdc3d707aa14129fcc6310cd54fde06f82faa7eb0a7492d93ef07314fce0ec80eaa7e31b541a548eb91d6069a9f7c83310314fb61269270a697060c384934b034d4fae4758732a7d300fc05953e7855647a29f2c1eb0a114f8e45688a2a7c3097417b82f50ef2) (ReplayFast.packedGroup 6 0x340c018828b1a8e0d9c3b883bd0efa3024a5088ec98130ef41dd8bff03e607940bf8131026e137426c8113170e300c6048c0503064aba6a3c36b00ca1f1c459836d24d1340e16b8d0305b210746a34d55847e19fe71c887f1c3635541468e151b323554146867f04ee00c47108d0f02d20ccc6c24d55877a0efc136800d1b8d19fe19a83bd077e353433f8d55001a090c1364d559c1235546e3827724d222c442883db092a37a2704c03b1bd30ccc6844dc7877a0efc95a826e9b3336640188d169b3337a46e38277051a0cd43e3885307b63824764849506663662704c7c71c2a22cca4486ef1c8537a61de83bf0b0209141374de58b1618b26e3c3bd077e09b400680bc9b270eec1de83bf1a570acca5f82b090ff21fc74f85af066a3c0a68ac7c51a1d21fe2d285a3066a3aaa081c103029305242d385a51b8d052674f85b31bc9040e71c8df31b7a040c3b8877d02921bac43f87030b6a1aec68a8d931a2a0ef41df8d2b0b7a37a26efc58b0c49345614382891a3d21fe6f9887f0dd60ef41df838b04de16f468a8d2b05121bfc6a64d2b807a4eb268ac3bf1be60ef41c5826f0b023aac69286bb0512364a43fc6eb0ee20ef43be83bf0d2e1c0c1c5826f0b7a21fc69282892752537243fc03d1a2a4eb20a4cdf31b7a088408181491c360f3401e8d1504761fec40187fd0f521f1442888ad1a5623bc2408495091e12246ef8e0924d2177434d88a10c6639240268d0f07ce0fa403183f1018e5174219886910fd39261948d989c13170c7104ddf807a0ef41df8ddf0b7a170c13a8e6d1b323ae40068047003251c40b081c70279377e93486ef1cda39ec0268d0f07d2058425794b29a57040c6de8d151aaa00f411d87fd115a200c42887fb0f520f3434b822103ee07946958d0107b6177434d867f09021254247865b1142342469e8ee5095e0f8c21594d501e615c42294d15807a0f3411083bb077a0efc13b828904da09bc6988d55001a005c2c0858b1a360ae433b8d151c121fec3d488a10be2377a704c3bb077e0ae468a823d05760af43168d03076a02ea0a4cdf31b7a040c1de83bf02921204704803d07b6214c402823b047a09dc14482bb04de16042c58d4d0d8a18b2704ceab0b6a1b146c982891a49364e6f98e890b86088430383bd077e364c3fd88030ffa202c3e288ad0bbe177432d878f0c4a18ac2c585f70bf20aec13a8e8f1c12011c4338d250c7200bc98380629b2708ec0178d24829337cc6de81031c9205244598805047600f401c8eab066e364a724c3bd077e09dc143828904de34c468f8d4d0b0216346928d1b06620e3c3638d0902c21d3407c8d3d0922436a0a4c1491d12170c2ee8df302063aac32d874f1ba716d436385930c4905266f98dbd020600f411d880310a20f6c0a48ec91ba60cdc6cc4dd38b6a122c2488eb31d721a1c6e941499be636f401e81030476200c42883db0ff61ea41e68221077a0efc2e18d010bba196c724848b09224f041b38149008e013413a8d4d1a7a16042c5874d0c4905263c783e707d218dc367943d11b2220443584b503b2052421983f300154f0632d8df302060ef41df94c31bd139266f981031b7a34042e1803d0476200c3e287fb0f524f046848e4906623532a61c5810b16525631283b30c5139266a68e491a7a103414c8ddea7831e3c0268d0f00c60fa41028379028a50f48f8d1f102e14c1ea40881724e13bae32d85dc9dcb05eca594ec386d232a274ac5f7246139262da83bd077e0cc43a686c70b1a37a614c826e9bb316d46e9c74d0d8d373627884769b7712548124d01807a340411d4d0f809a019233fcd4d0dde347a33dc03902d20a14a37460b8d0e041425192768207386c33d81031c4238e43058de90cfe351a680c7fd115a522233fc03d0b8619dc11383cd009a0a24a6f867f0f5222841ed83e7091e122421583f11df23bac76b84f12985182e71c85c30cee089c1e683bb077a0efc3058d0f009a373413b826d04de005c2c582b91b7617ac20787f71ba6216468084069b9b170c11383cd081e374ca4a8dbb0bd63a543fb460b8cee0eec1de83bf0c1609dc144826d04de4c1c00b858b0bd60ae468a41038cf6040c6f28e5b007a529c6988ee504ee3762081c3cd020637347278ec3044200f4a538d311d6609dc33a848904761fec401880110a222e447786a91aaa37b630688a08207384ca538d3104ee040c6f48eeb007a37662448d7ba6ee08ea081cd3104ee529c2e183cd07760ef41df860b1bb219d42448ded04ea162c2c68313003a040c15c8d7b1b7600ec11285eb25560f6a6f6c3cd07760ef41df8047002e00641898d0f0b2623bc15c884b1b760894a6d4d3187760ef41df826d04de0064a6b460b807a08842e183cd0476482c40187fd10a222b41ed94890bba1a6c30588a08cf70eec1de83bf0cf64f047098d3100320c4c2c6868904de3aac7648d4d1bda3c1c13b803129c134c67098d311c91538e026816900c934c61dd83bd077e09d42c68313020609b413b94a729ca34c46e68eb329c63662a72cde91dd636c4a71c03d11863a9624593769a630eec1de83bf04ea1634189801d0b7a162c13682771b7a0f34110803d11861fec40187fd19fe1ea442888ad081e0f6c2ee8d310c16101c75288a1085611641f14e499d560c7c72453c19e060c7c72d467b8cf6))) (q (q (ReplayFast.packedGroup 6 0x2dce1958754962b3bdc9ea83b516e61584288852b16292dce2af8561162e147c5b953d59dee157c9ea85110a3a2dea9eacef70abe15845b9852916e94ebe06893aea79b15842af93c1838e152a9deced5277715842b292411d0235cc20e8f00a75b100c76a53a9892a122c7828f071dd14e3e3cb863704164dfe92383c8a6471e5497392b5918a19a2957c7970785491e99188429d73214c3e38eb91a1d47ce3a685489ea7158c2b08ef89e0f1a1c93e4ef9820a11e2772c3d724913b5e0e3854c9d73213445688530f8e212c3d485c30fda01342ee80630c6e08149e64e818ac2159473dc5f7080539ce2af85610ea6152239bc78b0e6d398e29a809703fe1e249bf93d4800f16bc46488cf103e214400383da9cbf1e34383938e9cb74e949dd4e579f2640cc208902e9ca714a437a92a325d5391e1158229052138461c283628eef04243bb4e01857a3d4a6f4c39b24dd371e8fc88d09b6f1c5c2814db18bf20b4c3164dad8bee101a6ccc2b50b1609c26c5c603081136060b084de9a4b0b7c1d282b899fb05f40bb81f899f715240c98552993f15242a988d98326142a3f6c5c3009a0f9a306c5c30bbd17263739440868f00d40178f188543007405d425389e24a02111ce1b04a636f411182a1054716cc6f442a18b6600f424093768447356c6de8e1b04a61204591822305460a841958e4301f20b740818677068e171e13e8e3887770b741dd94b08547371c6d642239c8e0d9c2d9803d079a1204081822306560a8c6c58cfb1b0236c46db82bf0bd619dc11e8dc70ff6200445088b90b92171c35486a70e521cac45288d30ded0a8e1958e4706ce16cc01e848111b20a8c7088ee51e0d0a8e71e8e470b6600f408182a31a4a08f2151c67701f20f3411187fb1006200440f87dd1172222c354860d114217143f682a291b316cc01e84810206088c67e8e011cbe398c6e382bf119a236472a84190932395a129c2531c35311e00e80b6916f16c433b823b060e207c3fd4347807216c41a3823a84a736f459182531ab5197e9d083938f6620f2129ce1304a6327c71c8d8501f2124424a8393039238ca1c9c10304fa16cc01e823b0ffe22dc3fd881f07760ef46cc83b90e4e390c19587510e9e39ec77c833f057e17ac30c8c471736197c1c98d9f84024f526ccc7810ee20b743388d991c2a0cac7214d99820609341de8367067e0a441828b87180e0e4c100879727a9094e1298c9f9c8e37fa1a3c3bb100620043ee88b9024a52b435442a38cee0c1c18486a90d4e0cfc1a393970e561bdc46a883484a7094c150cdc71cb5094e2d9803d020636646c282531b3e390a129c0f90b6600f41e6810304460eec1df86770fda233411d82bb193e094c12a824f18ee0a84151926a8fdb19dc07c87fb1006200440f87dd11720c1c184888b02461aa4353833f068e0e4c0fe85350f0e069c37b88d50fd9371e2d98dc69b3f367c08183bb081e394c7398c9f067e0cac740874f077207242068e7a993f0eec1de83bf193e31cc14e8c489ce70b7471e4e538776397c3a782dd077207242068e569b3f3ae42d9803d1ca6367c07c8e731dae3b9615f94b89ce716cc01e810307761d3c16e83b9065606748f98e729d733b9475c8e3ca3e7049413c948a9d731d3c16e8eb89d9303f47644f038b6600f411e4ee5883238cc0e48751292d3b2634084689d7316d42fb862c9d671e4c755c6f51d4b0f2474fc84711b53a3e18488250ff13a263c983c89cef067496b4e6da5961aa2733c5830b261b1a727c20b277939262be83069c8f0b44a4f4b2396460c6c6de4e0985ba18b26aac16921b52c8e59185b30b6235526f4c03d1bd208ea702c017016d37ce008801d016937a66f481029b4b012c13d946e96470c746c281031be609e4591803d294e08ec4018851295e3694245831f1de13696081803d1b4937ce18a8e1496472c8c74f48d98cea123407d83d30206088c3fd8803100221bc3ee88b908ce11a48fe81230d4e1aa436781450e0e14840c281fd0f0e1bdc8f988d9009620ec0ee87a700ea13ba6f4c2791c292d061b683791681369613c8d7a9b1f122473b4b23863a2c8a69bc6ef0d4d2c8e70d803d020609f411894a71a6e36946e384891b6e0c644618d8f0ffa22b408185c5049a07cc0f283bd02fe0a5459192689b8f00f40818d9984fa4ddc4614d379c3600f4081827d1186200c42894af007a040c13e88c3294e3a9477883191cee34dc025867a9aab0c7c7554d47858608e2692c2bf1bfd347e2e185dc9a371a1c93b4d0986d62b52681d24707b5302601e9377047121fe01883db248e018a33fc03d1af511861d98552820737cc081867f047e11823bbc49b24ed1186604867f1c7221fc1de83bf04da09bc6988047002e162c2308d251a3e346c196832f1a12353401d877688c3302423083271ccd11861df83bd04de162c1368017008e302433f8e3910fe00c42308777064e0cd4742485990b21fda3bbc333044e19dc19383bb077e0ae47368e051b1e125416c83db29b6212a230c031079a0eec1df83bd04de162c1368017057216f42c68019008e34c4604887f0eee07b47278e471c020cb419782251b16398c24a83db10961ea41f383e9085612bc2038e530be201ec45087a708c2395493b847f09321422604c67f1c720ef41df8e1b1aaa09b413780470b7a) (ReplayFast.packedGroup 6 0x2c540518d691aa60f7c6e883f30ac2159420792410cf9354e0898619162a170c73885790afa1dbc2af85630ef63b2c38186ef09be12041f9803d2599351614494dc9a8347543df4cd98b26161431648b581020ad2436c3251b111f2637f87c889471f1c42d43df9c3e128c3758d890146013c2b08d5f244e0f7c14394df1c6e158491386ff081a39d21efc03d0b4e08ec3fe88ad0bbe19f4a6f840d07bd1f260bd88b48947128c3e4886d1b1122d6254927e90db3a340278d29005e169c11d88030f8a12a493f920d1a51128e3e4804f0b4e362425180a30ac200f46af823b244e200c3e2885107b61204a6f886d09063af493f81611a1e3502436cee3081a3b3a251c4a31ea51f266c4804f050e0cc470c45f18ac21594041840a8bb718642f885db0ac215949208da30f9236d42078d968f9307242af856129ad1a8e0e2855f0ac2129c2a546198bb617c40e2855f0ac2152c25385da8be3028c6af45db8666176c05185610aca354c6da8dab2482104c6d145db866a028c19985611aa6489c6d183d1251609dc16d80411b56013c1fc85b70ede1dec6dc85a306360c9c6c68d910e06089c33b86ef0be20ed431585db0c5917c637785a307a20fe42af80bb2522502404086a31b0617c446445db8cb617949f185da8317126c78340a383163a0443680a3083a365a1f0c49f1e0d028e027886d031633645b485a12972157c2b08565083a382c1f98e99044a01bc16085eb094e0f4c6a287c9116a15242a58d290e4e0674015861907c2028a436c04f10da1694754486d809e062c6da94d51dde52e47078dd10ac2159420185e51d5200dc6d7884b07b6106c244886d1df936be1128dae9ba3170c7634daf87a6228434086751cc20c947844d738096472a6a2c5eb11421a0433a8e4d064a3ab266cc41d083e3a72436c4ab1e11062e66c886d279a062a66cc18b094e21b266bc5c500960a0c12c4cd58b4e481a662c5a7047112ae0e3855f0ac212aca594cc38bf20ada5b4c4a11ea517c62f888a0962b170c6e84a67841e1e64531d2ef0791293e0bd94ea90db368c2088d9687f3170c6ce418b8316106c1fc467d8b863ac2271c289118511762d282890bbd0fe620a8e9287e7170c74643e181c6196c229418b83163b4a1efc5c31d79062e2088e9c82df231433341658b4e00d411e407989c63b2203ad2fd1d9101b62b085652481013e5b4804f094a5392035c55f0ac21d342a7404f809e3a8a028c7510a91013e5b48f071dd2157c2b0804f2752120c6d78ef70ea23b5a027cb6900a2013c01d803d1e0236ba028c5b31bce0cd45b4404f96d23c1c774804f01f603f46d783251cb9013e1ed884b07f23b045b485631e0e3ba41e985610aca013c6628a6319aa2dd41ef87a700a215842b18cd5162a05142b28cc5041215543f9886d24da1d641f9843280a315842b2806d00f251046b9404f87b6212c7608b691e0e3ba4027805109ce4ef2028cb1507f208245b4855f0ac6058426f86ff1cfe3c1c774855500a2138c21692bd112635140b287b280a32c54104886f0f522da47838ee907a6155476a94b91c1a08945ba806b08ce15f41f480750cfa01448fa407596d2158c28986bb19b101ae1e9845d00d5013e58a8b690abe158c0b084df0dfe39fc0278daf02d23512027cb691e0e3ba42b285631986117458a8145149e0f6c42583f91d8208241e985550ac2044c03a804f009a0f840b788a10fc217943d984e7275901d60898b150aca158c6618145149e0f6c42583f904122da42af816109be1bfc7838ee907a615543d3818b14ce05bc3f087b300ea01cca798ed494cf15942b18cc3162a082473f8b6929b621fc060879924d90fe65b4855f0ac63c1c77483d30ac2159466d8cd7198e299c22f845d1d8201ae2b0856507be0f743d388a100d60fe42f2840b1da92da62af85630ac23c1475193bb0b5e3b5420684111dee35cc73b8b690a9615240ce81c50e4e36bc01d93d51dd20f5c924927d1cba19cc96453d58cea4f548fe4e779d464eec76a840d1dee3c142d7855f0ac212046a2803129ea36bc24c8ee90cea03eca7b86a90e4e39dc2a754f79d4635147828031090216bc96554f59d464eec76a840d094e3bdaa79d4b91c1953c695186f6a9df1aa4a45c19d291553b633b86a8a9d7129c93f54b1828a08243c592e325d52c56a588ed5162a103c75154e9893a3d4aa73c04b0f4d2da624a848916d236baa70c55f0ac207242a554db850a3c0619c8de68f631ec44274de58b02379258acb151e014b262af856129b615242a58ea30e4e06742d786a92592222a780cf0129c239cc77b54e5a9c23bda8f9c55f0ac247caa70d4b11daa10347514b1589aa2c52a6fc74d0abe15842558548a9b7125475154d78ea6153aa6ac5630ac215942028403003a52fe2c9847ea96315842b294b1248235caa5cc5610aca0234301840aa9671d442a654b1a9623a0478054b1883a3a8aa56c7510a9d522e393854e96d33d4c7744b158ac22c542af8b690e4e153c0ce85490902129c24c84a51b5e3a8c7748f05007616bc08fc0fb25aa047a5b4cb691e02522c751549f8abe15842a583b50a91522e9dd840f1da92dd606580cf0f4d2da62b085651d023b54a458b7507de2da2a45c7531629522645d8730a8df4e2c3985441a4823b52772c5630ac23b929ead2c90d51)) (q (ReplayFast.packedGroup 6 0x105c7d451cd883a103c7d551cb810202da8d3c4430cb1417e0ef81eb01e5404e8c791a70822404a6a0c0310096335c6a080629f232fb430b8c389ea710e49184f098076125433b92629e0f19dc07c83089dfb160c2c08efc9e0b084c0794f0181f20fca77ec2ef04e2005c15a4dc784563e426c6c78d1b19355601a8dc68eef16946aa418b83161dda77bd47927cd3bbe16092149dd716648fd4d378b4634da6a9c50f1aa533fe2d58cfe9dd300e4a484ee38c724c1a680c5a51a013b7e101945e9daf1e5c9aa4ed584164d6a4afc20312bd36be1068dae9abf14546af4d47806a351a769c03904753b3e2d292d89d8f03449d94ec1831a4db275ec20b27393ac6106928e9d47146c9854e9d840a4c422b5c5570ad539de1608e769c33056470c4cd5805e3352708c1511c210d1e01e83469d1b08049d048ef879a23ba466c2211199186608986189cff15848e64e7780de17ac1524e7589e21022738c50f25d10fe62d2803d07f13986368834a9cbb020403e91e89ca3007400880f1037e02d2720c1930a0d38c63bc87750d2a4a9a70cc26306c5383e145945a9c1b084c06a81f89c17123c24a905e9bfb0e0c1c5826e9bf303e403c4df78b8a09622e3c5c70205379e93d8273029e4b4a6f1c56501b207e26e8c20702e1257e28a92ea92bb25744af859c9b830804105820715392c0e64a80c5160536e622b851b20b536d6327859c9b5f0314a0f92e69b57022c27c84089b47020415b4d8d8a3a1c1ca05942d11d207349eb4d8397d2017c56b4d8184224dc405580a51ad3473c0bf4d5f830a34726a9c8f327b24af2697c2030349347610181a690cf080499045f186da0dac5bc45e98f2250f2254c89f108e46da1f8c3cf0f5222841f887ec88b3168c377836f29390fce33b830687bf1e4410493c928b90c660e1808105a24fa203cc03923f208ea035ce1f07e60cd422c807900d6169418c803b01f60f6c42987df100a08ec1ef4459866a1164143807900d616946ac80a300660c6407d83db10a61f7c1efc1250abe15840ce94ad1ab2067c6f1406b80d601e60c58e3080d70fcc19a83df0b4a158418c803b01f60f6c425885310de1f7c4028125033a3904913806b095208ec6eb8de300f20c7c6e144a99b820a1c22cc32b1c310f7e19583de87f71e44a2643df87be38641458d1887bf38942d283df0bb60c6401d83db10a61f1c70c94e31a310f7e71285a507be0fec6c4803b07b6214c402823b1b810fee2d2867f09520fec2d2816307b6214c42687c7115a177c375927f02c2343c68943df9c4a0c646c483df07f700c401e8d1287bf120c24085a5079e058c1fd83df0f5211644508221044e0c946e1445982c6116434083e9009a0c9468e43df8abe15843fd823b07be378a1fdc5a50bca17a42f88dd7047633fc69a4393844223349268866863312041fd8f07072600e42d38e250abe158c6978e991a52121c14483191d3a200c6a987c50dfe36046874d2f89023c1c01c85a70abe158c2458d3b1a5e0a2418c86ff1006137c3e2920c87f70e4c01c84811c4a058c2b185610aca357c756848d1d3211e493e80f5003a19cc2c9840b1d260fec6944d5f872600e424081131c4a058c2b185610aca125494b847924fa03d400e86730b26102c76f8d4f07f7169c11083cf009a0c643fd87a90f4e22841fd87ec8727357c6b483931b9612546f743938902044c2af85630ac2360c6c68495252e0e4c6fe4d8d8902157c2b185611bee3a641c9c28d08f249f400c858d0725360e240811310d935a66af84811c4a3c1c74c8ddd0b4a00ec1978d2f9cf2044c69d92831a5d357e2408e250916121c2468dcb1d5a3a741978d539aa616848f98ea89aa734a40168113250639ac697d27f051605a43759274962b00b4a71486d8ede157c2b1877b25061c0c26f482b8bb6044c19392828f930a242d394c5001219ea33ec3b50171175642583da8b833bac22943f3866e36220b1c16307e50e4e13983810706137a18cc2890475058e2e1867d02c6120424a848b1d963c1c75b41638cfa15e41c985c30b8a175476586ff06ce17042be8d2f02c60c64728416380760f6c425886f103e157c2b180f921b60c1c0b08163069a137c415849b11023adc25b84668bab19f401d85d5162a0c9c1c947ad80760f6c425881f01f20c1ca2590da8bab15e42be85d48cfb170c1c985790afa176c6c48b1529d21f2401e8eb71d9612242ead2cd07b617549bc45558f821f621efc1c50a950e4e2e18e710af20e4c7728d2f07be3adc1f980fb091635521efc3df10da0e4a1efc5c31ce234bc14583931dca15e476585550bb62c54017823b100222e41ef83f309123ada2aac5c31ce23b2c377876f0ef61c0c697828b0abe158c089802d02d24a0c26f84810aaa00243d6806487f30a1c11d43df8af215f469b43938b860f7c1fc8393005a34ba1c9c3df07f2170c7388e5101f234bc1c985558af212046aa83f287270f7c1c98b1525061dbc3bd94a124fd0e4e2e18e71050e15e411d87fd115a200c3e287dd0ff6207c1ef928307f215f42aa8e5101f20c2418383411a5e53140b48481023a49fc0c186eb0bc601a433d87970402030c1c983c687bf07d43bd83610b8a170c73885790b7a044c30c8b15050e0f7c0b08d2f005e08ec40187c51bf20194023829904e50f7e2e181130c32) (q (ReplayFast.packedGroup 6 0x4ec2ae8c61128e9573e29d933aab9b031c0628c80ab97563c16b8292ab93145caa3555982a25562ae3c5f30c49540e1069502ab8b083c2b7447588e211d426f55c391761cbaae0c791270620b2969c7810efe56ac9698274a9e31e44a7855bf8a564df2087c10f08f90fae098927880a7014c1f554c9ab7e0de4a6455bf955e0dac57741a98fde06a2a66d4cd00c956f6009801f016952ee00694baa5bb12ec96e55118eea1de4a884b0f86da2c3aaddc36d12a528be1b58a2e9ffb103420d8ffca7bb14b49ee55b98b6a1892985c7810efe041c8df516ba61645aaadbc797078956d62c885970cb156ce082813ca09f104482755b18c224bda983c793260d484e0179212ab5f0db45aa55ad805e484411b55ab80ae563aad4d35b1959569e70c945082b317f415c405981aa056402c559d8b025672ad2c22d04520b7aad1c5cd052556861c4959f847e0a62acec5830cb155660a781772ab155562c79554ab1f1e043ba877f0eda563aacdd2c919e556662fd8406aab35534aac55978f021dfcacac07f00fa07e2a51c7810efe0bbc17894a2ab2717f415a5591811207e2ac7d27b04e9559e8e79567004d563619a8754ab170c6c1d15589835a02eaac3c5fb2461561622a9468ab0750bc13a558187520acaabfc03f017655f600e813c9c63129424c8e30aaf71e4caafc3792abd55e61bc8a62a5070de4aae52378aae4a0c4af4edf8a5a48dc76f55779102211293ec11b0a6249f2abac64d1b6955ce18a831b053155c63598694a9e3540c36794f0aadf093ca30556d82a20e149ae817f06420a62ab5c135017555a63a6862caacf04ac0bf5565826208448f1552b870254aaab1c20d0add3a7e10092511d3e54f2ab0c58d0b261962aa3c55d1d821c44aa3542d83fa50b41e2555f823607f41e28841108a1f8c3f7817103aa14c40d2555d8236081c2999251285b210442287e30fde50b28f8c1430da247c294bc1e1252d49ae1b0835f02b209c21eec3dd24d5556e29592eaaab309d414b55578226068aaaac5950cb1554e3b687792aa31aec381554f8be6189aaa6c5cd052d552e115822f06bd22d62fe88b4a85b50b40b8554991c21ccaaa3c885115155161998298aa8700bc9088cd49b6b17cc31446538ca636d2aa0c4cb167554fea6f8c6eaa7b1e1c34f86f4aa77005401080ba98a30dac62853f1a7e22102a97c37f2a5d54e64e989d5201554be12e952eaa6f09741bf8296aa6b00fc09e5533806253d2a98c25d070e0a5aa97c30f06bd526e1bc949a93df0c3c185900b00424e024a6c3350531252e4a5894d0b3927b64f689ef0b3954b64f289e70b394fc636a814b0eea1de443e882927e154ae187935caa531764a9052e38412046c97192a0aa4f05141ef943d091a51aaa92c22d045647e2a91c4730a954fc625a93f108aa0bfc34a55218d9e1bdaa8bc78b2a2d547e0508866aa3b1c24a8dc69f0e65507e1c4941eaa3303840fc55178a5215a2a8ac5290a4631826afc203257a225405087eb1abd544e04282b4a9ff0824291849529fd219676088651d8d544628581e9097d543e104814329fd0e563848394aa1b0de492853dda7ba51d2a85c8b5056a0214079407981f601e2a84c8bb2815541e08d81a8a7c74f8c68f48278716209aa82c541267547c68f886f4aa071e442b75501803a006407054ffa5c64af2a7ec15d06c953662e294d91e051cde9ee8736a9f7052c25a54f999ae4e02a7bc791186d53d6026948f0947128c03154f38f1614949754cb386f20dac659521586da4852a74c25d29cb0dfc1484a638f32083c53154b9814252e2730c1431cc1538e9648beaa9bf0de498854dd8a12140c0ca9276a9b71e4441654d78f2a15baa6ac7950ad15316295931ca97314ac68e41cf839e1bd2a56c15b04e9528e9a681f8a943160c2c091a6a50f01349438d1ea93b1b441b986f6a9230d9c96451bf821607e26b4d1bf1fca3f742078fde8b9716242c38d6887d7172c1f5547d805e33540269210a8bf05741b1545b807a08eaa26c6c30b751ffea5187fea34b4694807841123155106100925094c714ac531439b830a23aca0541cd91063b020d5c39b067506a60d481cd035550b60ea81a4980f0db4603541f848a0a629f4c03f26f14f9e13991f8a7af015c13953d596560dac603536b840e4daa855c083016d3ec684f8fb1082242aa9e6c45707bd4f262968a66a75b06641d1520da41a42ac84f840d21654bbe02b93ac99af036c97748078b8a335c40385dca6b71e4c103935aa77b4b2466f534d83d64d3417a47bf8f7e018a832d04d1c164192933c6d10286499a9ddc791041215ba9d9c1c301714eb61a882729e7b103c79e53a9882e10ca9bcc07f036202ea68ec1831a394db6026887ea6b7512ca3e83c4a6ab0de462f48d386da2cca413c76d0ef21af438141cf91a6236c4138847069a073c1e2534d873a02249c05311840e4a3a985d155083a3f8a983cea50ded4bbe04082f4a59b17142ee52c9841e4a3a913d227252f07c4079528f8f324cc48db5287a4e6018a941c711250d49f60fe934ca4db072405c524d821211fa924c25d1c21489e2c185810f02417c0798de301ae196290ac6d10ded4836906909b0826425a906c40f0832429a903d2a30add47ee3088bf0a3f3035c17a51f59132230433051f385de19628e6d1cd212e) (ReplayFast.packedGroup 6 0x43f26bdc5830cae48c4945875309021b0c2c2859f0eea12b423f850926f200a4ab595811e6a35ec7ac5581a0624db683d936d20f155cea178583058a1604a88827323f20ea46d15511a83e544426f505ba85e0b1494594a1089a03c42c186572462035c2cf858101c61e043bf84af09961324260957f20b60ea46d191f904e605740fc9379005255ccab5d55f2ad60a249f85573aabe55b6818908329ea41ea818c23b1786200c0268851223240c4894849107b555ae8409079081a41f2aafcf5f1eb210347ae5559aab24a52819d033206e10348175559891a125488e42a180220a82aaac28904fa3d1aaa6c06310fe1f0c8509099117254e633a86a898c744548628f5720ee09ec63153e7858a1de42c085832b3a51341d483270636368c1b093e6aa47080c9bd55118706554aa0fcf110702054495453f1a2664484206913ea7031b0c35992a6980f301c61b52dda55a2faa969d2ad1861469e18a8327234e16ec8055211871e0c54a7e4f1182f605d4098956a9e1b3c4415f8f0c969f0db45a74e019e4238047a250c980962f0a65cc5fd2b01318e0258c62995b0bbcac94c638b5a2f0e017921104751166016845893cf00ec24a9262904f013402590c8821f1a4c08746558b5a08ea1c9c02f00d10b9e3a8833a858b113c41382e70ea20b14413839301ae4d7ca9283a905ce143426c84dd2b42507c3bc924909960ed4a9d900b13ce4ab45d38c6b0caa3134631933506da4fc24f3c2c50726568441383b507120ea4173850d09b213743bc92490c624ab432a89e70402231a4f3cbd9177e18541b691148cab32e45eb4393858a56841c94473840655c21c9c3892a9a085c3bc82972ab255b41f5956b20be4b4a162c3b32be60ed422682c501ae549432b8651104e09dc07182e70a1a491c23984810d8a126429e84a708060ea4ab991a720160084a9d9381056e093412e8a2f195a0e4c19391131eae442488585a126d90e4e32a865105c20e4c5e1953913da279cae0894a87273e947c98fd91f9e3eec15f8392a2573d84890912b210601342d9887e88e7035ca9286570ca21de426f854b20b64a5c25f83d708e6402a923c2452899416e2a584df0f021dfc078923125ba5442755c4df2a465442173cb7305ce0a62629d08321d60afc8a24bc38586471241dd0e5057e41e2162d5f3076a209c755954d089a110c14b829905ce08fc16242e78eea1db4ac642c58cb217f428683a904ee18c418d883b0a7a137c8ff8b17058a4ab4ac78bc32abe50bc9a8924705ce1bbc6294eab8766110c4138b730ae23aaa173c2770c620b9c1624eab904e2dcc286837f06ce09dc1d4832705260934ac78cad01aa50bc07981fb18a714343188a6710760b1482d853d2abe21143f7886b118e3aac5d38c53082e219a5b9c7750eda2dcaa4dc4432aa9491e3cb924726692f0ea4d8bd9176e2e9c5df8bc30c2a0db414e90f29d57315462080d1086532e663480a12b2d20469568eab1022080499a93d31971565e6798cbb2af71e4c0c18d9e90232edc5eb8bc310222e9a463c7970c2a231aa4dd2ad17ad234ea4d88d3167947c61b991f0961f2c3caf255718f2a568a41dd05b1086230441e8831108a20ec3f78631255a565cab8957b2bed32e643381a7030a32e2abdc61518ce314c3888867082e237aab8ccef197631a49a48c92a7df1e54104930c9d5733bc65d8c69192655c49f7934885cf557c75595fd05ce185458595ff174d0b9e3c9930d05cd0b1631895eb107a20fc42192ad2476204c4608c6b19e618541624eaba55a3aac652957b16a557fe1bc8a66abfb0d9c1bf8a671d562efaaafc793255a337c5bb955f17ad204630a8810961f0de458755e18026007c05d55a38c2a4c32ab8cc9319763344634829d275d416e58b95eb0f260f1a2f8c5f12bc20de45a94a2fab3628ba825d05b0912412a697c1850a2a34ba8d3c7750ef255c2413c5f3234e1934ad183b5104d57ee2958fd2ab773f543778fd8904f0ecc413559b86f256eaa88d51109bd209e8d3844d0be619343038629048a209ca74829905260d9c126959a995b18c465686312bd6299c4218cf3118257da656cb170f26299c1e48841108620a446095f716ee512c656559b8c6257ecacd92c926a22f62afdcb1725920f0442188c12bee56a45bb55f981f222daafbc7970ccd469e33691a6abeb0c9c14b522ba45640d2ad1d41f2b4218a2462d4d5118a1992a88d5110a95469eafa823f0be6568c8d355f58be6528431455f38eda1de41c59550abe31e5498655bf84060284adf55ef82de4af2af6c20f26671e6499942e78f260b9c463c667118e3efe42383c685cf2f5c6348b77192632ec0508379053a3efa162cc9518d633cc5ec8cbd0f2e198c14e881105ce0b1404d85c529a53aae3c986eb0da217c4755559797862f4c5d39349176d55ae0bf95972ad557ae58b9329265e33caaf4c50908fd579e15580a705bd2c5e107820704022c5aaf2cbc106d62c6a985d30b0625578e06b93c6a52350249488ce8abc317c46574a2f945e259aaefc46f0aa5577646c8548a40f1e4490385e8abb717ec21c8402abb314f43aa54c5830645ee10694c49fe31a7c292940091e33fc48d088f1083e106c8bd530f8f1a3b049879474a98b025ca6255d78a6a51d299bc533266d574e29a95d2abab14d43f795d38306))))) (q (q (q (ReplayFast.packedGroup 6 0x3cd2471cb1f06f22fba125d0e320ee3f2447182e1082e092c886416b83f605940b583330636335a7a7cf5b1f1a0a047a74f5b851609fc86f4cd785ce0b143bc92972aa64aa41b088ed222905ae0fd816505ce0b143bc816b0bfa32e494b83632aa6445447682172946542a65cc2ef197105ae0fd816505ce0b14318816a8727424c7f282bd21e505ae07190ed1fae3d8c8429115089a0a1415e839317da2fac0b595f083f70c9c0fd4b73a38a0afc8e341fb889a110c0b28b730a1a0d9c1738cd703f63d6c8208f13083a3d62820cd7b0b9a092c8e682891f0b448420791329eb70d9c0b28b730a1a3d6a0fdc2c51f0a0bbc82d81fa9f0b0b841738f5b203a3e14789903191c63d4280ecfa5083a41e27c2c2891faa238c8754f5b858a07ee0fd861525a5335e2268cd71f0a32e47ad4f8582ca515a7adc16516e614341b382e7058a3f5c0fd9085057a43b266bc16528ae335a799c2892109335e06b82e7058a18c4079821719ad3c3678682c105863cca7a6c6c3265d2396602836d18651b0e98b95f682cb038c221844d1b6a167cace85b705c20594375955309ba132426983830d8623926a0d2c51b5923966a0901d0002209c47246c38b6e1b0c2c2859f0b020b9c16280e30f021dd43bf92ef04e6417c0068017003238346d69277027a142c792854b2abe40ccaac906c82cb11340b24efd891e120c7c24cd7876a41049a8827da5a614ac61841fb94ce2faa0cfcf4b1e8209f47c341659b6a16dc361859f0c0e0b9c16280e30c624a5c91381fb0426085c0b28cd70d6641040cf8779063a0d844768fc901423d320cfccd70c0e1d4c0cf4cd79eca335c79a419f9e4a1acc81890411f4a40540cf90808d67383ca2a4165865236d42db859f1e4a3d6c240906d1e263cd47ac8f6107b6214c402816511860af477e86b2a0db1d4c83695809eb736d42db8f250d86137c257906f1e263d9479a8f591ec23c9c7ad84951d9e212c42987a9100a485c0b28f47057a3bf677e8f50a0df36d42db859f0ea655b4836d06d05123f54890841b227d41b67d2907908364202820cb0917224fbc5c94f71a1620a0c8364f4da51e2faa1c9c02f0726483c11b4f499e0616cc01e93769e6340fc822848920813c461428f4680f701ec98a42e7889e0ecc1734eab81f6122c86d4cd79eb63d647b08f570dde0a1c68049ef805e0184907823c916b16c48a446b39af655547b043f387e61acc7a18f3105023cda359c6b3050e09e47a646b39e923dc21f9c3f3051609fc142906e87e70fcc835828321210fce144827b21a10b9e173875107e5138e2d585a5216d0fce16283f305ce1aec35990d32486038c3c087750ef22dcc1da831f066e54ecaf0942f201603bc078865106be318c476816109964a240c585072bb640ccaaf93f1005a209c03087c10ffa138c90646518b9a09c2173d0d30eea1db41da875505ce129cabf82171e210b9e1f982c52486434c1da876d0eea1d54a9d95e1285e194428682a101c61e043bf82e70dd6134c26b84dd0992152c07780f11e5e4074a88815f03f213d49bc8029116a23967ad8f471e6a170c85f48b59e5e209c6bd8cd717862046aac901488b3452424a903a85cf0fcc162924321a60ed43b687750eaa54ecaf0942f0ca20ea407780f1089a1164173881109961354a0f928908f6152c985850b0b263d4a408c0e307e60b1492190d318c6113407880ef08861434af080910ef223b44f7945f2a2214f4408445981c60fcc162924321a60ed43b687750eaa54ecaf0942f0ca23cbc80e844d01e203bc3c0877f062a3aac0b084d502ee152c0fc84f909ea4de49a68029116a11647aa8f471e6a3c9c79480f904fa523222ccf2f08b22394842840f20f93aae22680f108860b141f9924321a60ed43b687750eaa54ecaf0942f0ca214341d480910ef20e3c90895110a7a12648d388108ca30b143ba87790b9a09c413986510cae402c918830f2a561a5424c92f106760e0c2268eaaa1a70fcc6da4459a0f211648634f4984fa3d22864c5c5217f09f4a6950238062498a80fc49d2b6540767b0908308b2432a797d2450b6216cc89243f387660fca795cf2b092a122c8b14f2ba2b212348a84f29a03a3ca479584891e5d407680e849509163e1280ecf7b091a3dd2472c4592042239480f9023081e4072472c45911ca0f6c86d885300121f1c03048e5a1a6435485f90d7057e239266bd29f1715116613d90c887e71b0ca2683f3064e0c6c1998041076a160c2cf8581058a1c9c071844301e21134a1780bb0cb24f9c66b93d702ba5444240845923ae3d947938f551eae00ec1b851d780620f6c42788b923ae528481c903d0dde1aaaa50c03107b6214c3e381692941475e88b94ed21f111668908f59223244948eb910908b243eaa26c3f32899553615f9026a943018400490daa5e300fc25095b287e70ed41f94d419a82416e6bd8f612aaa3cd26bdcd7b25e241a26bdc28904f6432a6a0cd411ec23cd47ac8d011eb535065e190692106350483c43f3858a1b0c94594a1089a03c406b85870b3e160439380e30f021dfca1782a120b655cc2408d7b093a47ac8fc8329063a09cc19e83f323b35154895ce0f21fb3d841438f3487e744ac1f98f351eb23d947ad8f570dde34021f9d1d907e641ec026954c87e708ec5e187fb0012013440f912f07e6) (ReplayFast.packedGroup 6 0x594e2ff84f7081159466c593030809593e00b8404ac9b021c21d8404ac9713dc915564989f206bc2a54ded8b5219d46f695389a2b345440156478f521fb2b22c68709e211f2ac2d5850969590e2938a66ac8307fc04b93a2ac7f0dac361547d851251f2b1ec3c30d054ed62b193b4ac7714a497b56398d1a0c4ab1bc21b1c1d58d62c28624ac6716d431448898142367a434c615226907461f78711031a3b04277888903a221a421954998cea03eca4c56318c2a57da076ccb316f9039e07381d101d913a63c788411086235446084e90ded58be0a187f2ac5b1e340c285211b3d58ae063947aa7b314441f784efa5d64f64277482f881e20baa14d335030650a2b14c5b705310e5e3ae8396ac4f09fc14186f6ac4b1e24ae856238142185c16456218096169443f5235a46a3b1aac8c2b1010a5642b0fc377236d3c4678890c4a75718e495ac795256a4dda798c79527564dda795cf2b1e615876b059604a7b703f49ed561b840e4f9ab0cc5970b1218b2b0bd60d2b4958562d985a722a9584e2d585a50b5e46d2b08c37516f936361f78d8cac1f185430b8ce6ac1b165c2c48624ac1716542c38624a69b08b49a651bf877a05548df96098dba0d82186c30d06b9581e9538670ac0b15c4478560381224d7ab00c20704162aaaaffc369049e4312afec5c5067e0a042ef88ab23aa207c12d8009060d57ce167906cabdf089403787a68e6f1e2c39b55eb8cea11a266ac5a7051233549d3860ca45f14b491755e5a6ee488cadb4e718a1e39c49ec88f2abb71464479531d84064c72ae0c31f23fd56d62629276ab27065cac948eb91d61cca9c5c73327163a22ad1d51d2b3b0db447388d52a79565e1b68e9e9ddb3bb42458ea6a7d74fac9d85593832a009a9c6d38d078956360f5850aab031c5c285536983324da238dc71b0e3e16720c3c2dd030d4bf62d792fcaafb004c011813caae7003cabe556d8aba155c2608cc69c970c74725556b8bea17dc281555f8b1618a242ec01902790ffe42e83fe830f00fc0c35559900a3512aaac55d0ab6155c2678ccc84a7128412952fd89120f6c97e95538ab2156c33a8462a96f15742ad94b6aa5f4bf4a95c5590ab603ec232480b8f52523a1f2c04d07c90a9e4028cd4830f070c98f4077901601dc15381870f4d4f6e3408306896f535c9ed84b69d6314b475851f581a247d2a88c3bd0dba1e0a9b3c61d26cd362e0468d8aaa171b6c3814c478022311aa82c013003e02da8dcd1b904e9504e1cf94128d0b19348f6868505ed521e2d89486a9db005c06d827323d9528e3da900d080d1a2e347868b0f051b7e36f87830d1e12fa84cc485213142b624490aca9430b74936549b9b5a1ed4806c0db23d14006800900d081a3fca342c0db056d1a0e34286830f05517e0ff8095034d5136096813925854c060689300a85b190c1279270a83f1b6436b859c8fcf0dd43f353f18716567a963c79f258e1b5c3568702a65b082c99653ef8416017c996d32d01d51f9e02f943f0fce46da9f3c1450d9e1e4c1e488410fc621f446a8dd128ba123437a53798fce56da9bbc7952ac54d463cd875489d31d8c334406986f246da033c6430ab22104422883d10fa532c45284e909690006034800100cd4d3e31b8126a69b08ac17e531784163d3298ac20b078d47d6321887323ea0baa985d32d01d14bc60a8817ea5a700e411d91f7a3ee0472965c6371e994b16818911f2286125481b529f8922447294ac5810b16189a922d11f2272122c81b522b8bfe100a913c5f50c4d485e3ba87690ce148469d7887323eb21ac40e43c380d6013a093c797269e0f0a090c127000a04828f9c1d70865453607d80f922992d4e1ba836916a5475e24a8f48a38f3f5415e90eaa38b44847ea8411226521ee287887a8b9b17f42e644e38b66138a8d3c6e12a5d39861b98e609a8f16b46a351638dc254aa87ec7172a0943ce373945e9ea717ec7a943f18b860fc2747c2271d1d394e3c38e52a1db1d3c19d50df86ea0ddc5b742f385e64452868c65707aa4344acc50dba38a2dcc8e382bd1fad435e3558f92a1ab29d4541845714d5434e2fd8402a1a3007c80550418b5e410285fc51f0a56336a85bc08b09fa066a839c2092ae13fae2468fea8d5716bc01d849525961aaa837d55924564a52836c5b70179410600386a8a06340c481e848f205d40c6249849122491946328839282cb113c0b24f8d86ee2de27b8c36d18053d6e1b48377195d3c3e2ec916a82df1e540b794d49c1f035c079419f833e3dc4144827b21b932ae0a181451955335e3ca95ee82cb0ecc0b246c38d8656da65cc79523ea4baa631c79702d51dfe2e484de8b9b17348f946b39eae444c14190c48ca341cc1608fa685cf169c0268bc2858b3c7c1408f0e83f70dd41b492ad16a505ae08d942c82cb059418d8333058a05ac0fd82e70ef24a5caa992a906c223b4179cfc9083a4422125cbef06da2f920b2c1fb2aa6059417382c501c61de494b824b0bfa32e41b18c6311da085c07980d72a15092e173929703f6554c2218165058a038c3bc824b23f20d8c631949b2b6a23b410b92a9025604d4a3380f284970b9c0b2816b03f6554c5b98443058a173412582f30ca20354079821711c61acc87e42f385ce554c5b9929720be0b143ba877f0eda1de417082f3042e238c7078f132062)) (q (ReplayFast.packedGroup 6 0x110c4ae890d0d9e08349758893114a18e4220896481ef3a9472983d701ee266c09d84ad0a1a14fc54281d5098229da0eac2090f164bac44988630e0e051412c876303aa297c9ec83ef23e5075610485572d0a110c509893f018a1ecc0c681d484b31e2c97587071126155c12c8a5f114a5b142208a9484b31e2c975889311063b040eac3a7149103de07b81898fc6225c9dd40f79d4a394c1eb80f70b920de40c4813b095a1434104878b25d6227c4238068831308243c5848107960f5c47d969b13160514a1f8171022600b4256850d25d6225c449887d11aa218c9ff945d04b21bd437b85c3009a03ec34e91fd0fae1ea443788a10f4e235caf583fd16ea18ec2194141a1de1bbc87540f7945e08243c5855709020f2c1eb8189095a143497588971126235407b88832cba05cc4bf8901027e07540a281410a7e288451284bf0e0e4ce497d86c9114a0fd412c86f50dee16fc233869d0afd0626089813b02e2050c4bf40f784121e2c2ab83cb07ae20a407b82590312050c3688e61293a512c0b886f5044e03e42d182830b8a012c089802d23fa12b43eb850d23aa207c45092eb1bee108c449863d28fd06263c580f704b221f4104848107960f5c4bf8901027612b428692eb112a217c0c480fb005a04943eb87db0fba21bc42788cf08ce4ffc2f495210b863b3c34e8ded07e2108212cc6790d321bd20c4d4b12de103de414887d0412517407b817102865bc207bc2090f16155c24083d7022600b4256850d25d6224c44f825901ee04943eb881f0312556c0c696f108471b4473084230de906261e583d507ae4da429f898311f625fc0c494e728950966441850d005a12041ea83d725f6556c9b4853f13065a6c4bf947f0dee3984b17944b05c616fc07c80490506096409287dd1011556e2608a709d4b25ac1048a9b0f223a9428692eb113e211c4b5806915353a964b58ea51536082472983d7095a044c09d899f2ab6225c3f196c186f205c2752c3d7028a050cb604e539ca62a6c4b586971d49556e3c882092ab55bce3c883d72de53a963c8820907ae0de475296f38dea17a4a86c6d12d81394e34b950d094a083cb7996f5128a5a6c1bc8e52adeb0f541eb93c90a5a48bc1bc87050e0e140c4b056f387aa0f5c4cd852d245e1c14383850315095bc62608a20ada70f5c4fa85c914055a6e1eb86cf0da25a6aa86c697094a14a4974967d0f16225444f88bb108e5bc4104950d2da62a12b78d67d12c21c1c39955c394e217245125401ab862252917d22f280208244a256ef8f321e34549439b84021e5c1cd56eda2124434b75c40f22295ba64c9886714815b9e6d7892eadcb036421e56e38e121c1c51e56e1a6d22902b6fc7970cd15b7631b86392db72964b428a0a997318dc65c56d9812e36bab6bca611d8e2a22929c3ef24a55b5613d8f54ada71c1c3c68732ada302546cf41ef83de1e0aa2dc5b328b50d7e36e835e88d7156c2ac846aad9f2a4c28e8a7ead875b0c4e456cd8f163b7ab65c1652655202e405884aad9316cc11c56c78b5e21fab62c6390c6e297cb428a12ad8718444e748dd82a20e1412e92a511ba05fc190828ead8328cc2e48a7aad47143429685132d455a5e0488b738c0e2dca432c51110c956061ea83d72b015a4eb499697133d14e629c8db6ad7f081402f80eaad7b0d4c13956bb81224c82b5cc77905ed5ade4b0936912ad5ad60ce854ead67017c78956b187ae050c0a296af9452172453956ad87de2942b55c32721b55aa649085c9125d5a9e3c88568ad4b149c28796a3922259f449956a1ad422a3c3ca8a94ad431e3c3c88a8cad3f1f44a31569d841a57c2b4bd69715255a6e4bf85c913155a661ea83d727f6140c0f5877523d15a5e28a8a889b6f0f541eb8db6ad2b1c24b345693ad2614842968a7ead27264c289898ead235a44299852d14d15a464c4852513255a3e04b9320ad1b1da4968568b827612b2b44c53b2cf95a1e3e980e6ad0b195c1ea80df08795a0e1ea83d7137a26e44d7845707de4662b40c3d50c9610f2b3fc3d5234159f60c993faacf714bc28b8a88acf30f54478566f8b0e16541ea966ea3cf037c8f3567786165822aa4c5810b1a581a751c7071d461e1c34f88832a9147363088cd68e17238c3854fb1a39a3ec2b3ac78309f659c23a3c7470e7a1e0ab39c5b5213959c6345847cacdf18a4478566d8e7e3792b35c1830a56028498e4bc98a2214ac2918bc8acd314b410192f6857318041cf82b8accf13cc39256658a52148c611566389f612b2b30c9b30a462702b2fc5f30bea1e0ab2ec14306e650faa8cd5952a31377e2c08dde981316cc604509f94ce2b2a84ed00b0b3a17e48f448df979a337c9e48ce68a9b13c42a6470f8be617e4995470b97d62e0c9e48bf08d6f1a1c23e44e389c6427c2d0909c8cff1ab435b859c88bf0efc06d808b03f102162fc8084885f03640698406884719dc18443dd86da2b0a042ccc30566021417d41a38b6619fa067c0d705f5032e1f7818511be0284275875f0e161c3c21181a3084e117c219842f0b5600ec06580cf07b9596e2fc82d51b4559663ce92d0acaf05449eb55fd8cee57f296ad2d5024153f637394fc821f13c40875655a2923f6416090ee88b701342e183d300561684112806f0bd6228c3fb88570016116ca475645883a43ea24fc49f2c89) (q (ReplayFast.packedGroup 6 0x2a3c4cd820300ce29b4291937c91f723ec3f48a8f1336183c0338a6d0a460f541eb92e9112a1fac486854b26d2560452481e925764acc533896702260d9c954490d8fd22a3c0338a6d0a4623ec2ca85870b32163c4cd80a113da02441ea91a10c46525247dc7e90c1e019c2a9844f0a85183e49f890d0c1e1fa4547806714da148c10692bd113223ec509892f15361e2c317889511760f541eb8ebd28ea29249b48549274924be47d8a13127e243430785950b0e16642c789ed0fd22a3c0338a6d0a46083495e8899118225143cc9481152a188c4974945927e23ec50987e9151e019c5368523041a4af444c862f1d7923ee49f890d0c1e1fa4547806714da148c10692bd112a22ec42f87eb07aa0f5cb428a5f0f3223ec21383ef150a4da4524886728ea266c87e8a9a91f724fc2ca85870b32163c48689ed012e266c1db893f012e266c3f48a8f0f32243430785950b0e16642c789ed00ce29b4291820d257a225445d8a9b28ea23ea497c3d52246104489a490d8fd22a3c0338a6d0a46083495e88990c5e02649ce8a132d0a518c52f460f927e24343078a12921b1fa4547806714da148c10692bd113218bc1ea80c501d2107420b911a8c1f16542c385990b1e27b449f860f152a181cb4696592d0a297c3f48a8f127e019c5368523041a4af44498883004200541ea88f90a922a148d08ec1016a23ee1d58a4891f30f541eb850b19f6140a307c7e9151e1e54b62806714da148c10692bd113218bc3078a132d0a297c43cd405082e518a307d3230c1e1e5410692bd113218bc1ea8daf018a4e6420e841701d650148b687ed1017478430647f5a5e6502a3f4c44b0fd1150e03385990b0e150a3f4c06714da16642c3843f14be15c42628a770fd22a146db85438d8e150a3f4c3d507ae51da2a1ca9500ce29b41eb8a9b2c1614bc308809da356461c24491b280cf019c267809d151d0fee0b280ce813b1e64ae2889f108e019c26a896704120f1a033c4d50982133c1fd8067013a16642c385950b1e25742a1820923e629c49dd8899113e230442387e90a8e262c99a8a748fd3144453a879107aa1fa430387f514a6114c1f78cb901c63df48c891770bb254ca3fad6852902280a3f4c51114ea0f5447880910fd25a1422196e714051fa61ea8a5307de44c23f0c5a51d9e170c9554543899e0fec2ca858f00ce161c2cc895d041202748f98a710f22150c286854725d6262c449818510c6113c220892f14a6031c1f793d90ebe10ca2a1d1f314e212041ea844114a614441f7919122ee3df4405919e87f723ec033c4d500cd032e1ea96e480cf02748f983d51e62019c4b089450a86218c44184cf12c6145410184a9112a1fac42f83fb02ca032cb728958819723e42cc85870b2a0f2c2c780cb1d823b1c4a5895726a625421fdc945121a025c8f9896107f625122a1c09d23e625840c286c507ae224c3f484a912c6150c25681130a3e08040d244a98f22257a033cf31013a47cc1eb81450d8a019c4c781fd09521f8444987f5095a044cb6047f5a3e614342a1856b14fd12a604e91f31e62019c4c7887928ba47cc25484cf14fd12a6393848106f21e440fe814528d6481ca7881152bd6168c43788c92a71019e03387e3108205c61bc8793040e0f22033c171013a0514798855b00ce3a9436283d706f2374408984ad0a1a150c4c98937030a119c3fa87eb2761019e0b8809d0d8a051479886cf0b32161c2ca858f07aa0f5c0b283790f26081c6e88113095a14342a18993088629641f78067089e2a34b6e954714824d4ca96953b0c52028430a8ffe80cf282c03383c883130ecca964171813a1b140a283d7041206241bc8171022612b428684a90ad547ce29e8db69e6302742a383d70d8a5a2a752c1fd040a2442730c3d70d9e5432729d0e320ee0afc88a4df7841a3cc2405c80b11dd37b68719077057a3f22697c78b03ab4c549119562813b135404e81d5099e264c6978a7f0a7e59f2697c1d5013a133c4c98a93151e1e1c4b185990b0e16542c784e106f25b3c10383b1078a54b441f86172a1128be49b8467152616642c385950b1e4efca9648fb898229ca33cc3d70d9e1b44b5745e98ab6156453841d5813a07542678a928aff0f54b0e4467818e0314b6d41d5813a133c0ea437187aa0f5cb5b41d58f1a080429a819d07aa258c5478379078a211441e883f0fde20c445d81d5074a2904b74939728ea024414d86071ad2096619382de83ab06742cc85870b2a163c1ea83d72a5a0754a8f96e10a9d07562c385950c5a54ecb3f40f7aa76581204ec3d507ae159c7298ea501ee06740ea809d26d2153c256811304b255e4542409d83aa3a9407b852d0f16080c975889511761fac4498831033a12049e4957914921c249909465256648bc90c809d06e110861eb8a1d0b92294a1f8c3d72d510966296878b04064bac44a87eb1a5d075675280f71ca614b43c5820325d622543f5819d0ace0f541eb81d5121a5a3c04b895726d225842a781852aae12b20eac1d5088625620eac52d0f16080c975889511761fac449888310c620c41ea83d724a625849b4895726424e5ca3a96250536105c4b28873264e254207bcea50f16394c1eb80f7128a04ec256850d0a7e258438381d512b215a444988831d820e9c4ab41d592ce155c2cc85870b2a163cb4289510982) (ReplayFast.packedGroup 6 0x16642c3806703121b1c2a885490d3607242bf469b8f0e111434d8a5508a224cc06393890762278234dc52f0d3e1e1c31f8a531d82220c470951c8c7f14bc38483d507ae115caed9183233a220c20788e10e5d18ee10291f089db06a42a181cd1326019c4c481d18e12083c7f841cd83120f5c0e685c914f606a44cf854300ce29bc22d81d1151221ec47984571526221c43e945d114d07460c4806714de06a44cf845b07ae07342e48a7b0ab607442a18e6107aa5a2446c870d15261dcc53087910ad2225c449889f11aa22944238643142e13b44b592492c3e273a276c20f0f220de4a93445b8a1a59f4b3d41cd835206244cf806714de073454996892cf606240d4899f039a2a4cb448a890a86019c5378a33087e29847308ec1110e21f422d43f18f1e1d9a0e6c1890352267c0e885431cc2019c53785570ace1e4431d8a890a1e21ec53d84ed1126229431881cd14c2032c22083f0839b143c43d8a7b09da0734449463b8a861e442ab8189146606a44cf81d11cc2019c5378907079659f4386850d14c215a444b8893113e235445288470c6e18ec31f836d242a5bcc350869b114622b4b0f85dc8e1b06240d4899f2cfa150cb448a930f22155c28681d11cc25a1450b85691126229422086391531116e22d88fa89db15ac10484cb12d507461ea83d70e0a1c4446c8a88835313b43848189033a019c38685510fd216642c386c70a86008400a81a914ca07444868911016a219c22887ef14d623a4b12491187aa15fc7fd84452d59243604880970afe114449541d189da150c3c3818300ce29a410193dd1dbe181c04881d083531e1c1ea83d70d3e468c8d691890e66104424581a911d113b60c4819d00ce1c342a887e90a8639845448711121a2a4c3c884a9246e224c31888831d82298406584ec921b019c5378a89033a009400a83d709b204f44b5811b1b7223ee2628a7a914f13644b547e98a6a14c4537470d8e1a06243f48021002a067405a844b0afd1fa6226870d833a06240338021002a0f541eb855311f24fec3b9870503d212fc276870d11e202ec04882d105ae5a6426f8183033a06242a180670f26568495f905b1b3e5a444e7470d8b0e1654227862489db008400a819d016a074430381830312150c03384ed14d22a4c49b85310f0e1a7c9f544ed83061e44101917b27ba250a0e8c067031206742a99678831b17649834189831a0f5c73f8021002a06241d980ba831306240c6905f2b0106260c483d7031a39fc4888539132608342a187911b6e1434975889f108e1e4498a41898a861e4c0c68db70a1a56040c08539031224dcb3583b3123106262cc85870b2a163c8bd96d10311063638681d100ce0634276844d087e008400a819d016a147c1eb8a511252025c2b888a708ae400a276c70d031a147c0e8806707de11340ce8025004200541ea80b50ae213647fd813d012e1eec495418d8e1a07442a18067031a143428b8989076e27742768a510f260fbc3f48451125621a606393888fd327742c3859507aa29ac3148868831b063403383b5131113b60108015088e111405b966e831b1c340c6871103a21fa447d884709d923ee0e8870d111a3b0447988a7887e131452944ed8a8a150c03385990b0e16542c784d9087e112c26284ed08ae43544ae888586f2219610395b689db0f541eb84ed2332221c1f7887d14a651744ac47e98e1a074403384d9004a005409e85710f760fbc21f89868f770f541eb91772332122c82a416b8f260de40b547678c6e551a386c1d100ce29942a184d9098a11344b08a71126608141bc93e683a3019c4a281d10e1a1444974889311063b04220854300ce294443d87e88e1b074422785430f26019c5348517088224dc52c8ec1111a211c98a445b88ae53ea0e8c1d107e3150c03383d710ca23ecb4283f114d62a345418a0f127621ec2ab818d018a083453a95030b92227c516962f099625921f8c86511f65a14b50854300ce116c2ac871107e219e45348a0b2dba24dc3b388a90a2e031431788c1110a199c9a388f3082e29cc07484cb040a258a1f8c18d0e221564b4296a10a86019c1ea85110ad2227c44d83f1114e18c431c843d13fe247405f887b041a5b4c501962f099625421f8c6cf0da25b4c3dd83f088b7150c03383d507ae299453f8a07127e24cc29185570ad203149d58639041a36bc449889919ae48ec452862f082e1074174870d01d645b422d917490cb10ac22941d1ad42019c22188fb125e219406b890d03a2299453f898f0a46083c0c192bb26f6580c4b04865ad42019c432863703a2299453f92b9131d21965468a8310ca283a497c44311f624bc4ab86370c86283a4abd6a100ce07444a2ca6514fe148c956493f87ae1b3c36895c2925f035c22188fb2d4224340e88a7f1506083cab893c713c10746497851103a124be2a180670cf25724534490d8ebe18dc5468a83041e06349ec48fb8a86019c5288a5914aa21ec28787e98842183e1b68a668a87019c1ea8a6d0fd22a3c291860f11f6243454a94d51126225444188bb0a862924b12892e8a8724343f4806707aa0f5c9b4893f0a92150a49fc3af11f524be54d90fd150a3b042218a5e921b113c30748fb8c1e113c4cd890d150a061447d87e9151e019c5368523125d24361ea83d726d22432497d6a12639243652488fb0fd2)))) (q (q (ReplayFast.packedGroup 6 0x260c4ec80a1034d03de2a1818907ae0f5400a936914821e442b48895117600940d4806711f2293438287690eea1a7c39786070ce100560128441002902762208024802b06240338423002a28d452a83710a861e440d480670b32161c04e86c714c21a7c38383e3231102760c483a9146900560c483ef147a005451280f7013a263c1d48543127e06a4acb8a88813b062451e81a900ce16642c38595075627841d786c7151218b430b809c81ef062451e806706e100560c483ef147a019c07b8117002a0dc61d3854a802b150c3c88569113218bc499837113c2062451e80250352019c2cc8587004200541ea83ab131e02d404b91a11fda188c24486c72285045e227802481ef0fbc01280f7089e24ca07bc3ef07ae150c3c88569113e211c44c862f022e0094033837113c2125c0488417082203dc8c086230a91125e75e961f140e23744de43718132518a08bc0250312110408b895907de0dc208bc543004a110421181a9022e125c1f793cd0841125e03383d70efe2892211ca7f07de296208bc54306e61b44012865b035206241eb87910ad250ec416950f112e045c41488d50846527437a96271042168c2468495115a347c8b74025835206242a1806707aa0f5c0128a4526d22a0c2ac85170a8a5a84546849721aa172451686d10ad2224c44f84eb09ca139c1f788a514ba18c4065843d099624ec05f8965041a58ba275c543035200942a296a1151a0f5c1ea8189148a4da4033849721aa2a0c28b8569112e23542a884eb0afe45da24bc02507ae125c53a8545151a5a8427581a907aa062452293691506145c2a180670ad2225c46a855122fe15fe1d785488aa30f5c2e48a2d0da2132c4b2814306e653fc37a4497804a151454696a109d606a41eb83d5031229149b48a830a2e150c36785510ad20f7ca21889712ca0d9c43e8877096a125c09f811324f1154634f83af153115160128545087e29722a2c02507ae0f540c48a4526d22a0c03383ef0aa206a401283d707aa062452293691506145c2b8919889d706a401283d707aa062452293691506145c2a18067132e06142a28a8d0afe29741f784c521aa29d4275888710fa1364a2e89648aff00942a28a8d07ae0f540c48a4526d206a403384470042005405a85711506145c07b8551898a43522a2c02507ae0f540c48a4526d22a0c4cb81850352145c2a18067004200542b387912542152c4498863110615145078ec714ba110c05a893b01ee025c7f6848b23b915162b383d707aa4da4541968514ba494c6af8a9908a605949a989ea8a730ebc4ec445b8fd214bc22d899e83bf47047f040f787aa0f5c8cc917f0822400a012c1a9031203dc0ef80251b6e28f428b86cb0e9e1c420efc0f7035206242a180670b32161c363960b0d362932012c50d01ee06a40c4854307ae1d4483781df004a15143668a410c1e19e2012c067004a005438641df8226150c3c7818907ae14e473f95811482260c0c081df03d64774048809701e6249207bc5510ece0f5c1ea936900ce03dc1d7854a8aa31d9c1eb83d526d206a403385990b0e1b1c2a4855120de07142bf476787ae0f549b481a900ce16642c383a90d8e59ec388c3d7228644e4244911e8e1b152c26c813c8d9b12bc03385450262137a365c3d50d43450441791308d371a7c30891488cf30f5c51d85c914350e6e0c4839a8c7f148c28b8a7e87370ea41d989d8813b0f5c04e41d1a30a3fbc20a917881ef161c2ca83d5075a0ebc31480f6835306242a18067146e06a453781d114d61e3c1d7839b131112a60b2845287370f5c1ea936914ca0eb40e689dc83a3019c0c48a37035229bc1d685430f26019c1eb83d5031228dc9b48a6513ba07444c481850a3e0284b68931d1256114453441d180ce06a45378189075e28da0e6c1850a3e22220d4c1cd03a2019c0c48a370a861e1c39381a907ae0f549b48a650a3a008400a819d0aa2243448880b508a20e6c53541d180ce062451b85430f0e06a41eb83d526d2299428e8a69039a1fd425441cd80ce062451b83a7131106a61eb83d526d2299428e87270c0e185c4ee81cd14d2152447881a90122061498e41cd8c2229ac30383d500420054b0281cd033a114405a41cd8c2e27740d4c3ab1311062603381cd03a218fc0c48611089629aa0c4c1cd03a2019c0d4863f03122624b448a650a3a161c0108595002a0f5433c83b10c5a23c498780b7088e294233cc9890b0e16541ea81c9076218b4b02463f80ce06a40e685430f0e07445348529131218fc30b83b113b918fe53484eda8ea4bb447443e38a52103c1e5d4012a2d07460e685430a5e0f8c1e581d10cf21e1c0e8951d2b3a28a21fad013253a45f420b8ff28797150c0c481a9039a0f8c1fa96890b32161c03386c709da14bc34f86cf0d961b34368893f120215c41e544ed8a5e1a7c3c3951d11ce2354a9e836d2b362894263863f14410fd629787872d36568c4bf43e3839a14bc2a1869f0b32161c03381890d8e009400a83d70d360f8cb3e9299027a136427643e38ae20f5c2e481cd0a5e150c34f878700ce06242a984df02a20744a8e8a7311ce2354a1e836707d50f2e1e583d5234646248cb83ef07ea0f6442c83e28d37073429785430d3e16642c3806703121b1c2ca83d50d36468c8c48411081e400470491b28d370f5c2e481cd0a86) (ReplayFast.packedGroup 6 0x6c2c78273002a119c22492b70842135c24b8a291416093c0b944978042083c8db88410fc620a424b8a21267a254a24bc0210b32161c2ca858f092e2574ab78950892f00849e14467802a135c223893682e7008400a83d714b24c0440d87e31052518453984cd0db612fc4b1813f040e05ca0a5c117145a0e6c1ea8021002a0f2c21084d714ea2594546814b287e1f8c420889c88b70f5422d801509ba135c1e58021088e119c5398963029608143e7445b802a137426b83cb07aa045c0108a2d144228a44a98145041a50fc3f284410c5e493c50e439b802a13741cd43d5802a1374010801509a6135c1cd845b089e29ac1ea8a8c88b7005426b84d30042116c4ad83d512c5116e010805f126e24ac1eac52314cd0e6e00a84d70042252498889c4822f00541c18116859f210c1e0411787ae17241678a75084225940a281171392008400a84d309ae29ac54687990fce4b8c49d8997073600540f880d7257e019a1cdc021278e4b04a2a42cf822e108400a86dd077a00842c385950f3e0b3c0339609049a4afcb42864d09a6135c38192d107861e0c39c862d064651541cd42cf83e25a040fa80150f3e1b741de80210b0e16542c7845b0f06134c26b87030ce21ce4316839b28aa0c8c167930524d50e6e1eb85c907aa25244da89c5073659949b485492d05116e010910907aa443433696ea88470b44a0941178846045c22780150dba027422d849709ae24da24bc021002a299c28696a32d4a250c35c892a88b70aec010820b251e005436e809d09ae1aec5174117822e2a34223c0212591108e223842313d5111e00a86dd129a027221ac639246a57da216c52909d9108e9f880148043005426b80210843137400a4021804257b44b14021802a135c01043e3827a0cea04ec79f0e050086010844f07c6108404e836b145910861b58a28813b0f8c00a84d307961084104801509a602741b58a1b143e28cc38485252b611086104809d07ae0dac50d8a21143e354c95d8a251cfe25fa1f1c0150dba008422784d30796110c04e836707560f8c210953108461c0c3b488f9085a29045498a5914d229fc22d8611261d10b60108443040e0274a6b889310c610b430896e32c7510b6b6b8a16884700541b386dd07562534210d6ef06ea0084227801509a60274b6189ab138a273cb3284ec87c700545228a75151a29ac54c820929e6354c3c585250e12225454188bb11f21da438186970e650f2e264801487571e6caa84021804202741ba839b802a135c26984c907ae4fc44d589b9136a271495d8e7112e626f473f92db139d0dc604a8363853a3eea010c09d06ce00542cc85870b2a163c26984d706c60a641b8820700424ccca964021840e00842ca82b707560e6c49243ab8042165415b820507364ccc520439b87364ccc534439b87ae4ccc505829d21ce4394244833521dd0dc600a836309ae02740108595056e0d9c9f0836b124228a40eac79903a90d8e00a84d709a613241ba809d07ae26ac48a89b9136a271495c8e711a5e25cc4de8e7f139d06a67868e00831321249b99270819708fc147409d86d6027408b8a2907ae0f549b48a25002a134c50f850f2559027600a8367013a135c1d483d707aa4da40658a7f074e5a4c95640cb802a0ea4b3b813f07ae0f549b485c90bd2081c06583a92dde571444f88472651032e54980cb074e264a08bc4d70029032e0c2865e813b0dd4103836b06ce005404e96850196031c50e89af04ba0c2c1af40cb86d6081c1ba809d2d0a005406589a7143a24842278a2d0c6e135c51493f12ae22752065c16106d6081c1ba809d2d0a0d9c00a830b07520d7c12e8855139e24543c6844f07ae172400a830b06be09744dc83d526d226f41d489cf139218dc38381d903ae005426b84d3138a26d428984ef08ae10b421a84b2813b0d9c04e81170752032a08bc0bf002a00842ca83d5018a031c4fd9677061606a2065c09d017e0d9c08b80cb2d02113c48e80d11251032e04e80bf06ce0054010859507aa03dc065891d2cee0c2c0c481a983d210f43ba83a5267d032e00a80cb0312135c50541898f1a00540eb83d707aa4da40688a5914aa10842688a510a32115c97d8fbf1119032e1eb83d526d2032c223863114fe49645464117802a008450b894301a259dc1858a6103d20d7c0658775074a32b41d140f78a524ab204ec9f5018a03444908a1d0892032c2238a2d0c620594b778a29261a184451940678dba0d8a012c489232500560d48067022e03dc08b8015035206242a180670b32161c1ea83d7004a1b1c1d585490aa64da447c8a41149a1c143c8869f079646748be929d0916071482c4025822e00540d4818900ce0f541eb839b07560dc401289d926d214e42a540258312009400a879d022e150c31183ad14820274b538a351126218c968887313f10dc61ea83d705760f8c8ba917d091a411c1b88fe901420ea41da898287c70aec1ea83d707c6467424a905306e23fe420e875323350f8e15d83d50912122c82c83710ea60fd21d5c3d507ae45dc8cc848923450e6e00a81a90ea20cdc3dd4371838a54ea00ac015022f112c01240158352019c00a80f78a1a18fc6db845a802b06241ea83d7002a4da452080f707ae0f549b481891cfe260c10195810302150c3c88569112a1fac08b82bb0735045e1eb83d526d2)) (q (ReplayFast.packedGroup 6 0x243607d84688edb1dbc3b6824d020607e48dd8151102e397413a490780fe56222f1c7790eda1c0a2f0c529239915e62f185790bc1005600a909c920b0054b39467f802a19fa480c0152a9123fe00a93fc8e37005438d48fd802a581a47dc0152b25064600a819091f3005496348f3802a507a475c015289923a600a936691cf00549c048e1802a569a46ec0152acd194e00a865291b3005471848a7802a3602451c0151ded227600a9466911b0054a284889802a4e1a443c01523d5220e00a900a90f700549b24877802a4a9a42ac01523dd20b600a8dc690430054919481b802a474240bc015239d055e00a8156804f0054013459d802a16721a5c841107a20a4418834a901f1ed4b2890d3201920361d683b713011fde01c8677290d1fd640b92288963000c117822b07660ec45188a4b133a250410394fd030603141e08a79096221123f8c7e9076628c43e789688fd3166c2c485970b22274c3e7894a8fcf08bc115838306bd1f962ec84e88f9f08bc115838125491d9e001829d14321f3c1d3842112fa1d9c51147cf94320ea451847bb81f219dc747477f91fa58b4482476784021484b1682c11cbd1946114822d0ca107be0f681ee8e6b080cb6647338f124f2a388c20b07911c363c694748deb18e4b6f46f3820658f2369c7172bb11b3610795e48bdb166c2f646cb807a5b222e3c5c71b791a762d992388d37083cb004679841656da186c1550619108e04084228cc7005417080032585197e1bc95a88c7f00f4905460f83fa4cda304c2892a85062e343818a8bdb1b8477545e98a6242fa173c28905cd16661b5935a8b2b08a411690708b1f026430a926482971e540a54587a47a0baa289c5130a5a161a289c98d0a2626422c3c52114f915fea638d448a8728642a18a468aa320f491d8845018a082c938834903b915163c693151d1a243a2a1c22f04560e1c1af4133832614fc09944b18ab6500a21bc55d10c651fc3d984b1086d14e6422886b10e514664c08095124509563c5856e83535414b0c81a88007000c115822d23f20952277c01f0b2e101c288852b0a522a044ca90fd152d095e114822b05250956001825704aa13bc229450f8762243a277c22b045a486a276c78d262913ae063932c88a314b495641a9845208b40d44449818e13aa1f8c20b25950d361ba93ee84af037c32b934c84ab1624001822b27ee08b490d94790eea0bd40f5859b21a208bc1d182550ae2166c01182290456142426784d9098a11f4abe905b052626ec4d989b7128e25bc08d8db884ab1dd4114822b2b9e133c26284d720b60a4c4dd89b3136e272c4d689a9138e145c36783f0800716242cb800313a2095c50686290c2a57b450482552bc207241a68a15228214bc27642558006274412b85970b1218a412a434d80060ed4af042a58b2e16243148229045a541486d425784ae246c105844b2666282212bc2a5003e165c956852b0a5214444bd8a15140a112420390fc84ab08a411690da8007000c12b8255054b1144504425584aa0ecc50a425584aa0ec44bd83a513ee1c24152809110ce1fc427742a5876225ecad286072cd1095e12a83b112f6080448d95bd012e095c50a878d074a27dc9a586072b49095e00186232b4909561d8897b000614ac29a8a09142a11440d2c6232b7a5692001c3b3142a0ec44bd8201034a494442188c1107a20c442287ef108223542878a0d0f2e0aec47f821f04560e944fb818328ca4e5c29c8257129e0e241c0838d134627cc50885d906020c0c36886f30d3e1a741a680030c6a09546fd947e80071fdc3fc87dd101e0a94001806f024606821a6c5ed0c12198a12bc20124a2210446a8797045e08ac12b89f329fa0e0c1bf8a01142254a44d142578402494441e8831272e51943848183107e22ec42287ef108220a43cb88ff043e0c0418181430a32046429a81a70e6a48640378e771dde2034369800b04ae0d3228cc20124a221143f785188a73080492888450fde08bc114833b0226146629a92b2834b0ec44bd8a150a1e08bc114822b06ce0cec0d2894f06f20dac28c8a10834b0e944fb818302260d9c100822f045604dc95289fd13e614cc1b681a514221fc427784db1411143e28783b112f514661af89f28a1f28341d98a150d2e1e5c1008519140a061429087070a1d14661008a0d0766285434b8797084227dc0c187090a6a143e47580912c2d0e5e29592ac82db081402f816c86970e5c1a544ef840614b444f939a8843066421044ed899e27f2275c7932659001e33b80070d4d0dbe01d85af06dd139e37c86fd0f0513960e284cd81064d62259c66d0cde1a0a24bc5b30b4a420a233c9c70c22273222dc8cd007247da223c6d90ba1047e01d811e884308bc116872307450f5e28585050e2e154a1eacc1d17164f24611439b9f9e446c20e913480431e5c9bf401580424b2400a401b874e0ada00ac39b002a134c26e84d7003600842cc85870b2a163ca9689632d6229a410395b710821f8c6e8811b0762264a1cdc44707350f2e10393791ba10e6e00a84d70736006cb6e8021040e1854361439b802a111c21084d712c505ce2d783da829708349d141178f3e4b4200dc015003609dc26984d70716111c5348021002a1bac1eb91132212442c8878d010916122483b902d0672445a00dc45b07360f5408b814b0796) (q (ReplayFast.packedGroup 6 0xa74116874f21dd0a9601183ef12820ecc48b80030752248c14e8594834f08a4115822d0c0e0b0c8338651067e392412d41a59f463ef40d08113007203e487687a71f861fec32a4185800604fc06480cd03b2008c1f789410766245c1da890f0752248c0c1829d0402007c00980b311ee0dc4114821f045a0d9c195837f0782247c41f834b10260c0418181851f46069c0d08fc5058e00e43d78b56830b008c1f789410766245c1da80a1121d04fe01183ef12820ecc48b83b5121e0ea4491818300060a7410083710a4204fc1b3838906fe0f04485891f107a050c91d81dd0eca0ba209fc02307de25041da890f0752248c0c183b3122e1484001829d040208bc115822d027e247c0c290bb1c0643c41a181dc830b08ac116818503ba0d141a090bc830b08ac1168df1067e381a09fc02307de25041da890f0752248c0c183b3122e1484100822f045653f41ae892d027e156c0ee402389de000c0628371030a0ed40d2897727120ed411780230452004c3c98799133226441c584db0d7613441f141a589de06141b183a913ae060c1da81a50a860a944f445438b3616242cb8591088a54b43cc917a86c70dc40c283a904160d8c2a187cb1089150e98a932907821e4c51f8a470a86136c1b589548f97025400187d31d790d8e04a84ef030a0ed400f80130166000c1168362830b082c27783ef06e21f2c5258421074e2a1c4ce818513e2025445288450fde2032452c22904560f041b38294901b147c0d347cb89de0fbc4f88003018a0a7440687cb0c5e48ec42182e90eb24c52406c00301324e72290c003053a207441b82e90ebe4e12277c3ef07620ecc4ce84ef124a2a5a1f7c727034a110421f850f07de14844068a8a8a43000c3c5820d0a524bac44c88c1124214821f7c7270006229431c83ef10190a9615284ef12ed143e0018929127218e43c4861124b2199c49888bf084222ec4919625117a14d42874929834a111407b89348a1f143c48b4913812a5082290c3b108a226521b8c9130a42251c1028371139a06940018441087e271c40686390bc1148629089a1000608bc114822b045a05843e789a5125225bc1d3813113520a7481390712172438407c833f25a6438c2d8832b21dd24a61b889cd0a422684489809512510dc629089a11226000c00f822d00260ea41da89a901660dc44b74929833a1c9c1dc962d084226ea290c91307620ecc1d2896f139a14844d44927883e448a492c441034924863c486112901229615289e890e7083407448198f2a19a2406c0030c722a4430893168e0f1844361452189da575442245158a565b62289c89b29ad0fbe10685e08693226c9bb41a58a26000c1f780c5034a0d2431c8515133a4c5ca3d86070c260244ad289768a2b0ec40d2851307de14544ed887313e1145632d82a48a27000c1f780c5034a0d2431c8229045a144c4c283b7262e51ecb4b89da8a27000c1f780c5034a18e43cb931728f64c54422886b082e4c921f7c349034a243c32d83b1054a245a1a4c003034a18e41f78513124e248c28a852112821e240c1800301a21574117822b04020f1c422883d299648eca3f813f05d61b241a48365123d14861d989168a2b000c14e93af247620f499a4513834a13be289800287df000c0d283ef09de144e062809728f513be0ce80030452007c116801312820eb4059891716e63b5a1f7c421034a13bc1d283ee89df000ca1181a487df1e240018931122e1c1c290861325f247220d2c8a5124206941f784ef074a28fa277c39713022034210899d0a264ab21f7c0030a2a03140d28921114a0fbc27789770f324e22277c20d000613bc2a88095273a18bc421932887df295c4f28a3f08420fbc53e47578fd6517a2a8c9d70842277a28ac1a51242229448789351246108449884ef8a2a4ab20d2c8a5125e15441068003018a2484114822b034a4ca442287d301d6095c6bd8924834b1d5c49081a509dd15463ab88a50aa20ecc5484551914a295c49089910306000c321855d0a8a24a43c6883d0aa251fa3abc93312422294001890f124e24d448b820303060a749d7881d1032226c41993850eae15ba499c921114a000caf68a5713ca264414e81ff012a4ebc9b9939c92432294490892fabda24d2490c003124257b45488a57075e0edc51f89e5053a48449d783ed103243f4419934914f9248649080f7125124ae114822b1af524a6001822904561e3498a88450fa621246bd822b144e08a4a7289c09243000caf68a570f1a4c5441e923b285a095c4e044ef914a2a2c27792ac914b24842258a5b12522a5c4ca892b150210845218709030624e44ca81ff0006190c2ae822f04561e342a28845107a532c452813f0d9215441b28a2a925724e44ca81ff0006031438385210f1a58b49c889150122181cad289e89253112c49c8921132a07fc52d8003076627a404a939d0f9648ec9d7829d0752290a492c003018a27344b780971c9d24861d8892108960a92490c44b13d121ce001878d1daa4c54422883f10d622ec763887313be105c20a84210e1a275a48ec3b72c2d246e04b922c923314a42b64915812a4d5a301c19103950236046860305690fbe063820b01324e241f780e90eb24ee43e548c78c6e231a488d42f01e5205e1d181f905da4b920abc0a50156205a058c0b10152055a42cc85907cd) (ReplayFast.packedGroup 6 0x3aac6ee83e11dca37bc1f78dc286e306945278e3680db01b40358d351d26375c1b1c04f03cf16cc12882891786038c2d9855f0aca058c1448d450ffa22b42e041238246348c0358dc51cd6044c027828906e2068c240886c824701ac6e28d23034a38dc2af85631b22129c09184df02c239ac0f381f51d0d0d160178da483eb013c1e183631a89079e0d28e3716d239e424481a30512013a091c6eb005e013c0b1828929a501ae03581e7034a126471b406b864e048c73c81a51c6e15842af806b064e048c74381e7090219d473585af094e0d0c0b9884f11721aa439384211b21048e22d83e303ce07d4091882b090201ac02785db05160d1459687c70dde214c4778eac87c707d40b485da83eb01ac6a7804f0c321bbc0358d4f03ce12040d28e3709320d0c69d867507c5048e0f3848100d6069471b804f0bb6048c377849903e9048e2ed806b04ee079c2408d1902d200b4277831b1cca03e40918e250fb21f0458a44ef8bb634640b4802d009e09dc2d192751c4912c68ed88ca872719dc19f8f0123be34da0facd4f1d5a3bcc07d877683cf0c9c0fa855f0ac6079c22d839302fe137a1c9c45b034a38dc2af8561072649fa22dc32700d61dec3b78702872704c42a5406b809e069471b84a5064e176c30c83711cd60c9c30c85db06e20e4c0d28e3707c23a642ed80fb02d201ac1418251005a069471b855f0ac201943e187db023a0674a594393864e176c30c8d2906e3079c0fa817f00d6058c0d28e3707c2157c2b1803b0b4a0dc422d8d231a760a04245839309bd116e01d81e703ea05fc0b1855f0ac6094414184df0dd649a445887c510a201944778169091639e2210c0fb10a61f7cb5a8124881706947398e3687df16bc6dd43e39a52498c6a74363a41e0d8a180c5b506010e4e37593df07b50dc60d284a51c6d0d8e017804b04f601921a5c0f902450d161458b151c490d0e1a1803b006234321a1cd97005a34a21a0c33f27b50c1ea5f840a860700ec96a43018bf21d3c169862685d319d433b8ddd1dca370a167c4d309aa0e3a152c3771d850a7e44c862f10e509e60a2946c849f164c2c2862883531d3c31541a5835206941274251809a3892127c5650ac2100c7154235aab222ca0d2c1a50bee06a47154233801a381210fc44f017106a62068e1e834f19d433b8e991dca39320d2c1a5034e3b6c2068ea8834f10642098e92834b15842b29241034a3aa420f8d64834b106420d8d76830b14a4533413f89ee598a072d3830b31033619595c081931b54a7d40b38d7a1abc2ce409ba91e0a2c405402382d2526200fc5b3007a122473640138046000c066809b045e08a411580e500260e941d88a4b120626043c68e8d107a48ec00f8a192bfe093c1958329218641a493890cd203616c4320863d0f75007e117822b29fa1f3c51c8955028a017c1ba936a8027004c0648022802704fc0668099027e007c001829f030a039404d81a50352069c009401f804608bc114822b21865b5483a4013830a04fc0728023000608a400f822b045a004c10f80b303860e9c80d8955049e1f3c3b3421f9f4a3ecc7c98279065237b20d4c185027e03940118229003e08ac116801303520e9c0598fa51f663f6413c832b1bd906a6001822b12aa1f3c50c95ff049e0cac86641a781f2008c0018229003e087c11580130cee0c2441188250fba069c05981c9033a04740908233092642020d3cfa51f6608d412887f8834b240c4848421074e1dfa0c2c13f0046033404d805f035104fe07280cd013627c44eb8551074e25dc04b962c81cb026c1c8813f01ca06741dc40e58046033409f80e5000608a4116805f030a093c13d92df0fd10616001822f045208ac11690b9218641a4788829d06560ca40c287e881cb08ac7a382291e6a008c066820b04f20f040728844827f008c00180cd018a026c1d8820b027e26742a288450fa624ac0754185a19a406c180845a827f0334105813f2b4a181c0c287090a6a4e420c2c023027e0aec1c88003019a08a411580971f4a3ecc127827909621fc209fc3b12b79033604d850f12810326114822b045a033204dc3b30136008c0018229045608b41d483b512ee04fc4c0409b804608a400f822b002606741d983a90166080404d81831246275c28c80c9284a3ecc3178279059d026e0118003045208ac11683b30752026c48b8923027f0a74066d0b920e209ec7a8409b8e4e0ecc1d4809b0fa6007c0ce80130166008c00182290456031404b80cc81cb000c06287d304f603aa066cfa501ca3eca064c003018a007c0ce80130166008c114822b13ae1464a1288f504f63eca04dc01f033a004c0598023045208ac422809b0192509404a8fb304f20f02064ce9d07820da43f8409b908a20dc00189170192248a011c00307de008c4a083a9076a0ecc491890f122e08040c1809b106e2114064d3192709026e01183ef12820ea4491822f04561fbc44080c901360c0407e891f29fa1f3c3f3892d1216517449e40c980460fbc4a083b3122e000c1d48923053a08bc11690e08137087c01183ef12820ecc48b83b5121e08b4114822f11ee007c00980b30402000c1d48923053a060c09f80cd019206140d2809b0016208c40487a70ff608ac0d382a529a208ec2bd830705d20e4c19f90c085d3008c1f789410766245c00183a91246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc54194811092c71dcc4b1495d8c0225724b1c6050dc91c8e39193ac92c31e74338495f868602ea415c017105525761cf82b292b70ba493b495982fa05ec0e541f783ca07dc07949578ac609b24aac21303951d063a08717245623c24a9c125044123de3a088f692a303c4077806c929f57d4149459583c616548f1494b8dca01c2005c30b001525261df82f723d2015449a494780aa09ca4a2c3b90aa6153c24c936892871b741c183aa92831e6c0fc493d927a2a7a49fc38126b924f61b58ac29277113c315493986d6302a49bcb97165e30ecabc8c34926b04941394933840607fc5654931892213da497c4f7092a4a62496c31507451b8e9da86e30b3924ae55c8af727922bf2494cafb06da2bb2492c2e90959248e5e78ce1279233a248fc67f0bc5026e377809a922f181424c8dcc8e431c842ce490f8b864f8a485c041239524262458495200d241e1748905821249da481cf951f4212247cd48f78e9601c247ad04f20ad23867ca8f9f081e3e62465c4d30aa522fe3da88f0914b0ba4088455596da0dac65340018aaa0002445c88b0922124c8ac488ba2a612548b44887891e410a372c6e50dc21672189c2b70b260c4a440c5ff00e121b62c986e8905b2ddc32f8cf2810b021417b482b803a057a1cec39d0112330a25ec4bd02bd20961da862a90431cfc3a48070902f19f4315480d8df61c04038480b83c607c42ca817e8f0331d41b58b4a8ee31dc43c086708e2718b4389859c90131e7c05987f991e61c0a3f8c17502f201b23f4c6ef0b4657f21f1c42107c618b23edcabd15e22c04b4a8b068f9f022c6d647cb8bc61a423e1ceb911dd1eee2e796bc8f73093408181a706b210842ce47af8106101c05d858b247e0934081806d103608823c1c7730ed21c0a3bfc1bf036601b23bdc4bd0b9e0d6c0af84dd0dd1069607881a48eef4c0c22941a5807e069448385628edf16d4ab447678b6a1af431647478422054a35ec61f0f3a12ac39c86bc8e3f4e9c2bc40a391e6028a11ac5a7046a347a38ac27505251b7e09282748dab0d0c05b46bd824a167235ac19100d91a9e84391c322911a9632194048d472b541b68adc8d1b022c036468b8e36140a076ccb32b5e03b2341c36b19450afe84090e9057e4502328c5b11da51906a23911487a70f3c1e9912689ff13fc0f7463d8e36142230cc7170335176e122823f0c5917060aa81108b67078c9b7459b877a05440364595825604d4331457f842e035c036456588021c7cac6843c8ac7015c02a806c8ac3168ca57455f8512068a2a8c4a11df115161458b148a87168c8e945218b66409228cc4950345143e2d792d88a0f1254445925f02e513de27b850720ba123c82445078906121482844f7a0964182277c6b51209139e843914705123d92259c37f11c112c620384050bfe141a0d2c0f10349056617781588017002c40b44ab801612ca234c00b09cd117e005845e88b7002ca8c44218016597a205c00b2ce90ff6005967087c7002c3a343e1801633f21e8c00b2b210f0e005963886e3002c8df436380161b7a1a1c00b2b290ba6005868a84a3002c3414221801646e20fcc00b2a2107d60058de683cf002c70641a780161a320d2c00b110d0426005810882c7002c38a4125801649ea091c00b1059028e005882080e3002c3c1406d801607e2035c7872a350146005868b2499013e1bb8a66803f168c25886a6801734640368051001601ac142802f06ce013ca2d88030f8a007c03881611a1e3b2a038c76f0ef6028a00fc00b00d60a140d185610abe069471b806d0a921c9c02883670ede1dec00f849500e20584051c70324fd01c6a2d88030f8a00bc0d28e371a1e3adc5b48d9c809f15842af81a51c6e01b42a4872700a2002c0358285005e3ab40d385b10476200445c86a50dde013a036c051001601ac14281a51c6e120425381a31b2e3ab40b4800b00d60944a38401f8cea007a028c1a51c6e12ac0d28e37001601ac142855f0ac201b40d1848100a101b6035800b1b2e05a40fa406b809e01ac689800b00da35fc0b483c280db01ac08980a307c63562005c06b00da372c005806b00da3564689812300e21bac37f80a31bde0ba424a902280e3002c035806d1ab2344c091804f06e235fc01583c302c20492036c06d06c601b40178123034a38dc038804f1b12058c144817b07fa53aa038c06d005e0884005806b034a38dc2b0856503ce39ec6b28e9307a201c41a184991d3203ec02782510afd0d0e005806b0816079e0d28e370abe15840f38481094a12646b28ea91d5a1ee474c88d1034e03ec4008d55117253ba0f3c1a5293e38da036cd290016341c208841d1a6a3a046a5400b8016069471b806d093234ec2528d4f0cea34a40358d13003e069471b855f0ac21c9c0e4854e80db0694a708e36801701ac091806d009e09440b1855f0ac60f841f183431b12049411085a7051235140f387fb10062014437800b09be0ff637594d280170f440d28e370902129424c8ead1d32069c07d84690ff20ff40054125834a38dc2af85611b9616942108481094a12644778def1bba214c42782e901f61f7c45c86a929160492210c1a51c6e157c2b1856109be152437586ff0e4e1aac6f743e3834a1a8c71b43e1809e0944091806b02c205ec1a18d8907860a24a678d448787069471b8dcb0b4a) (ReplayFast.packedGroup 6 0x6d40364b8f8bee36aa5b9c1c32af925ae0de81b100d9258e3bc896288cf119c4b54af1981240ba498cc0920ed042e01d92d6820f041c085492f834641da27bc92f09ee124c49848f5832623d20efd1c103be2bc42068fde91eb14fc4aa48e191c223d420b841d208d2da62fd8402944340bc241903489ff13fc510492796d23f2c493911e96d32da420c841b1fad2da68a08a9b883a3f4a534c7b5073729a41cd4a738f361c0a440d065153629ca2fdc5fb11012d665ac92c486230c441b24a8785762a1a448d59911212d66278906e966713c423c4a7b94f600ec01b8f92964b20846ef4b1589822e32580c1f9126905b63f1816c95fb0ef436e842095e347047ee4ad593a628c2561c50b126d2a6e8328e0b092246c254cc75f27212a5e3cd87f892970ef44a54a9586ea0da45ac4a939f4a41e4208907c94d329a49db8fd6806b3c0c01a8236912322440384a69881e29a2548cf49202a41d47849086951f4a6c7804a8d8f1e5902545d5992ca601c2534c4171f950dbe5459121228e40e41b79102941b0ab453449f1941a27c253cc03d14f129de5468a7716552a361bb961095170a0486190c720360dbc86642b9a1b60e9c93740cf80e2033c15c4035806a00e47ca4a89a4ee41ba543c08d21b51a2e237868a950b2c941b58c00946f4b2460e49d9946e2762541d117205a12548844a818df21bf421095b894ff4424816848b221d189e2c2862694fb2e4c61c8c312d2a304253dcfcb006640ba53cc0371f4929de1bc8c3681bb03744514a758bb2444a539d18d09264612538c1250b3929be283907494db53f426f4a6b8b02557a534c2690b3929962c9963494b70594410434f869e069c52a477ba24a44dc2088fd880eb425c85290890b4a01d41ed44158ef6296c84d84151f51296e20684111f591dee7d590970836429a246d10d1f921044884405780ae1dea011c48d0045047e245811e802b297c00a4a3b840e296a2b0c03b0ac1141e01d850686df12541b748ffa8f223fa42aca5f10a9242e51d8e148c9f0b3448545658c9e15922bfc3bf0afd298601e9458873b0b4c1ce4a5faa4a004a52ec61f0c36113c009859c824b09340924a5b8c7258fa03bc22500ed29663c793088a37146c75148078506201a446d54b1119295e24d94a8857b405481382bd1f252956310844f002623a443b85d094a72f442858c34945f2f44517852f17b529465e88a2f1795291e83c912305863f2a4fad01520760b0c7c948e393ea238a4bdc44f002625ea3fbd12521f641e43fb902e8e6b30746118735171529165238a44949f293c49b4931890e24c48c14a4f8a16299c28589d0949b005c1384a4b98420de45934a4986ee0dd45b34a4786ea3e32522cc3306f22ca2521c787271529061b58ca4947f3dc46104a3d881e4572085c10b00d928ee081827f1a2d27664ec8b26947338f420e8d5a946f0dd41b48b50946b2ffc1b68c12946725a4514493992722cba518c9db145528be298853519c528b65bd8b5b0e1228a2515cc3516523074aae8b9094531e349c64a279962039467b4a258f1a51bc928471b8e361a524bdc87712f5287e2948a1e9447288c78d840f1e41288e20e84111efd24be94c892f256213da510c10907f9287e3c592f52a2d24063c5940125d51f2e954834311b919fe72389ed1c8e1e743b8947312021f2c0b1867e943b2ce41bc8c6a94370fb447846e38dc601c250cc79f1201282e5058b38880b022c2024a178ac609c250ac0a50156009a509d51518b527ee4fd8c5e94234b148378a0f89e61522506c37506d22cca505ca0114cd282610083c8940f14945334a0586ea4b22501d2c918d528062948b3e93ff04b409c802693fb1e4c3c68c7093f72cf408d8baa93f30ddc1b48c4e93ef1b9c26f49f586ee0dd459e49f397d64b74294852b17e20ed45c149f1963e0dac5f2442d8f1610b24f6c8f90db20eaa4f5c6470c9202cc2f149e9849a09bc092c1030249023e0f4808f10352796288852b171d142e294850a93c30cdc11149df803a36b24eecf6f22ca0a2484749db96520dac60249d986d6300a4ebc30b127d27562988b9093a714ac2918b8a93a330cc607957b1721273e615851f1721272e61d8b2f184630a44e4c3792c35094612886c68a1714d45c845098a12142c24c9276938b3f6484382bd21dd26f65e1907893773f2c83c82bd21c926e65ca836d170d0e8e1dc830b074526de2c0858d0d8d008e0168022936b0ee418a87228c03180415949b387061f9c4d649afa52e265a4d6c79f120251cc33887030c8e02ca4d5c2b110560f424d3d5ed186926966ad8e3d058636f24d1c31b0e452676201899d0809267e15982b1133b160c00780bc9337302c1b68c3a93330fac4af499786360c9c1b0483b9076448a4cac21711ba4aa24c9cd011f99263e15d9261131d264639f85f50c59263e6ff942b1ab52636126810304ea59b436f498ba1ca3f2c1609122931316942d09122930f438c88a82c11f91261601d9014916b16b445a49839f8e591488249818dca4d724bfd58b077125f62ce93b509be2496128892492f718142ce41e583ca07cc0bf492d925a0ee24b9d5df0a9d25ae4d489cd13825a544b74969981e1c2461a472181aa034c46e85b28def1e3c37b471d87461c7439048dd826a23724b3d3e912a125960e1957e8223)) (q (ReplayFast.packedGroup 6 0x9bc1368957024a005c00c861885530a1414590b0852b0a041458f4a829b113c5c58ac9183a308c9b08c0c823f111c26e82a90762047c1da82a8823f0aa42238131029a111c26c82b90552084408f928903964bc41d3829725160a520a6c44703ca0aa410892890b66054c93c814d0572047c0e58cd909aa49dc26c8d97052e29fc51b42b98552111c098811f0572111c26a84d90552084497883a7052a0cd414b92c505890a561f9829511ca27cc216899a8573111c2d984d9052e142208fc2a9038e0ae408f84470552079410892890b66054c97884d519b23764482829720de0b1208fc44703ca0aa410892890b66054c15c819d02c233648899109205a13542d2811f120a443a3b8c29725150ae614b82b88d0b240c4848feb1fe50ae615484470d0a1dc42b894732686092c26a8131073615241628b59066a0ae2216c42d14691dc622382a90ae2071c2d985088d0b07241544509889e1acc8f6911522121104207871086df2f044dc42c5854a28fa154c36f05521dc4223844f0026136428486230c3e186c54f8297049613541d48685088236041628d5e8d4b005c6614509852e1a92159c2b3011a0ac42c9801d0a11201e6c095ed1bdd1a9615483b3088e13643528771124d1a96154850d089e0dbc3b884470752201c1258dd70d49201ea3993428d4b353c4e8820f257a22543f58a351a3a26e21b7c29705521dc422386b306de188c26c844f1f92329ca71436f8552111c26c83b305521e74338864b0ee21a92154c44709b20dbc14b8447089e004c69b8aa5100e181c30e8621153e0f744cd88e51372142c3c5820f012e4d2c51a82a91ba1201e5528d37052e111c3b8844f0cb651cc9a183dd133626e426a850b012e154c7f68fb720123c746e885a505c2201a552c36f1b76111c3b88aa49a6f0dbc3b883f3058a1acc69b82d91be10dbe22384d9088e1dc4227836f052e36dc26a8d810aa630046f389a686df36e41b783f29be310747a74db98ee236e21b7c333066a0c6c1b74bc186ee0da45e04d4f84960f7404a89b8954b2a946a74def95b6025c5d34db797062fc429a92dc9367154c2a784991365244e10689128ee31dc416e821e8ee3111c3b8821f05ae111c2d9829707e636dc8f694732686374622784d909aa11046af4db787e6087c15d865b1b6d3696652836d19c11dc6227935900fa01fc3b887f085530aa490d4d4b98d60db46264ca984324bc2552c4d50aa52a7e372934293671c8c0469368888f112c22340238dde168c011493da2123f2420d911091f3352c54f480986d632a2205c4b908151d0e36292088d13113c00989ac888f36943cf844706be1b7438186890e8629546d289b3088d1d0e1af879f0dba1c0c344844f002626cc57e85b510ee16743a18de4888f3694227801313d626b422386210c3a3742223cda5052e2024227801313d626b44f8844f0026110422388f9127224f46cb8aa49013113c00989eb135a0a5c375911322123d5c8628031219241dc2db928b091a111c2fb88089bcf14bc7e94ddd887601b2552c2c501320dd45524dd79b020b126e8c447101131466288b3e9b9b2c2c689c36b173534266848aa0927b27c44ed893d0f1602646894dcba59231b2689ca851a2624f26e2cdc516712a961b48aa49b8f57b459c4dc586d631326e1cfcb058243926d2cda5052e35da6d7d03b204e0b047c94da59b4a36bc6ddc2bb0d66196c16c8db69b5f36bc6dcc4410d4b1acc14b844f0cb644247ab90c522263f2488585a500564a1c40382e1082202643524db7a21243148899077092e53626d7c2971b4a4a2c359865b1eae444c885823520ed2b165658ab315a25a545624da585e60a5c359844128e61dc42278da524365bb41f6923102c61c426d2c2d10f6a49b451e488ba5922b2a443c88b207e221c8224d9fa5922b6a5c3c08708111c466c48185159630cc5fc8c170f2614e4388408f83e2023a1b9cb9506e62e1a6cecadd06f22a826cbc27725160fca6c8d69517f936269648c349a9f353c6c4841b083a459a6c4cfe508323f826c0c099014257b455d46a597de2f8c5f58abf0d4a2f9a6bfc4a70aa535ee26084b92bb935569aa8b36947b35ec6aa8419147935ee8ab9167081a457a6bbd5ed148935965338c1c8d8308341018a9c885b185c21646a58f221a92358c6b10d8216726afc8e513720f744e9820f012e1f4695e87d110e6518c0628bf49ab32e2c5318c1c9aab454c209914e9aa70d0c05a4d4fa2ae454c20f8fdc926324c48844a4ba1be292a6a5c37506ee2aba69dc64d01b934de7ac827f218d04b609681228fff1ffc11c4ce9808641b24fcc01919d1092e4fc824a952b47ec5f64939952a24e269ac0a101322ae2697c40d226934a60928a169a47112c3154d19818e4efa689d4630fa2558a1eec3dd159d343679a8d079e923d6227fc4ff00d9329e050809915650bf632b80df05f92a7e54f8379159d0b1665382c5051609fc7dc4cfd83463cd2497c92f221133a600b819b0ac532ce7b18f3505863c4a030c03100c1329e7f18f1705063ed2651c62b222931d602696c6989f1d7ca444c29908e4952610c6392be1302e30a8f90980712942a946278b26189a2f4c5e9179523ee47d8404976318e431b8bb09803308c07b8c1c97ff1e543c48ce28e871d0c39c894a97cb02841634bcf8382) (ReplayFast.packedGroup 6 0x3102665d1bd22b1023e047836099872e9c5d486cd156931265258a370bd2357c53c83db0836212c7e68f132c8e3f5260dc09715ad2fee9648b38886b2fdc60d8c1f086a3052590cfcb03463e92408d2c919c10d1640883451e511b0610486c0958b316c62494db18bd0bc61789512951b0e1497845438dde150a370c58d0dc249aa53ec88323d1048e126810302451b56b23884a8b671dac2d94569951a2b1453e86d50ad129b6590837917f508de30c8347046e200c3e28065137326e47c14a3b855628ea491ca6d222e3f244e5869f124532867fa90091f5a335478e451fa992025c587429184ca0a421a6c5350a3d05b63cb83c9069a21040ec816c803f007c33a867721fd2ffe5ff913e9147097c4514bff9ebe420466a912897e715d43d244ff897612e427f4bc9a0f6302488c46e38f4a137c37184be9787448460490829763448481c914707de440a576cb170c0e143451449f993f209c2536cbf7183e2e2c564863903fe1b0a28fc51f19e10f5670d8c091b790f161ea83c520f128ee12f8026946b19dc7e34a3395da536c57b4a2d84e2416a2b4cbf3151a36445c2429f853e15a2513d0e5181241c2495cf771e923d02333c78f0ccd248e5ca8097159d1f6e2b88e5a80ab015426c832b00aa11341d982d900aa1f6c82d829307620ca426b84c5099e272c665882b8ae24b123edc7db0766377c16e8055105609c400b843f0ae2240e6d68e5a905701543ed832907620ecc16982dd05b20aec30383672606133c2b892c51986332c2f48d5f1e92106c7d247db85ba0b6402a82bb0c0e20ac267843f0ae20ec413b836706524b143ed8a6d06fe28ea415c27705a60b7416c8055057609749818329098a15c42bb92c50fb64e9422fcdad1056117a440c05f1b7520b688e9125090a447a386d245090e4a7a02ac2d300a91a763bb91848ac315847a045e9a0f244841448f588aff30d428bcc3b29be2cba1b1c24d02061634a56836287ab2f0c683412d849a040c096405585ba01521e2c87f1e6903965e485170bd1015616c83d507660ec41d28055292e0ca41958607162e0d9c0728759078a20fc45d92c51b6d158685194f52161039658b83670afd03265138b7a80ab0ecc1d283b107aa0154194832b09a6110c26094c32aaa039458b860706ce1584149837f049a09d406480170ebe36b49648b171a821bb49c84561a592181c34e8d4120b61584138875f002e28a46d686ed8a1a396a072c60706ce4cac318888081934b2441692c9162e1e5cadb8841107a20fc421887d1176230433080c9145a289c38680e51979032628684ad08aa0324a0486ed16b603960728ca08ddb1c24a3f86ed1449220658b857e8d3b30d42858a328aff240c2b0d2c924a21e347a6883f17ae32ec45d95d687ab015416c935f01a607dc0be905f252e15fcad0838112ae378c0bd80e305760d9c82d832b07660ec426a8dad07aa525c676841511022a7c401869d146a21447c58f770ac23cb23bbd17128fa3dda02ac32b07660ec402a949705b20ca43038367258a4ef44958bff176228dc1c4829307160dfc10e824d12463b8c3bb8b45190e536c6394bb1a58a29446af4a17a0b6171c50b4b8f968e017c5fc405586560b6402a410d895a396c0868ddc80ab0ec426a821d074a0ca418a83b305761ddc6ef84d5043a134c79284810c0e0d9c6f3824d0206375c24c854f09c2015413b837f044209d41e984f9008e1dec72b87db00ea233460487fb21ca4534af7407580ea41e23edcfa518123f2a02ac50d049a040c6ef821d0c0e09c402a8563171e06046e886310fb6299c5d88bd68fb72c5c6f88a8d1a6e37ec5d887da9bf7025cb594df18f3257c48bd87da9baf375c2564de7a0b60a4c49b80f71519375e10e824d0206379c1bf8dd70441379e1268103043a09c42b18dd7821a396a6e8c43d08a536ee7938f591eaa141c7b24311ad720c426dcc293070e08826dbca5114ce338c3868cb49b03308c60e8ac91d622e2a6b2c66323d1357e840913f05123d7a6a7c89d26bd21560438dac8623215417a81f10622198a3bbce0f0eed35064818c970c7233d269bcb7b16f22d1c5bb87871dc62aaa39ec73d00e1347608383c2951b2a345c849cf93ca273a546cacb18622fe45468c3297eb1b447594bb19b821b0a4efcd411cf511de23b927713be53720ddc6390c6e2fd20d7c1bb035e01b239ec1250cb11a3e39e868f2ccd28ee04b8aa915f22bb451d8ae2868b0d1481044e989d2219234ec69d0b62169c8c64a6d979a2c4c5d882070d8528d66b9947d21b1240e96489028c3328d430c8a6c99db10541a38f03047a169c0e84ccb983e2e2c7318ac89987339c9a78cca96370ba480c4aa5aaee4ffa54fc5310a5e2e5a536d099214128d685a90ad213527468d89185091246a24dccefd1eea12147bd45e9979217a24cdc5d90cc924268c290090822467a28bc5170a622f4a282c1930a09240e3618cf4911329b41c7419f94a2067a42ec00d10b91df660e96651ac91b8e3b987790dc51b5631c969c821b043485b4619891e120c85745ff812e039a03ac411006e01d485440c99962032467645b38ee61de43be86e28a130ddc58d445b82ba1b9c26084ff0b91111e2ff9230885b222493c42c5979e154a09cc0b9027206dc36a41b3837e06cc22d42b984de049438c824d0206))) (q (q (ReplayFast.packedGroup 6 0x67403a8c4706ce0cac1da831503be4b146dd81c11801077e03a8cd9033a181c24084c1095a11fc99d87051b76070444589a713e6287c68c8c168383357c2f4840d036b41f42af913282fb16d41284137812a2c82042c08500ea04dc1b3817d09b213540bd832724061d3c96293bd102228dc6af85e90bb2106c7ea417d80ea0214127813724061cfc0be843f099e069e262819b88ee277c72d417da4060ca43a792c5064e3cbc1d483b5071e0ef4229821d085631240be88210872396a0bec38f077a0d540864085826e0d9c03a80130f3a112c336861b0c3e0c9c3a787530e7e252c1c782cf02fa05ec1da83a9010a27a4962905b1ab102161df8949010a0e740fa413780ea04dc3154197a05e43ecafc9078829b068c5379014826f0c9c03a844b088219bc3368137029a526c72d414d9bca0d9c72d83ed1b5a1c4400b8a2c826f01d41958de506ce0ca418a8045026e0efca4d8945074e06d40e0808525de158c0a6806c826f14346f28197033a0e9c0da81c1272a285c388909f13e60fb404c89bb057a04dc3bd419793660ee20a6c2730f76198c038868f0b8104de2838fc68257367c50594e31bf6220203ac3b3004b00949f88075025504d6210873c8257009416c8055053101d601282d900ea0a62064c5570ab6157466640758cda19bc18a8329004a0b7416982d900260a4c022824d020601d49828d6504c207ac0f888a511d101d601282d905260934081832b1e5e0e241d8844b043a19b4337844106fe0ca41b383a50c3a188432d827705ba0b4c15d8607002603244748275044219cc1748363002e00640cd84df080e1a2c240850d00ea47145138bc907a608942f7890e81930a4c13b858d024a1c940648553145e44fc9628bc91ebe08d484040c98e0a04fc376807594524b2406440258766009426e83b1074a009403a82d923b204ac169860709b204d2012c3b1004a0ecc03a82d923b2053437584d309ae04dc6c0414d876604ac0a684cf1ba5009601284d700ea0b648ec83b309a636043758137a92e0aec54f8bfe804b04dc1de83b300ea0b648ec812b05ba0aec0a68571087e15dc26784c514ca069c2c1819714964b1454f90192286341c012419794ca181c49181df101e2154203949b120a065ca0c41a7a94a396a0a6c3a5076604ac1698607026904de1d283b300ea0b648ec812b05ba0b4c30388ed026a15c421f8577099e1314491845f03bd04d622993030ad104ae1d880750256188409a83370c46079425584d509ba1b1a09ac44b088219b4337807505b247640958337063e1a5c1d2862305ba0b4c30380131806011408f824d0de623a409285cf0e0a497409a808f04d20fb427d813709a6053454f9244826f2c5c49b8ac30e224bdc5224135962e04d426989d1111904d656188ed222104ae0d382a9026a0b4c095866d1aca19bc26c8623026e154c03a861d0c42004c18e898102c20b7416c82bb23b2047c1a7824d04da040c0238a19046d0aa616c8075034e0e9431184d923b2135454041a7802601d415481a700ea0b648ec861d0c46188430380130cde19b422589370a162c5c6bf911111da29144a5870525ed069e16c807523b2188c00980750552112c49b850b162e19b433782d906760e9416e8607023e2a0469881a711d20494382925d25ee04fc5228aed03bd01d618883b100e90c46311805480eb0cac03a832909b20b6426a949708dd01d603a832b06520ec402a83110c460b64225846fa58a0d3e5288d5f18010c46311844b0aa501d616e82d90652011402a862105a6004c269838f00ea0c449828d3b04d20d440f588e908e2044203ac32b06520ec41d280550c46004c1c783bd00ea12b4267821d0e36163423789f9069d1c6e03a838f00aa19bc02a80130c4221dc1958329095a0e9430e862305ba252c39284fb1cb501d600980550c4218741c786e506560c541d8862300ea1634267871a80eb143402a83b10c46112c2a7849906560ca402a862108960e3c18a83b10c3a188c1b382dd05b20aec303866f09c2004c43b848112961c1409f8a2900ea24da514cb1714512bee092827495ab1b7404749d192722b544808a30911b154c517911084d709ac44645d18a1617445cb434d869a2f545ed851d17a50f0e12681030cde19b44e883c29503154c962814c80f344fc8409143227240dc2d18078945f28bc5284a3394662bea52ac411232128ce5198aa892e750245f0852b19ed17462958c3480eb17a47a480751f490d3e310861d0dca133c337866d069e174452a871b12490d3e1de866f0cda0d3a38dc54f12e61c6a50cc4cb16352746132822e938f44e424491428553188430e88f301390a1e1548f87050e3d024d2c7c50012019230cca811ba500960128618931f14442948cdc804b26e44e88cd522e200948cb46bd8c361af2341c3790d05150e1408542869b14ac1a6467d8c4619f2347c5f50d1d17f64c789a48b23164450c42f18bfa0bc242cc013089e271a005c3bd00151ebe11587ae8edb08ac3b6476784561d9a0d2cd9303491ee61e788588e831cfc3a046bd84561af211ac289046908be11787b889df297c27740078b5e001a3f0c3cf0fc123967ad88e48cfb113c33e4d378c6618d44504d078dde2742678d11f206e141c8804c818c6e3202360c6c10add0dce1b98b0899db4b246344ce1a592) (ReplayFast.packedGroup 6 0x88c4a88217068650bc22184cb09b2007c07784d502c20e041a282f904e602243da858b056e06642a580e5206644fc84091011abe062c7744345865a0d9c82d8a3703d2062c2a584f506560d120c5d2c5031649120f4c52313a9007e12b83890532010410b8297049a040c4af817501de132c26c8277066a010405d80830102085c126810312be07a426a816106361a3c5d88e5d0a0216342de890507ae41bc2a580e52222450c377801e84af1364227821701e60354069929704ae05fc46e85970b1210bc314839a84af095c10b80f301b2035c06a80d306ce1ec4a138d99064e416c11b94e28f6305ec2278257042e03cc06b80d509aa478c13683270efb0d9c82d94e3146e436c195920325891cf639e85270a4a2eb212bc21701e60354069929704ae0e244ca473d98da14cc5d3471b996232942998bbe8e233e24859919505ce46ba379cd8f1d091bb604584068a03093408192f1251208820a6c14d14250a1e14389dc8813140420443a1920a55844ad4295852a3e1c13f90dc862757b462d40898112041c1d083128dab173403840619a1a018468689ef20f11b1eb0986c7231a16a48c546c78b42168c8c746ab9ca624c2347c77502ca25fa030c0610062340a2b9cf3d1e8913e62b987a4880b13e4202468b8452353a339c6d511dd198e149822b1a9d18867f78f9d20220fbc7ed461d8b5e1ec227ec4fd1fde403c20c900889fb13f48c5841b235d13f620f841d23090c1e04584fd060d17be2d8921289c722d427145e5982e4d3c61845c1a01246bc20b919e8b6721ec94b4599a59211c22b4c61717c9158e49689b5245511ce31c847289f7020c94b44bf94f6291c4fa86a707b6212c429881f100a3c047e3910511a241d2255d12322924414283903a892f448c0d1908488e330c43088c3486c72b343088ad083eb450454d911e8257135403c83630896134c1938f2f06520c542208481025609dc0fa8311033a02e411b41f5864e0a4c126837f00260c542dd81f506ce282c9648c6b0b323132237c9450f6a0792095c01300f20c5419385bb03ea0d8c22584d30982110409541f5a42e1e743aa88d90ce104ae1938f2f06520c54240812b046e02e4936819d03ea0c446dd85e908323ccc8a2423794d2436a095c329064e12041b3812b24da12b42378a0b08aa08dc02f8d0c82570d9c1948315025511be5058beb08bf537c5f74403841a1f421e9c8570fb10e76831841d1f390d8e15d865b09020d8c13b823f07390d8e26984d50576196c2408363064e0e767978bc302fa2f2468f88b11166214440288ef1a8a41e21b1c2bb09020c9c18a8329071e139c2f4833d1e92420c79a9075202a2a3c477434f9ef23dcc20b8f18865b125c83c85a722410c5e8e3908285ef420c0d19120834f44940d19086826f11dc4ef410d904e21fa042ca6b049e36d4374882080f30cac08682f700f20ed40428075049e10fc05c87530e7e069a042c327010a0e241c5832905ee0ed4086831506fe0d9c03a80b90ea609dc03a8f2f05260934962831103be04dc519410d810a0e2417b807907160ed419483a9064e0dfc03a84cf043a1d4c260873f0e920a4c1268103024a02e412784530dd2503c03895ab02190bde03c81c0857b280459c4079810a0e2c03c423795b22b7455083df15b501e604280790c3e186c0098389046e0c9c149824d020619b422584df0b66208211bc08500f21e741938293049a040c33687530e7e0494194892514b901e63378078844b0bdc88f417d99fa3d6203cc32900f10536a8a852f18d901e6112866d00ea348c042844106fe0e241938293049a040c0a6817d1bca0dfc15e824d0712137c13b8367258a20441548a330f26396c11b80b90ee612e40ce933b00f2263c671851d19b508de126810300e237941bf82bd1cb608cc13a8e5d28264c1405f9388829b093408180751bca110433682bd1a46137c66c82771bb21524a4b8cfb046e48740ce842100e21a3c83784bf055228cc0f081f10132088468e9305029a368c7e542378ee608da15ed49b0bee52f420342a9958a2cda112c08500ea110469184c1065219b466c8de504ee0dfc3748225064e0a4c1268103084201c43b384ad057a3cbc240831505520674188c14d20f240bc6fc90fa829b068c0a6908685ef068c84042bd89f6100a154c0b91cb508966f28cd906fe1ba4240866d094a0af4154407b87a6068c79a9083202a41ec83e907f20e200c4477804d01f6089403d42bd8b6e0c5c2ed83e31c26179470d8e391b0a390c71082270cee1f82154c293049a040c21080712c96251429f83a70e4908de6bd9496810b021437f823684a3123c241913c846f021412882370c0e0d9c26984d70df60c9c3a98329258a28dc9de85c7104218c40934251838208de33680850dd608dc39382510206386c7218d171c72388435582831a0236141968dbc84a3004c30d861f11e6208211bc0850706112c3cf86eb00ea134c37d82370206386c7218d171c7238841418d01180236f424a832d1b0908de6f2866d00e208dca769413260a251c17b4237884218b42db866d00e237941b3826f20b61df41948a1081c301f40704235a5922bda0cbc197224907d6678914283cb26d42a741c180ea18aa042c075010a02e44128075010a02e4225844124da07020efd2c918b5070694581c31d2a)) (q (ReplayFast.packedGroup 6 0x416c2cc817f892e056622c912282230d4c36a40dd81aa2442053c01f136a07941a68d5f057e1c2a022c0a7008a0e9412c80ad9dba0e6a022c0a702ae007c1c783b3074a0c54193844f14be58dcaf3825920be4a5c3d282ad008a16ec372836502b2283408880dc814f055c00f838f07660e9419382bb06ce113c04880ad014e05fc27c844d0886154c2408a4f20b617a41a98f49151634340da840f210905fe048815706ce007c226817f149e28bc6af417f8886113407880ef0122055c1b3801f090212b4260810902fe293c4a885e9060e062e7a4920c82ff113c1a8881b20b6119a0bec06324e618320bbcfd9083a44920abc3290069053e0be8827021a26f20a4d2c5062104d60978ced1dae3382094d2c51e5e0232067c129210900d601a844f02ae0c9c14980cf0c561d2439f814906a6110c09a4149806a033c2278327052605dc00b814902ae480c22189028293033c01a844f02ae0c9c315814f0525033e01a844f02ae18ac3a4824f0292417c06b8f05064e0a4c130870f29d2480c226838b0752296c0b286e9265649bc15b931b003a130407283fd019d052601a844f02ae05243154177ab1e09d42e78b2482af00d42278054829f1d241bf83b5285e26320a4c3a902ca596c995412fabda2e9a093cce119da18e46e58611024d01ee00f844f286900d6226832709c601ec1c5803501e203bc13b801f089e038c221808d09024b1483784df0392073c237816509fd023617b817d26da068c173911880f7113401a80f101de0c9c149822b00f6097c43d8109020e0b44046932b0ef21a542dd888280f70c9c01a838b06fe0b441d983a5089e1e9422180af057603c4077829304ee038c797807b008e04bc24083c4825f038c2a98a2f031501ee05782bb0456038c43d82750dbe042492e8447032a0f5c240817d034e2f2403d804d0bde41e2094cf6305ce44b2046c77508464caa01ac277064e0a4c1c5803504c2383c10d808d0886035c782831520be08ac00f844f0b7604a41dc87a508de1c7415782ef073e25f2094c3a902ca4cac937823701c607bc1fa88e11f6217bc8eb804d1fce45b420b9172811b00d4193829304b2383c10d929720be007c046411185d20442046c2ad04c20e2c11580450b7628ec2ce8475022100d62268035064e0a4c18a838b06fe3c9482f8277089e038c09483a707521e9404690db150e257436f8125002e0ad4656859300e21ba49b1854f069a420438882c31fa5023622787a520be038c221812f12ba02342e686df024a01c40238017056a164c37484af26c6153c1a685c10ac218247af412fa0be1c8c0f28563069a4682094d29720be08ac00f844f0252084c4aa83b50442073c2c0858b0b1a254c39288f509e61b8a094c4431a56436c126801f089e0ee41cd89270e8204a41548b590a9504a60e7853d2c9e1b7a01ac32705260c541bf905f05760ec412c83b3074a3b7401a821b01e60884069858b1a4900d613b80e31e5e23c40f783f511c23ec42a9854f0932475c01a9213090213843fd804d10de452c764916e80ff12ec4824061895a00446da862b049e18a44c888210bee12e4af440438b5216848a3401f803e018402181c303ed018602181f3003e49e40308091064e088a030c1f70087137400f8043038604a4021c44d042e0184021801f09aa113c0bf93710156029405781570392172c1168597045201fc8ec86292cc20afa030c17b00c104a6221801f042e071c0f6406180c203bc00f817712d5033e6af924504490186193801f0996113402184d5042e113c782905f01ae25540e795650762255c030877c80870e2400f8e470532229c0218129019e05240a78a14819f007c094812f019e259c0a4c68b0cc5033e00f844f015e24746a7406181a60ad4178858b0b261ba4067401f80c2040c12684d9003e0aec071819f04ae0a5c0fb890b05ae040c0a48dbd07aa35cc0f48d3c84af018400f817b03ee024416b822283df288c1a7406183de007c16e82d700c2095c26c84d523b20a941d9801e83df018400f83b303dd0a962a9844f01c6269c28587112bda11c20f7c217089e03ccb0b8720839f1d2c3d2419f803e136426a846080c3110c227801f00aa05dc1b3825709ba136415d84d501c60c9c1c083b30aa60a8404880ef12a20b440c0806105ea093417c8047033e062c5e889730e36294424787930da2073a0cfc5530bd207bc54f873480c3007c26c825706ce113c02a8443064e0e0426a83b30aa60a84168817712a203bc26e8bf3065605ec26582bb00c20be4962819e854322fc16f4295a5461bda12bd5a1003d07be34e909a83a324247fe81d083db03cc49388551cb5022e21c808b081207ba0cfc19f146d018679781ed03d6135410b8161089e038c0238019074213dc030418b9ebe44fc3049080811311ec19d407f845608a41f989a0803f137412b80ef003e0d0c92185850b061604020808909aa085c0c5890b09b2132c2218905017648c44cc807f02a24f5c1eb854b0d663d6c14a82a50a4e2f020c5c25701de007c1a192430b0a160c020808909aa085c26c84cb08860a8405d923124ee01fc1eb859b0a9603940c591108687135412b8089003e476410b80e309b250bcaf0834303160ef40a887ca8687444c7ab907705ce442a0c5ca3f11ca4ae41b74089864e095c0bb817b0122) (q (ReplayFast.packedGroup 6 0x1ff445688030f8a169c22e8063259a062c3c7863a87eb01343d5948e87ab113c03c82990f3a186c22780130c3e01e4199866d052e093408187530e7e249453843d19b0a122c71643c5a3fe08bc87943bd968e2dec5ad88bd16710eee20c8d2e87431604122827086b74444886840d22110d661ac8ccb22d10d661ac91610912454a1acd1bd090a45421a0c1c305470b5c05c4195894e55ca0c3c379172904f609e83331b7904f60c381c3027a007c05c413d8462171c59183291c360a8c40188510ff6207c0e18337007e04f45304187838608c40c38b231c360cdc01f82bb0b8e1b2c3fd881f09b2302409ec103090256cc09e83290de603d40ca910706823bc20cac03d020612240ca8e54830f386c0c383bb06b2007c2728e3d081e389a1acc187038a129c6bf83b32afd061e70d8e330832103471e81871c4d0d4e0e184cc859f42047e982c3228107ce288851d1869053e6048f37211a31d484a4107820e3cdc848908b2c4241aa083d61518123db46b990ce80c3018401a8753089e07dc04285b70c5217dc72d4061820e134c26787530886181c2278129029e242c2db833300c241b20a7c60723b204a600f844f2bda29142f2410789a61d4c01a81f3003e0e3c1de832701c60ca452d8107025102160ab8298806b02443a980e3010a0ca41938223006a0b3c52d83530253416c0944085890202146cb80e3052e4a2c797814e810b1304126810309a61d2416e8481089e03bc07883a10c520214210835906b625ac4a8895f27d2010419d43a181c6167c2db91d90119041e00f8353071d009e115810706ae1a34013416f8a4605ba1cfc37506ee2d7a1c0c5352c490dbe18786e086cb1d34252876f19b237942f98dd906a316d40bc8468836708cc0d980b882f317d43894175803e05e40ba8d52869f1254287434581c60aec43d804724250d0e24e9018862316c4017828504750c1e03a881685f31b7453942ab8452092412382ab0bda283217ad4a10ea624ea178c44f00e904d609a8054856b13c46c542afa28a3d8c339912c8553114c0b1840684f71a6c074418b809609ec0c542a58b5a1ffa130c01300220064623860284af08fc476425180fe01b210dc82d04a2271a0f9c1f702ad03fe07f895083db1e0c3aa41e98b6252ac11d40fb81f600b42e187a910de34dc45087ed121a0fdc5ba843283cb14c42958c5a80b7016c3dc412b889e04aa03bc1e500ee0ea4b2d41e5808216dc0f28e5d0c56113c05b41e58c9a553a03bc0410b6e5b2c62395751ac9013e03b8ba7009e1364585412f913e211c27640778ace04ba034c6111335013e02781e91755013e0f2804f175201a45d68077174e08242f081850c72344ca988b9883cb013c5d48077174e01a45d6878b04122e0c0e78845113624620ecc1d92839013e0f48bab03ca07b40f48bab00ee2e9c0348bad04121e7c1b3804f0d921d743b187030d2e1afc5d0873d1202181c2278ab500ee2e9c0348bad0f16110405c8c03173e286ca02404f8882051403b8ba700d22eb43c582090ade225c43e84b508aa07a45d588930f3e113c55a8557009e2e7c06384d31742154c22b8ba528d22e74a3f87b30c8606045cc83d729364b42034c077174e05840349393113e211c5028b8303e62ea466188851b9a250c5d541f380ee2e9c0f48bab292219fa0f4c07703d101a603b8ba7089e2ea43ca82090ade227c42381f300d22eaa0f9c16103da250c6e641ed80ee4b245d341e589922e8a0e7c375079102ce10386cf06f23aca03bc4c5174602cc0e7406f86f213a2027c06f009e13745d5404f80de079400f84d9174e2e7c55a80c7041a01dc02780e880df2c2c03781ed089a2ad20f6cb0b03ca2e7c0f98ba903da18c4063820506f2221410bc6c3108a1f4c43593a901d107ce585844b00dd07b65d584dd17562c2c26b806f974e07a40378baa83d3537c5d341e5887e04ba0e7c4d7175502ce4e484cf1741013e3c88631280a013ca6f8b0a809f13545d09503112648ec10686310ef2148c20b8cd71752013c964836d0c9a2e0c5cd8b9927da384203bc62f1132540a037c97700de2ea432386490166073a037c6eb041218c40378ab50bc205945d6406f84121e54318897912ea4ddcaf888931132227c91d862f118219a40f2806f1732195c43c8b9e80df16841048557018a49c492d887301d6012c2e285eb005601bc2ef88ab23aa1e9c03b941b028e1fca0f2c8990c5e017c9cc924f1732195c5cf41cf8ef2524404e41b58bee58ca0cfc19f0f2a53da0cfcc310f1e30ca0cac33f116d062e01794cc826b113c03c4127a2063d54144907481e710447ae40cf9f4a3c4c1448fd4814f4a5c07980d707a101166058a9480530114014815704260c9c1da83a7003e0e3c0538367089e3c1482f929701ae072c1e896ab0ae2049a053c0ab01de02944b583511036416c00189a9139a216445e89a0808b0ec4014c44d02ae007c1938f2f062a038c014905b111212040464029889a055c00f80a7071e0cf41d481650e4e0c54193804506ce0d441a988f7258a3cbc07181290bd2139c6af80cf24de062c25f80f112be00a40b9884f11721aa433b90752206157c7aa40cf81c64cac09a8c530832033a09ac44f083204d2088cbeb08be2c7a053c44d064e011422787a502ae0d9c00f838f0772029c1cf84430222) (ReplayFast.packedGroup 6 0xe5c58945fb83be0dd453345e5803e17ec2278cdf16d60dd452883a50bc9077e2f981df17ee17f42268c1c8bfb035c9e38b8b089e307c1d98c230c225a541d28c0c8be7077c2f9844d183a007c5938207089e307c3cb9331265d17ce00f85f30bfa113430a860308861802301c3752bda2daa300c5fb0f2e56dc36188450c6e226c2b78cc68bfb1134227801f16da0dd49de45fb841e081c5b545f383be2fa4226844f18ba1e5c00f8b37039e211444d939318b5077e0ef85ed865625322f3c3671299077e2f385d7000617cc00f844f089a110c58b81df2a6e17b20efc1df2592337c4638cc68be7035c00f844f04260e9c22684431e0a055c05280ab29f2097412f8a15032204240e484b1076a18ac51e85edabda17b22f7c91f0145179e1d985d7089a179a2f6ca4116d5179e9f883b1003e0e94a9b844f03ee237c0fb8b1714a217963cb95b7108a20fc44d88bb0ada338cae88cb48baf175caf684d7190d175e00f8b4519160de422683dfa592321a13cc0710e2e160207dc209028a1b3c3c794d7096e4b8444b8893009a235443181450d9e082425b83df0f1e50f4a78827925c219d42eb802d01f61efa2efc32b02ad1736175923d05c5128e3f6804d0945172e1c583aa8b8f35140178d148b8b40f437790388317305460f962b1591012e025818a879b012c1e641438096050a0dfc04b037d009e0258026810b012c0424175809605d20d9c04b03650d96025836486a3012c1a842a980960aa20abc04b02ad029e02580a68053012c014407f809601fa2e0c04b135516fe025861889ff012c27f42c580960b120d7c04b035d0efe02583be87f7012c1fd45bd80961dfa2ddc04b1a5116c6025895a8b4f012c5e745a1809624122cec04b12d5166e02588908b33012c2fd458180962da22b1c04b160115860258a5a8a9f012c47b45438096249228ec04b12a1144602587f08a1f012c49a450b8096255a27cc04b0d7913a6025874689cb012c3b340a38096028a1f1c04b07c50146025805088d3012c2344421809610821f0c04b07c10ba602582e88443012c11041538096054a0f3c04b03cd0426025810882c7012c0b144e180964802038c04b00e101b6025806c8997012c483425180960942040c2d109ba02042658e67056d132e00f83a7017112fe2b89140842f082c31b80c7042e19e225ac4d7119511f6441932a84d7173c13544759ec605a481d40ff809603fa237c04b06a202721e8c00f003a0f42233c83127f11186025880c88b7012c10886b487a3228c47f4393a68a4e5a09ec2970dfe04f219fc4cb08f50ce682d833f06720a2c13f90ca867f416c7a38f6105020ce619386b284b72e4c04a8bec844734d460d804e8093451c81c90eb2206012489040239ec645148a4913b004640ea0fbc1f706f20db45a841f790122dba09ec04b02ae0a5a081c04b0e9a1862031c683169e2d9a025c1031c3638e40fb8e150502012c5918d5b0446384c09e8d8507260cd4721404b8096096c721833900c6361212dc04b1c3600dc0fb8e151c72169408187e90a86384c45894a7064221441e883da80c7012c0fb8e151c72386c08183350636390c1c98e128097386c01b80911c72040c0fb8e15050236f42fe8cc50ffa22b40fb8e151c3638e42d281031a2e150c025867b00c507de70d832704b607dc03c8a3884b7024422d42238206171470d8b2313c236f4111803d118604f43fd8d791ac2475419f825a872712541c9445b827a088a22bc0f902390f362da887708d10b8e3cb8a08844f1bbc145860c82cf113c00f8b2a809312541e68677005a03e4113850707de0d3c4f3845702ce212c3c3881f00923c04783818308b501ce2d48677005a115c1a789e70e561ca44258073109907767bd841d1e4612040ee8f28859b0104166944e83bb3534207818b1f01050e24c818a80e7141c1f781fd103e3c1c0c18f010cee03e4113849500760f340a183990bd62284024845b0b7e499a024c04900e61e9a0a1c6d1028603e4113803b079a20d441b8833105223540ee88a90f5a52745ba85bf0cba179c171864488bf19dc925445d806600b401d8f1888b758bc46d949c88af18740b9417d809a05f2175c63905d5096e45b800904b5111e2b881c90815105e2d6887510de20144648417047902ee04081c905a202ea211c0390ca252344d2880281ff03fca9a44178c2e54e2205c751180504060b4811c81ff040407f8df2837f06fc03f877e80f701ec00f844f286d0ebe3f383ae839f081c0e74139827a04e2204c523131d01de16d807685eb0b7417a40dd889e03721fec2730b1a08ac2c08a7d04d90fee6dc8298811f552c04743bf8816256a159c6010565069607781a4804b348c2268024876f1ae49a843af8dba12ca180c52d281a5a5441c88950c0e0a6c3f596bb05bd0bbe03c867085ab0e2c4f542d3994e013c04b8abe81bb11342fc941701ba0b5416982ef0886528c3a98e5a85ab505c1fd82d281bb505c16983af06020b5407880dd14d60fec16a8077077e021406b82ef04e6596c38c894101e2007c01a84df0e92116a169d41705a60ea49ca43afa82e0edc1fe83af27290ff6a0b83fd075e596a1fec2131c1d0fde2f9865881d703ac3ea881884f708349ba827a831752d427885932c9a11f4728810880c70a0c2e2804b005e33143fd91d504b6))))) (q (q (q (ReplayFast.packedGroup 6 0x32415d8037082e06d40e240c98326007c2218143082638746ae855d0aae03245e38b652ada106c08d8da88327050c6ae85571bde01d40e241438286071401b874f085e064a0a1c193006e050c3a6842e8287064c2098e1d1aba00dc2ac855b0aae110c22081d319d610740a18db30872076c2a3873b0e8a336c03884b91dd9076e2ab85590ab633ac260854883a7064c22084430286150429f8193088214346ae8e1d09e210742098e1d006e1a5c3b287610eb6155c6d98ec51dda014c66f8ce30cc2495c3974193882638746ae855d0ab2155c6678469083a064c278853f0a82331c0e98eed1b65074e6ae81d3006d064e2ae85570ab2333c0c984131aba07144aa81db08a511a62ac85570aba333c70e8d5d006e104420e84171db214fc0ed8102885f110c22081c0882f38746ae841108363b420a1ce1d1aba00dc208841d08363b640a18ed088270cdc01b43538bf606d20e9c5f703b656e20e2ce1d1aba107420d8efa82871d340e041238a76064c10a81ca81fb52dc1f28d4281371a0407e846a80ab15c4343874d0b7e3764507866d08d1014e2c78ece806f00dc02a8e450136071420b814303a6358c7538e9b092612146ca8e970682372402987fb06220ca473440538f52014c2098e9080a7041401f90ab099a048c74580531be9074e0a18417038a026c01b8e45091e18046b783411bc2074c3fd87a907ca3aea0e9c311065239f20a1c1c5013601540a181d3085e128420c8353081a3b62250c09b0286074c0e2842f00aa141477d442f8136050c20b8e45085e01542508da88287071404d803700aa39142ac85571ac63a9c74d872d08263a4404185770ff6223c29b819d099a02d405c8d9500820aec0a145778f52105c1f28e8a8a0b103c1a98ed0894310646d941c58136071404d8e1d003e00dc72284a10a0a123c24486011ade3b8401f81c3203d14160188e4508323aec1f2920502e5128602a8e3e885f10bc25084191d75128602a8ec4885f0f94902834e882f026c0e2c055038a349a0e9c03700aa35d420c8d6e838b34fc20c8d48828723346e4409b9c3a026c0a181b9807e0714253817501fd050e04d8e4503a64bf420b8e4503a64bf42b8842f0372050c6d341b9892a0d3c0dc8505109510be72281d300aa128424a842e8a0b1ea41f28d38894336cc2078da0885f015472286031f0a3bfa20bc57100aa39146cd8eb51d8a12540dc840f1d5d074e018803b1a15026e01b8d630136354401b803b1c8a12546b386031ae106e62ac8557093213c466d409b806e01546ba83331aae026c6b685710372103c6b541b9894213c49e0409b807a00dc02a8d751c8a122420b955280a715742ad8052806f38740dc8e450b5e00dc02a855b083a3b146a486030136125474183291b6506e602a841d1dfd0156722850500aa18740dc81d3006e10440ed92fd1d9a17dc3148ee70b6e376c75a8d39296e0a243d4863e83a735b497e80311a0906e62828d5d1c8a015430e85af0aba15642ab863b0bee076c127841b03a61134221842f199e03243e7846d18aa13c40508cc704a22f1c0dc860083a7093c2ad80790aee10fc0e984f11dea3aec69f809b1cf915de2298855099e13142bb85a083b715742ab844f03b61104225809915e518ee30e84111c511876722855d0ab6155c7508e8b1a4e168c04d8e6900f2055c2268443064e305c1448dc88c3319b46da457d8b5e05cc931884d0afa476a306c66d0cde0efa02ac05500e9180e0b9858fa40a52da02ace45089e0b646df80551c3a385c8ec8e3b0dde3404711450585ba141474a84430b1d141670e858f1c8a1414315801f0aba15642ab844d088600d46678cc721fa1254abf8d868c03123c24a8da88b1f205c282c44f00ea112c722844f017215742ac85572942070c71a8d870926110474a80c9199e331c236850483b715742ab844f0896110403a8c5483a71d942ac81d303b61d6c2ab8c6715fe163c67743e58aba156c1f245fda656021413745fb888601d22ddd5ed2889134687a82c1231507be0f7828b0bc912fe25f84d1015602948958229103603bc2ce44d1897e09dc1098367252e417c78280d72256265c18d876b0ee616ec1ae44bf803e09dc1d889f10be6185425f95ed16a512fe00f88ed089e13441da89d9127218ac29784be8be7007c227837506d22d522f2cf8523491406845841d21250f7e280811e86db082c985436b8f4619c2148c29119121e5c1ef85f3168a0dac63985d715c608141b68943191a17ec61f84ed0c26179441f8f4d0d2e313a2fdc36d0be62d141ef836b18e6250c646829119121e5c2eb8ae3074a31dc2768709107e22ec2f286970c221cc22f2c36d07be17cc5a2836b18e61b741b385d715c61c0c3d085e485230db41ef85f3168a0dac63986dd06ea2fdc1b38003013a0b5435785fb187e1a4411f829111d117ee1b685f3168a0f7c1b58c7306ea2fdc4a18c8d0f1a1e7c00182d503f21c141b386dd013a1a5c2eb8ae309da20fc45d86170e610f7e1b684d707bd17ce26e836d8be60db42258c8686db4b24645836d06f22d121b6cc8b09b2321c1b68c732aca17ea2f9cc8b0be60de41b68b4518e61364ab28c870bf70e5c5d945f38bae322457186cd190e085c21f8c7e8bcb075464345d78bae17cc1d981df8be6077c06b93c7089a1794528801f0bf6) (ReplayFast.packedGroup 6 0x54dc227819d29260a5c14c82650486091419990ab0b8a25ec18781c9258a36ec0b4800506061bbc892402d813a001c00d80a9074e54dc19e844f033a181c9ca814101fa451c37880330122070c2e2836705323d94118831b02d200b41649107102a03e4421811d0fae207c182829d262a2a8a019c09d01fa001c00d80a9074e54dc9ca8277033a56ec4e2833306361714883803301f23d940b4811d0fb21f04687912e81fb006c054809d074e54dc9ca8007067a067437780fd2b760c5c199831b0b8a440c01980f91e02208c7b087dd020103f600386ef013a0d9c054833d003606740e181c90b8a44fc24982991ec20c6c016845f2205036e8a486ef2289001e00d83670532006c0548037013a0674199831b08960d9c8ff9537067a113c06d84df1b7612040b4903d205e001c81540db96f22abc5a5879901323b52054c44b006e234c22080370be21e6422794c910d2018a04ec5e7003500de1da809d006e164c2c2862d089e01d404e4037813a113c03a8037013a0ed46f2403789a60274227801311d20d9c336846f0ee6006c06d86dd0df20a642db83b50bb617dc36d8037033a0a5c0548019031e09d400a80bf03c6072c18d850d0ae24ab46e28dbb1cae05a455593bf16f502a693b80a91cb5036e1b39545003502a62b88c9e813b113c00983671359006e1b3844f0026006c4d6844f00ea006c3cf844f00260d9c05489eb013a2bf421085f501f9027600d844f00260d9c4f580a90f3e036c04e87830dba03f61d380fc81b71394054c367023d006e1b3811f06ce113c47c83b5003602a48ec8a6d018a0ec4471844f05da23e2054c01b076a02a4178906d001a379413840a981b6113c054826900820ec48554269889e23e41da83b111c6488490f828b01323f5c49386170ae215fa054c39b242e036c1b388ed00360dbc227826900820924054826b12f509a692182330741036e00d83a70762267a00dc3b111c609a406d83570bf257cc007801a86af0ec4471826901b6113c1d3926f0c9e0e6a06dc64d11da113c00991e9260607c406d88eb06ae51cc4cb4357889e23e49458dad066a0c6c04c8e571fb256ec7e58f091f8d09a61b383b50762238c326844f11f2476413491e9017e0bb604c844b11f229142bf878b04f509a6326826906d635da134c36711da0ec41d3926f05da09a4b2d83f906ae169c72d43f9a3fe0fe409d84ef06750fe622584de87cb0ddc1bc8b2e879b2d4c4ed437b96821e021a9c4a502550c96891882f22350b6e06e932a83b3168c144842283670ff419c415fabda31a209cc5291855038626e844f006e04e408b81d90882038426481b3188e02e4344838702be16720d9c1d902720b5c0d983870531076601b8139089e08cca5d86910c92045c16b81bd03620fea0d9c037022e572c3484139827200dc344413989a604e41d8838d006e04e408b85911bfa0ce41d98367089628ac5178a668273113c62380b904660e341c180370f3e110422586ff0992134c0af81390b224b44338921704de06ccac3933b08f207620f6c7030f061b744f441db8f260db20ecc38b09ee0d9c19c8a3683a71e4402f837b03b250c2083c3f3020d0126227801310ed000e170800311050016002804880e7001403941b7a07612448a0403d8072261483c4039807a00e481741ad82f60a620adc2112512072a0a1c79b03d904162db801481fb27a42e782730d4a2522064c15108b502363868a21248901de196808c80ab27fc0e54053994e025c0274037889e004c01b80530d5a1ce41e6405385e200dc2da879f0df210843164037889e0bc4119879f00f21c0c3c186dd006e0a64287811e809716741dc40378f3e113c16d807725160c9c38187830dba08cc57d8296800b00147458005006e014c02583311b35012e07e80051b9e3afc0a181051d6a012c75d84910abd012e002803709361a1c02986ff019237640254053800a3afc0a180c9006e014c75d84a50372366c0828eb500aa012e025815a80a700147378ebf028603f46e780531b3612443e44053800a00dc0d6849b0192182c25d8053083204e403a8ec4835b001475f814301fa373c75a84830abd056e757840f1d89050e0028d2c820b122ca9788ee80a7041401f801f2b662dcc0d681b7142a22740ad806c800b00147178e1d1c7603f4a5b885b100a00dc0a180531a220cc41fc8d20828703f4a5b87a91096216c4028037093603244778d45028635f42488de1009601546ea840f1bd5050ea5b885b100a351407e8037093603240dc81051bc210642068deb1baa3a54306835281fb0cd401b4053806e126c0648d0b00a6124469f804b00aa34cc2078d488137004c03a8364800b001407e809b1b2903f60a1952b10e2215c00280fc8287001406480370136365424384471d35026e0028e4b013621c442b80fd87ca349a002c0050906122c07e8143013503f66c380c9037200dc1928e58800b001442587a901f900162ac855b0286119423180050af60f6a0a1c87110ae03f2064c0c90ae2050a0c9c0750369050e6ae8e1d0836104c6d481431c3a3bd40298eba8287387401b814309223aec77a94b710b61f1c4028d3f0a8a39f41978d451bc1050e2098e1d1aba106c6d440c98192050c20580368193050c6ae80c9089e11040c941c5897201c20c9c55d0aae2f1c04b8af28193)) (q (ReplayFast.packedGroup 6 0x4ec0a58119075a2ca43c69315108221f42618c25028a0604ac28c0e83031e341d88acb18624c5441e88310c722fe43188beb0cd64e220a5cacb186211c43c6820b02660e9c0488969181e1ccca3d93151e9a2fe4233883c82331bac1058b29148a219436188410ebe21f41778a250d2e12b208ac4cf01ce30d40ea8ad081cf11344d3844d0272072c061850d0a52113c6188789003e2ca423884d3075a05c4420883f10fa22ec177946912d21cc434b968a8187039c0618a9f171614d461140e78186133c2e840c38a1a039c0a58531043e273c60e82751652060456580971266270c4df81f9186251ec99a81d70182030c422883f0fde204c0d08119022a1e9c36287fb07662fac05c93130ca23f620fcc71703f2188c3a141f98e2e02e43a18717138207e213ac14b01ce087c29884d5183907e630d861f0e9e1e7430c807111e60eb403c841a8303007c59481fd089e30c41d98beb266a028430a88c71082211441f8c1710fa20a43f7881317ca0a6c13a8181033206846078113053a2fe4362816505fa09340fc83ad05de12b20fcc7170f36130c0fc8c25079a51846024275889e30c499a884110fa007c59491e505de0eb4030827485df1154236945d1849087e0a58531089a133c10f843f1829087e26784d71592031c1d68793122a0ecc5f4414b81ce2e4426b814b01ce2e4426c8b8b075a2c2426289c91719052e07384cf172103ee1bc821681cf143429589e50a46274c38b821f1612039c1db83ad0e862e4c0ea8379075a2c244b6897101f62c52073c71712de039c227861b0f3a187c31182d301721864269894b05de0dcc7e440e79612039c58a80e3172625b44b884d3075a0de407d40e797261e543038b090412159c559807505a6013c9e7814b17122e1432b80df09822e340a290730d821d8c44a8899096e217c31788c101ce199421e805d0fda07041f687a90b3e1754212421f89aa274a0d9cbeb0a1a4ab2019d147006640e20c8c2770365054e194802881933c647918f15062e3c2a05bc54524e6347a03ec44f01720d6c1938041089e42ac03e801b2dd901f62278041016e01f400982330322087c1ad8671064e0844064858d0b0a1db414b9242819301042278013046602dc03e80c9042206440a9835b242e311c10f836b064e42ac07083412dda0cd41da81c926760c1423f84ad1b4a1024350435b876a0384020844f002619bc9458de519b2176c11980b70842064403e835b0422054c06486e886b716dc22783a7188e4a2c193819d0682006c884902d066a445c28390f90786047a10fc44f008242ac936821f037a0d04193864d0c920f7c00d835a82db0dd40b64387870e0be2002c2bb0009103652f847c844f168c11340af815e103213ac6b904e9077e0ef8290839f1e5c0e7407f83e201fa0a4cf2f02910fd62069582832f00f40cb418d86ee06321e7c3cf07e901863a7806082db081c0b64267864e099a045c5990115078627f84ca82eb00fc0ba407f83c201fa185c30b06b91116755910e86a316fc22780130b6a379431683511ccd10e6169841bab763f221d6c3ad1866106c22284d9165a081c61b8c3b08725052222c3ad18660ed45ca8201083630dc3cb83c7108a1114567891b0a625052222c3ad089a30ca21cc6110a5e10ce54c8f4c88370eb42258c32882f244ca0681d70eae22521d6c41708362e542958567075a067c61b841b172a080c211889f25d5108e4239334875b1e64211844f159e106c5ca83ad298a304a211c44f159e2fbc20d8b950a5602541018423273e03a2211c41b172a075ca91441b876a105e07b8c3a88233dec2088f8088273a349e9860e800f0ed4003862a881b113c412426b878e4cbc135440b97ba0de458c43fd82ee45221fdc7ed22410fe62a989268197097406543dd94f20d1c79c802b1f5106ee32686490c962934acc4155889e4f540dd88ed09ae0f3458b85e1076624e2033c15500cd040e2528102874324f44c382bb0ea637b42db862d0bee12321bdc4191ec5023e4b1808e86df1bf43a28a5686af203ca6043178dde3c22187c6ef0af90c1624092c52502086a155c5970b1218a20f1c0970132013a0c7c01f089e063a076c0ed03c618dc031426784ce0aaa17dcf3718123db2178caa916da4e3c5b14003800647a2176c4d919bd0b2626c844b16da0b241bc84d719c90b2621f844b1992113457c80c707da0b24422886b08661d649c4935718ba025c1d88bcc8593112c2268af904160f0213ac79b0da509ae3c9878d19f107ce1da83b3017104e60f98139185d09a638087a483c717c4469957101d9072eb328c350a5e30720e0c62908a617dc8f3418f86f6234c58780ed08e617c20aac05902aa16ca0a0c2dd20bd04063a981c081fb202c17d40a987ba0ddc05440eb850a445a06dcb2f0c222caa056c20d01d502a6567836915dd0276a4980a6806f0cac095402d84ee1644968826f0671006e00d800706ce567a003c005003602a41da8367006e54dc14b824d000e2cc44fe844f1b3a4c54af6883d143a48ec22293011669001e1da8367006e006c0549537000a0a5c1268379089e367459e8c71188608143c683c7107a48ec980844118ad00161d3801b01520274a9b8007005a036c00295bb058202b40a04033892a4482002c09d000e00b406d804306ce02a400d9217074e) (q (ReplayFast.packedGroup 6 0x1f7c09084810076047407a849508ae03ac883880500921f1c073848b0012440419a806502061bfc8ec410389021a1c24f86b71a3612e427a8dd90ea226dc086810f019a251c0df838f0205043e49f894709d1043624084c50aa5040e0f78d6882030ce4032d45b00c903ae18f87df02420c6c24a9087100a1f7c0908315092a516c0758f648093201413b945b00761f7c08e80f500120484245848101ce115c3e381010092019601d80651e863d0479f85a5093e346c2578f3b0b860fa43d488ab0bba15cc32d810280931f1c3ef81210076115c073811d001209dc08080f50916120411485b900ca0c8c7b38f690d0e346c35b836f09e6132425c84c500e252a432980490951040624a9107092a120401d811300ca3ca47c5810f1f0210442078f2305ea3e3a073c491024101d6012807481cb142458440958d420eec192400b81ca002c595810d183e02541d883a5172630440c18412812b04e4072872701ce2b340058b2b040a043460f84ed108a1fbc04a8b93074e30443848100812b14cc04a950681cb039c566800b165608140868c1f18720ed45c9811b07520ecc608825b030606843f5883f02e203941d6400b80162e4c26c8c31076a03dc61c400b81ce2b340a0800b1822060c26c8c31033e45ea005c27d075230e409a8c2702820eb4367810d183e086474f8367180e146c0a889d7061630b43b985cf0332002a0a0c10d183e136c95c8c30826b131c13e41298a5a105a073c0e7183e04362678c31020f016c95641019872016c022939081cf040407383a71821039e0738c3109ae0eb408083b518721a7c0b3801f14ee081c384805b148504060b380e71862135c1d68b9300b605aa073c0e725722e4a073c3b525b630e2072cb930752304426984d7183e4aec61840c1840e2a94744407983ee007c494807903aa3692044d3351086230441f8813108a21843e980952c561e5c30a81cd2c624e2498985ff0cca18cc060855f1a8a0ffc212407989b207da033c02502010186012807880b3346c0444047a81e0ac201ac4d5067d0096227802503520b7422783b31bbe00942da95c705b6018401a959f00b209c402395b90206126cab594a509020aec22683b1069a0b640718287125656b420a4059889e0ecc6ef8061006a130453284d3004a56e45f984210dd2567cb06844d0886181c186805910f6019c1f9812880cf0184191929706b900d6012844f0e9e16fa012c03505b200d40728025020e134c10f844f00c204d401a80e500ce571c16d82991bbe039c012810709a647640e5814105ba1bac31285f5294a2994b0682bb01c6181c31e8477194210540e88435137251f452a8776820f01840c740e7899200d416c844f006a018414c84c501ca019cae382db1bbe043413783f3095e18942fa94a50576007c07187a511da01c408380e7090212e464f8156821b13141e284c90f49019e072803500c2007c07186070b6e0a642268067095e1304264810d05c2578c0ef91d9162e154c51783ad02ae0f94522869f0e6d043603080670992130422685b7053204d422780e51bbe0fdc0a7826f04e2172400b80d51b5a1e940f0810d01e2396a0a7c44d01ca018403384c1006a16dc14c83f3039643cc22781351bbe0fdc26484af0576007c07188ed03ce1e940ab9497021a071c795410d941e0712033c061089a00d42db8299026a113c0728a651bbe0aec00f8067029e09bc1f9810d09be1e0c0f38155042e087e1d89496842f11dc1ac4155803e0ec40aa41e7803e038c4ec8106821b0a6415d84d30219053e03082990576037400f80e305b6178c8ec91f909be23b41398481029e0bec02391550c12422a033c06700c2113401a85b7053204d422780e51bbe007c30382dd0282476494b821709be178cb0482db08f609c400b80d503ce36b4162885d07ae13dc21a421780c2113426985b7031f476409a82990c0e04a2033c061089a00d42db8299026a113c072960d0c0e0fcc0338128826b0394217410d803e038c26f88ed0902041a072c3b3006b113c315803500c2113c09a8783049e18ac3a9879b2a1604342fb94dd0b060be42268a6b01ba0ed420680e5031e396c1fa8770831f007c14c91112bda0f32086c44f0c560ed4227862b026a1e6c030950b0ea61e0c1278443026e537423b844d01ca113c535862b00c20aac2f785b70b3e0be42f1875301ba04320abd1651ede456ca999152826b113c315816505b601843a9844d003e137c22183b50e7e158437384b9031e277c28180e52221043607185fd1abe447c7af821b0219018610b81350656055c01ac03520be01820abc217089a0cac0ab801f0ac2087c4fb838e843f085c0b2873f08c1085e09a893a83f30e84a714181a22a44240afc4192221052e31c8f4c8273057c26b818102962cec09c8c65139231ba0c0cc5d099e057a0a5c4d902bd04e609c954082774fcca184139898a31a4264953e8233583c62e960f0c22318208ac58b2cad016e06183b5022a072c02d852f09b2135c037c4c51395016e08a81cb09b2039c6118b271592081c26b83ad1496112c60f8611042e1b0c3198635040e3a24420887d0fc626c42628c1900de02cc99e93ff0b461a6402d41158186143407381150a52133c09c81191596110460b80c7277e0ec45f54119986211c456593170ebe30c43b18acb08e2) (ReplayFast.packedGroup 6 0xe9465d407b8a6a510441e8831108a1fbc1c9886680ab14d4a2088450fde0e9465d886701220bca004c001089a007c2278055001201ec09c800b19ea2f5c5bb81fd0f1a0f1c1ba883f1026110c66894451b1a15a4677829b136a328a004c0f700aa000400f809d001202945028b1c814b000400f844d162e1e642b78423113d02761cb8b9680ab000400f844d162e09dc22781c52bda01ec09c8cf517ae2ddc9d08845107e1fbc4308813014214d402a407b8886113400095ed038a007c58b879702960f1c7a6883f0c6218dc409932b178e334c62a829b0ad1015621496232a0e068a004c0f7089e0e5c5ef4001876a02bc221800102ce177c0cf4001803e02741da8167076211340048001014e015405580a501aa01ec06982bd2281034e04e83b50012000402a80ab014a01ec1d88167014e034c05280ab076a00241d8881b0a3a4fa423a407b8762113c09c801f076a059c03d804501ae0ebc1bc943881af184462840d5814a02ac07785bd10360ec4069c01f02fa234a02ac3b102ce007c1da80090002029c227813904261134782905f01ae034c06a80d9074e015428692ad0f7a0682071c44d003e371a053ce47134100261d8893a800302741da81670762084c0ce8009074e029c86d922106660cd46d7816900f6056407180010241002604e819d01ea3d8c89181c3039240ec23a81b70012214c477914481eb0ed4057c3b10389027604e83b1015d02761d8809d1e0a035c06ec44f074204e4226801f19c22fec01284431ad20fb49648c550a72219204ec0dd045a0ec4109819d027a0a5c04e80d71c1e097c88a9109034a28542d5902d01ea042453f810a813b0ec410983a7013904f606e83b102ce0ed409e911482cf12fc0b381a9004a0bca0e5cf0f140506a61d88167097e02be226844f015e0ed488a92c9288900a603084d30051059e194806107620cac0b3802882fb02ec0b5c44d02ce0ec49f880250886134c2648553145e05ac36e81a91ebe447c0df83d902fa0e0c3f3801f054203bc07880ff06e201641a29016837f4ab460e41a98dba0e0c8ec817d85ae26ba0b5c0bb089a059c1d884d3145e154c221802527e21bac00f81bf02fa06a4888816b127105f62268a2f0aa6007c58b844f01c6002c5188f5f223e44440188939150a27643088cb907b205f48ca41bf817611340b383b109a628bc2a982bb0dd60c9c5ff416782ce1bac07181cb1ec6448c01881be839702ec0e2c44d089e16ea0dfd1451ec644b44c482e702fa42140ccc199064e44520b3c0bb127504f622780448177071405d813d0766110c0e640bb804a134c1da822b038a059435d86eb08860ecc0e587730df64a140e68085248e090c1998a97089a152c363844f01c6059c05d8b59037e034205dc60501760e6a0b3d1451ec644b40b39122839b1134227800b13e618540cf41cb8f3609e40e3c54f012907160b286bb038e018419386fb038a17a4273848f0a9e357a0e3c4d304ee1e6c35d894323b20eac3c1950b06720ccc36b81ed0a1e0b8400c8a890bad071619384d328ae113422780d1076606fe30a83128353009422684b5145e459c8d7828b1f1106860a582070779052e0a58c811e99067e226801f089e002caf68b29182e081c9654199a28a0a2c7b1418fa27e3d7c894947d210105d6533847082d718442f94167806205f20adc13102e9053e0a7965482af0184b5541559fae018420d414f8dde487a0a0c13102b500e601c823c826b14047d341298416083c56d410faa9a4052086c0c704f5040e08183b50111040e57b8ce309da21143e984dd16d6040c0eb93bf2d7e316c9f88c1c8207043465a8ce301121c2457b84ed107a20c41cc829b01a20ec462d81030c260a441f89303198d0226068810d196a2bdc5e59335108a1fbc04495d319c502260688af7179602241d98c5a821b0e9c08683a919c504365e58af71cc60342081caf727ea316a068c10f09ae04a4673810d179a034457c81030272337c3cc9315108a1fbc1d494b9196d04a666f810d179a034457c8103025204e2087cce5021a2f340688af9021e1e4c98a88451136136466f852b19be034457c810d179a07fc975410d826a04345b64135826a337c1da8ce701a22be41d88139277e031c21f8cc8826b034457c8205076a339c12a8c29113d043626c8cdf01ee0434673410f99ca2db41bc810f19ca1e4c0688af9059210fc66480c706da02443ed410f96da034457c820b19ca3a24422889b2776337a086c2ed072e043a081c10d01a3034409a83b519ce11340c28cde81a304d42eb801f0762155409c8443020603446644135804a007c5b68135028204e42aa837919ca135c4a184b5145e583c8a04141826a007c5b6837506f2002c9f88ce4826b007c5b68135179a07f41e088451136053c66f84d7028233920a7c52b25d1050600f86eb089a137a09acbcd098a298c66f411d80c20962087c3b5179904361d88bcd15f20ecc6738e8d108a1fbc1d295d3196d040e5b6837919ca081c1b383a7076a32dc673829d274220f491d883105ca0e5412682ff06bd04066c18b3681d70aec54887f681cf4054144903880cb2acc565852d15a1012604a9231124d00ee4d183b880131f7c090803b08ae03ac24590ff0f8e201401d87df08ae039c09084810916047400480f501d6125488383350202)))) (q (q (ReplayFast.packedGroup 6 0x40211ac00104690196000806481130004044408f8026023a12dc0012a01096600082f0838300040e0425580020c620c5c001031508f60009410846700046f741938002064a111c001044508be00082d2845b00046e0422b80260b52114c00127650896000827a843f00041a0421d8002098210cc0011ba1085e00082a88427000434d420780020d8a102c01315a907f6000851e83f3000426640a9800202a20fbc0011b3907ce000880683df004c35841ed800208ca0f5c0010d45079e0008d0883c300046cf41df800223e20ebc01311f5028e00980a283a3000485540b1802602c20e6c00126b1072e00988fc838f004c47341c5800253220dfc001297506de00988d88353000493641a580022c0a0d1c0011be506860009292816b000405a40b9800202e20cfc001043906660008aac83230004570418780022afa0bec00115ad05e60008ade82e7000456d416b80022a820b3c001154d05960008ab682b30004569415580022baa0a9c00115c905460008ab08297000455c414180022bd209ec00115d104ee0008abc8243000454e410b80022aea07bc001160903d60008b0681e7000457340f18002114a009c001002503be88f8073220103b68849079050a3d62025c0e5009503a652981be81cb113c0f940e3a7762264317813a81bb0dd496740d982a20faa06bc00528e5035600082a281a742ac04a40bda03640e43f4902a81771e6c3fc81430f06542c1748916815f57b459440aba0de01e2053c00500020c1a052c0050002205a04ec00512c1026e1bb8c6a811740a47ce82c120c5021624a807280ff2b6c2758c5480f74ab4565407781ca0dd40c34053800a18aa014c09727a1006617b81a70dde24ba002c44100c2047c03a80050cda19bcb14805307c6173c14c807d04ee113c32d844b01361d4c66c862d0bee12348e2877b0b461bbc2bc88b1115e214445c80190902130425384d3290629ec3748173045e43ea00cc773089e004c64f8553005201fc00e8019085a006a029c075000a018414c807d2c5219bc3368e5b0bee1f3c73d8dad0c5a479400e83d5077d00560a0801a800b01d402985b700fa02f4007800500c236b424691c505163d640798f12800b112c03a80530b6e02f4006807d00ea018408f844f002600144f683b509f210e41d6400580c219bc336811f089e004c66c8de51b6205e413882730ac600540f58595022207e400283a280a701d4030866d023e113c00991d900a60d9427c83510902016c112405380c2476403a866d023e0934227844b00ee2fac5f38abf00b6083406392bd1126226491d862f260221cc5f1809100a6526c24683b500f6006a03bc44b00c24764336811f049a113c32d808500ee2b2c5638523041e4af4449889f2476211c9808ac10116526c1ee8a93091a47143bd88c30dde1c7a045c44f0cfa49545684085889601848ec8085182e0264063808b041603a2045cc17018e026402d86070f9a217c214842707da022c33e93bf1869022e0aa8a9313263f52042c06123b219b4303820d00b6026495e8403112a2264409862f10e602fc8f4829b058d01ee6f2965707d501a602d8099041a5a7c95e4055848612ca014c76b097216c2012d0f308f6501c93b402381161bb200fcf5f06f63d62004c03107b50006000832b00020cd40118009088647640e6400987660022000c023089e0004194833300aa47640054001800212040be8443004600241d9801f089e00a40e6805514ee40b401291d91eae442488b831b00e643e2012c02500d1015600483b30046009422181cd02fa015430a806880ab113400f88e314ea280a014c029000305f4012844d003e137c0a9802302fa00241d98025088607341d48001003e01ec476805524de35a416691d880ab007c004802302fa23b41d9802508860734000805501de50bc0c840558742015203dc6e702ba265c8ec4055889e113400f813911c6072c0884023929e002405d802500aa00042218023059a29a2011c0852a6e0154121823f064e02740048025248e021411581650046258c0e3402380aa0024012807b010a0c6c19391ff003e113426f8333067a090c11f822b00464a1425984fb06c1008e240800109324c7c00480250e4e008c4c181770cee41046e1902f1eb205a40714085804a0154121823f064e000400f844d00122c5c221844f01da0214b6587b52dd90216221801f089a00240008b17089e03b4042809d8886009406e96ed01de03c43d74085875234aa03dc33500ab021419582988013015405280090002113400f83a5162e05ac053945302d6027402a801f00f6145a053c01f014e3304a6f8b60814f029c2288bc4814f007ca6f84511621029604e805500120004227800b047e0e949f8801f089a2c5c22792c908160294180801f089e2d74a6f8cbe814b007c2278b7f29be33e204ec0550002007c04e837528664ab204ed2c900a901a60cc945680ab05f4000805500f6002404e801f089a291458b8707003e113458b8a452b6e1d7c31886370c7201a464a9353265632f414d942917b101a642188c1013a11342218069182d027600f844d148a30d45ed8cf70fca0b8a03dc0090bbe567a02ac00900aa08fc227844d003e2ddc9f88cf32b3e0dfc9c1865e80ab113c226801f16ee002c1ba844d089e00240008bd719ea009402a832700f6) (ReplayFast.packedGroup 6 0x35c01185810f6a045c26a819f004e039c12083a281cf032c07381b7244902de2e286ef1eca02dc89741178896042e00283f8821328bc0fa4105800a0bca077c0c7018a320cae694df1685028e0a383ce8063028c00f8441000a00c407787b51f0a4512018c0a3000a041480784fd1f0a3fbc2258f1f006204241938fae8213028c1a98005201e11043da8fc10bd609dc32d8c09054a1c9c2a484f1200a12241959010820b041420e9120820b00148a240b5810602d2051d59f0882001408280a309fa45ac2f28109089614343da80d909ba03bc9568d4a82130414002801b22d5041622080050172179422587b501de0414af68232820b02e47ea40ef800a487a051c07d053101ee15d805280e74ad4a6b8763052901a60b181ee8073262c6d784952ca9004e269801300d20e2c33f803880d31374269894313b228dc01680388027042426e83b5033e0ecc1d484c909a6001c35d879b00d2004c4a1807b047a0ae42e090db02ae59544c58333063601cc179407b835255fc962401380d2134c003838b020a0ed42a585cb0db21aec2f183b307521324078924701461594200801309ea479c1594069821213741da819f07660ea426480070d7611044a180bd26a201a41c585cb0186491c08f86d90dae08842e0840501dd01a600386bb26a2143422084dd099207cc01680af00f6042c5c480691721042e10995070fd6225495e8cab079a49f2084c3b3076a137426484d3009e0424072844112860c4c0f98741021627c45fd8c4b24f9042e35d800726a2250c07283b5033e0ecc1d4879b0716172c11580c3248e047c36c86d700ae08842e080ef2c921a12084c3b50766013c26e84d3000e1aec09c8109070e0e2c082850d062604e4109810b257a1e54946410b967237146314109876a0ecc02784dd09a627cc189894313e22fec0f0811b02d9041635d814281f32e3c0a940ef800a25ea014c1ff0051008e2cc802281830de4060402d8f3e00b2075c0050d11039e00281ca81bf0014b2c40d3800a064a065c0050ce1032600292d08187001408b40bd800a485a058c005049d029626280068143159c112409f86fe032a016c0050059022614485c680cf13540988389071a0c9c26c819d02c20c541da8367000e36ec00f83fd00ce0eb46c4869f146d019e09385e907de039a02bc4cb04b616c2019c49506050046100801080330a2c0644011841e00ca006cf2f20f244947ac86a9290a0c42003c00d000e018414c400d866a0184038833300ea0294393800d1f96106c86b8fd8801b01c41da807503e5001e03a80530e9e01d4033806109a600649458ce909aa1304003833900ae12b449e800d076a0ea44718a4500ee56fc1cf400da0da004400685b7000a4a543139227294a09c423f93e50209001e03a80192516018403384d3075a106c00284d5240624f4003822e8033019c03084d30902022400c83ac811301848ec406780ea019c0294073892a02f2033c067076a01d405c875300e6022404f852701423f4a04fc0750172088cafd408980e61d4c1da807501720014535824f00ce0184303808901a2088c0a587951bee0a4407881c101be04147e58fd51e263f342cf83dd23b21f0a044c00500c2181c29191111fa6078c04f813b02de231431b8f5f22520a2c25140738ea60ed403a80b9000a01cc5e5810b03c63f4c7e58e5b091e06d47ec4073876a01d405c875300ce02847e980050a620222033c3b500ea001403086070272013c033817302fa080c2938c2102b207042db962923b206cc0c74067876a01d400280a5009e019c0f281e31fa501c603a805280af0014033405189820a4201bc4f104a615442c984bb1b5639d45c381af0a220652019c20b0215007e019803700661104030844b28e6007c0d881c9038606f4048836706564b1411a80950092020c25885930b3209443c280bf06d900ce00f81c9038600cc26b84d30dfe4b1401cd5ed020500ce00f81b10392070c0de8061007202540418f53006610fc2628575096216c41d8821c8067018400f81c90072070c1da832b258a02540d8819d01e210ec2ce83e109be02c418a80328073007c1da81c900c2133c13480f10656025400f81c3039212b426a84c1037a06747a9843b0a8616740848051027e01c41aa8057097a0c5419c81ed05ae0522019c1190955007e00f8277065202e416b82bb062a0cac1d98389007200cc5e14039817209dc030817f09c60aec0399087224a030c0d3803903ba33fc897407384ee01840bf822d09c601cc2409497258901ce05c8277057603ac06980ef20f241d40398f3481df02e415d827701a6024401c8c0905263d643fd880121f6065c12681d9103e22e407c86771bf2512c1848b5726824c82069caf1202902ee2cd886d2461007e00f80b905ae02ec195857106ce143403083b30aa612040958175092d02ee05c82d70176034c195908681a70ca405c82d70176405479a8061210a41e424a8073062a41d205dc0b905ae0ca419580bb25fe0a2401940bb81720aec7a485e8803f02e416b82bb00c20c541958329003e02ec8a491232076475c84240bba58a030c05d9037083240ba061d1250832450a05dc0ef018610642f440018002034a009c01301750156009805480ff000403f407b800201ea094c00102510436000810c8207000408141018002)) (q (ReplayFast.packedGroup 6 0x3a002c00501a102ae00281028017001400540a9800a04e2051c00504d5028600280da813b001412c4099800a062a04bc0050b750116002804481270014238408b800a081a044c00514ed021e002819880ff00145a4407d800a2df2036c005027501a60028c9880cf001407b4063800a03d202cc00501e5012e0028c7a807f00146494037800a2ee2019c00519e500c60028b7e805f001464d402d800a0862013c00501e1008e002823f14ed006e00d81b9004602540e181f88047029c00dc017068e0ca400382310ae21f6c49e832d01a608c48ec82990476016c3fe8f5f227e450c89488ad044d005e00b800f003605dc198800f046247646a387fb0f52003c20e8927002a3d6200dc01b068e003c2d682311e26033c7ea82391f9633fc7e6401b800a08c400782c3019e006c353833105321854005401b800a003c1618231019e0d1c34b832908360a64005861303d20c7451a401780360254006801b223e08c44938329007e07440768017051e016a00dc00d1eb2003c0dc8fcb11a21fec3d48015800a15c4078911908560fea006c01503720054006801b0912003c20e839b006e3f4200dc005001e034430a8f48802b249c34b8015043600fc0e1815b203d0056118800f08323d2412a82be801b1204253849d001a249c11482bb1e910036118800f0d2e447c88e872d0cea00341949108801f3d8c0078005210a00bca2b9145002a3f5c493857101e244b421587ed0946216c04c82a6802b515c004832903720a6402d91408013451400d8f63002a007c004401b8036003e0078f62803740ec7b1911502d242148a280892259002600287fb0f52249c2b8800901e1005600790851a8a4512007d145000a003c8918015124e15c489680f1009a10ac46b885b0f8e0ccc81d84590a8a0cbc88a4015843e0cd422c400f800a448c157842b01e215c4493804105ae0002004c42b0fda44b2002c00500120052002c441001200143da801b05be008c01880090896003c013802d0a1a14ac027923f12b1009e1c6836702e6315463580c7004e076a016c36714cd009e0f1832b00cd003e01880230896003c1b394e30046009c1c1802c804f112c109800f00460d9c0188111140607845fd805f01c6112462a402380361ed4004800505be008c00784dd00621364019805b17d6061c5f383ad018e1e4414f822f004e538a019c01b23b1008e0258f570062006c2258009000a1ed48b581350512008c019404b80361ed4004800505be00c4075800f11c500ce004800f036624f2011c00500120b7a00dc3270f6a00cc025800f023e06ec007844b01ae032c3cf805904ae077c00d899700ee07c404b91e90045016604e844b09aa0ec4004810a8097001400482f28067003c01880330896134c26a803b91c6012a019c00f023e06ec4ce80330076032a025cf5729c6078402f8bfa807700c400480050ed21e7c3ce87a30076525c01382f2807700240028e41021100ce004800509e2249a018c031009603aa018c00f0576012c0188059023e06ec18d8335066600241d080050882267401d819d0066018c04c8019029e0eb2031c00f03be5594054403380120014363808b00c6134401990f7058246d2019c507006605a47b540639e3e05a4310403b8576027401d40598012001486d404b8062001400496aa806311043da4009803e03840044027801e238c06c824a8047077c522879901de028200bc12d03f1002600b84d50896005c24080050cb6009c7ab9109222a444c88585ab001221344568d1f00464762013c00f003629141cb8076802f009c0729497002e009c07f81a3001e00140c08095016a01044768a4b011a4b140668058804f005c002801b221244540e4815e802f003c00b815b023e4a2401380e5000a06fc13682711952162c2a984410091009e00780d90422142c08f40178c9a3974072800f01fa202c9828081002e0b4403e81ab0096045415b40178c9a397409881cc801f005c14c800f00470b5c03e4017803e003e00b800f000a110400a87b524360a34179800f088200543da921b04ba005c146930503e2203c06180df0896001401183eb0035008e493855309aa095c01d40178526093414c8367001e53a41ee80c90f0a030c2258031000a110400b82370736249c1f687b50a1a4c1405f812914ce0f240b989e318d6313403f8c55108221141b68093105221aca249461014610c200bc441001e193400283d105be0ab4203839a801f005c00a83ed001e0d9c2258005064e0a4c543824d08821ed408e8dcb19c247d40c28c54802f0054007809d0c92192cacc8017064e0dfc38a4015800a0e6a007c00507360a5c22580d7017a110400783b50f3a19fc10b81250b02008c00b808715f600540cf806d02ba137c3ce800500d21b4a00ac297001e1e7405e80d70896110410b801715f60cf404e8299006209dc002865b02c24d741908989020a00540e380b6802b00c413b865b0af222cc3db837c801f035c0078e19002a11043da8299017a090c11f81d70745003e00a8117001e1e7c3c284410896135408281c50be207f40868062802b003c3cf844105320a5c0138357020a006c00a8133026213c419a80aa804f001406c801b05e5003e2208297017a032cacc801715f6041400780d90035003e2258297053202f422080cb2b32005c57d8087001e) (q (ReplayFast.packedGroup 6 0xa4494183b102c901660488c948097024464b403f80f2006201bce63176d00be26b8091005e000401383b3188100be00c8001192e054c6208e6307622eda00cc00d00320ecc0174019801a00641d88036803300fc03f800d00b2006403193f100d205c442283a50fde574c025403f812200fa029c001188a003402980b4809702540c8804b012e398c63e4097804e024463c409580022ebc1d88c3c81230754048815500020ecc0ac409183aa024400081588123075402c861107620594b4a83a50321021e0008b30807f136401f401984ee0062039c4c5176901b62628c908093133c1484029841a082402640198032009c038800f009201cc03680630c222ef421f8c850052135c64e4079969a398c586404980920062039c019004e01b4105800100c602a401780750f1a003c26c807f06ea017c1e48f59108a1074b43401980c60064039837506ee01fc26e806880e70064964803e8033001c0078611003201b40318c9700e6327403c837509ba2d3203cc6cd192d01ce036820b00c617641bb8072803301b41058019265e211444d80790ada134c291829080f31f4c1da806d176e17fc26e80f880330ed4003800100c601e40438bb714ce143400c408780da082c3cb8063000201e41e48a630fca325203cc3770766310a036c00100b2056403a800f0c220ecc0aa4063820e2fe40138bfd00c6002c30880b680c700045f1401b8a4e149403140178666006c19491d90532005c02d9080802f15c400b406380da018a00bc333000e003c0dc8017203900162b88005004e01c4493402582f22cfc02f8bf0800b01e4168930305ba135c26780270ae2001473392310129001626784d9000a009403c8571003e0b5c04380ff067501e605c802589ae0ec401d85ed0002133c26c84d7000a0ec401d81c9038613dc00f888711a6469c12e8024800b024426b84c509b2133c000809701aa133c26c84d7045a001404884c50002343403c8101149606841689303013206342ec86cf013a017c0a04079817209dc26784d705a20b7404f8079003e1aaa04bc19d076200146aa8c5f18b22cdc0be87972c56011a043c1a3063a120427b86932b6901ee1d8803b800202a41da80870076018400780490c222cfc03d81788077021c02480010075021e041800101521e5c26c81290792538c3f28a028107000404083b111c5020600095650762092a029c007004e014a03dcc7117e2074c6364057801a000402b405d9702009c5bc405780ae2ce40138053016a2cfa02bc1d5009b013402e83b302a2015c0908e8d107e22ec1c0808680bb0e940b3405787620136000816a805300a43ea8a58808f082c1e4884111aa21f43f18145267a548405980c128ba0f2c026805d0ba60f9c1e991fc808718e440e8041a78a49c201cc7970c720624938828b0fe900d631c88490dea0a0c93840278ae2133c013873f087e01d405280a70162066a013c3b500330ecc05d400d8152000615d8019004e014c15d800d035200d400c82bb001a12044b292c5065606044a68000806b003c0418019004e003c15d84cf012d000600c800106ce4764007802705760112006c001001a00d4353832b0002003c00c800d004e00d4353833713ea32cc32091d9053205a40504035801e1a5c061400d801e0004523803513ea10740064035800232cc007803502d2511c18a8001001e015c01a8169288e291c19580850d4d00d60008a4721b6003c15d803500ae37a41cd4035800210742908fa48033135401c80350002010400c8043017e1a9a021c01900860cac007800105760a648ec8044808700640008039006a27d40208751059e124452340418032011a01cc0390032003c26a8082807300e401a82bb090202e40d483b501024b1201cc2bb0032000441d8035001e00e426a81a90106124415f40398002043a01ac2bb0452006400080171f4a05ec3208131057606b4895822e80030ccc000832722120cd40008327222e40b41a7884b103e00d401382bb063643e42838f07033a0e441dc4035866a0c9c00c800f02c200048169117221216a41f790f9006a111200cc4d9000d0006000800709b201ea000c01900820aec0d4800080573c9c1459038803300ac19a8039003100ae199800f205e10747c940198056003c22e8113063610747ea8fd900320c3a015c00f0086291c7ac91211f964494015831b0dde43eca4188cf06661f748178169069503262698004801b181c7e5833706663f640068fa48187181c01c83330c0e291c00b841d1f4900e6962906f00720ad41cd40bf93ea1254523407b804e01ea02bd07505863f1a013c057004e0ed415d80bb8172249a023c083001d009e1da82bb0172015c007802709021b1429e8047064e134c2538a7b0c2a0bcc1cd81770112362c13b898b061e487a023c0270a7a015c1da82bb0172436c6c5839a804f15c40138057001e1d4402380838c2a0012023c3b5010655cc15d80b900ae0ccc1d4804721b5020e1da854b076a0aec05c805716b20e6a02bc0070ae2001c26782bb076a02e472d80b1000e029421f873f026d012621f84cf076a01c426b84c509b208541da85710aea025449380491ea61ed491f92410106162c2c185931cce12c405d834300ae02fc5ac93e11496060205fc01f024502f6042831b21f102de03a800e80db0ed403640b58c22) (ReplayFast.packedGroup 6 0xb000a0184193800f0052136401380070002007c3088002800b002c26c8007002e000400f80050026135c03d800d099e444c2ec800880170004010801f0016004400a95b70fca007200ac001002257b40114011800e0122005c4dd00160c9c00380050056000406e83750029002e0038001003e00a4005801b00220d9c1c680190bb20072008c00700024764008401b800e0004002828b0036017c00a400380060092015c00300ad008e001809a8043000c094401f800602a200ec0031405006e0018bfa8033000ca71401580060782008c00313e5003600188e28013000c4fd40078006004426e84d904ee003401f8389002e0a6400380090006005c0008335063600ecaf68d4a802300541958327002e0184008401585320cd400a8019004e01c42b881808033005414c8007002e002418d803a802b000c14c8245002e0004054801503ee234c01f802f143a009c2678d550ae220ac52b808c802b0a6419a800309ae000400a803f03ce07546e240158006135c00080a9002a079c0178dc4802b178c26b84c909a60a6400b82970dba098c1328055003a0054962906f08f62ccc01c81f1005900560018001015202ac017817c802700ac8164011862a003c01a801f006600c404280288007005c00183b300220ec402284d300260b5c11f8247066a0b2c18d800509ae57b4055906f258a40c4541854d040a07ea009c003008a00448ec93f10009004626e80038042000c008836700860934acf8005010601dc009808903be0dd41bb805d0c7203142c38e8c8023000c01095a1010600dc1bb8339049a136400883b30035000e01083670006010c03a801506ce0b5c12b80230492091c020823f074a0ec401e800500ee077c11683b306360dd41bb8a49073e1e5c99a818323fe023c5c08637018e20f45b883ed086d00568ec82990009000e01095a10106135426c801106ce00641d283b30146211441f889b117600548ec836906ee0924165929100064ab48b18cae80870a5c0214021808a005c03a80211eae003c81683350042445c05e9108808b005c193803300ea003c1938029006a0114195801e808b0c9c04283150061006e170801a806f0b8401b400d85c20032009c2e10025006640580188007000c00c404184ce006201fd537003100f6981801880730b84270400b8016420a01ac00b20f100ce00590148063002c83a402980163cd2010c00b20ed007e00590868037006405195ed107a06940188032802b0eb40088a5301d215ac61a896900d5002e00d80150462002c8ec8001003e003c022802713e5007e118800b002a47641d9800f000a022c0ea803e8017002c007801f0462033c20e85e880170d9c00a800f00160114013804680170054007800b06ce0ecc1d892af011621143088040802b008400a8061001d005600b801f002a00e4014841d00020cac01a4039a24200561958277002a00e401e841d0a323c8a01ec41d1e1500e67ac8015865609dc118803d0caa005467f841d1f2e14647fb4015846209dc01e86550ff61ea47e5841f002a447a01ad1d7202100a6030839d2099008611882988037001c01380708027004c00c8029000a006c1b395b7108a20f442187d32476230401080350099008650280048037004c002801b009a00a40e785131089006e00c80130c7200a400280c500360084adb8f57050620f4018d23b05d5006e0628639007209fc14080ac8027012c2b380052922014400d804d002600c4097804e803700141ba80dd14ce006c064405180ce037403e404f8f1600a42b7404b805200143c8856f113e211cb0f404386720012020c04b172d001600284d700910016005804900820eb444288431182001426780191242010a025c05b1235010e024804300dd012608380070086024c00740478002538a021c02700020ed41d98beb072e013a020c0af004e01341058b2f0016028402d84328077445c87c902d1eae02148844037801a01d4005800f006e00ec26c808101161b34049403b801a01d40078037007600fe26c80928077159c0ea8065255900de1d9800d800200640068037004e0ed4027803b030e14545f5403b89ba13540068001006e009c1da804f003200ec1c2803f005e4ae40be403f870a00040138173001a0ed400c80430fa6078c75e403b80760e24062802f1a964f142e6403b82e607acb21817c806f00340008019006e00ec26c813109ba084454684d5071200fc0b9817903d6281c0be403f805e352c09486cd18da31ac6268c5b0d3e2fd201dc001006e003400c84d5071200ec0bc84d9029a31b4973889b008500ee000804f0032003401b84d500760e2426c8e8d107a48ec31c92b9008205ca01dc17d2846318201bc00117e200340008037009e137401d40379cc6061a017c34900850066000802f01223104025802f0122054c00c8037000200bc04883b1188100be26c803f005e0ec4043403f805e0134013803e805f0144024804700a2009c0178c9d139201b2028c09100023104023804b8766012a023c02f0122014c0a9801900b2221442188c1108223541bc87971cc603ec30880470cce323c3b1953d00a1014e267801900c6398c148872700d2272403983b100a501a6017800118860ec45dd4063805e00040ac813d099e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34980 : (runProg 6 (evenMask 217) (s34980,get4 s34980 0) p34980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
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
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h88 h90 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7015,(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4346,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1911,Z5239,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6298,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R (R Z7211 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z979,Z4698,Z979,Z979⟩,⟨Z2136,Z5484,Z2136,Z2136⟩,⟨(R u49 Z2932 49),Z6486,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3922,(R (R Z7497 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1247,Z4898,Z1247,Z1247⟩,⟨Z2341,Z5951,Z2341,Z2341⟩,⟨(R u108 Z3116 108),(R Z6704 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,Z4142,(R Z7757 u98 98),Z618⟩,⟨(R u90 Z1423 90),Z5056,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6862 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,Z7062,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4448,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5296,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2792,(R (R (R Z6366 u24 24) u88 88) u99 99),Z2792,Z2792⟩⟩,⟨⟨(R u38 Z267 38),Z3765,(R Z7256 u98 98),(R u38 Z267 38)⟩,⟨Z1031,Z4735,Z1031,Z1031⟩,⟨Z2169,Z5594,Z2169,Z2169⟩,⟨Z2979,(R (R Z6559 u98 98) u116 116),Z2979,Z2979⟩⟩,⟨⟨(R Z482 u26 26),Z4000,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R Z482 u26 26)⟩,⟨(R u90 Z1322 90),Z4922,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2358,(R Z5983 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3165 127),(R Z6729 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4190,Z7813,(R Z692 u30 30)⟩,⟨Z1490,Z5081,Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),Z6900,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z7112,(R u65 Z67 65)⟩,⟨Z903,Z4500,Z903,Z903⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5323,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2824 63),(R (R Z6396 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,Z7305,(R u15 Z302 15)⟩,⟨Z1086,Z4769,Z1086,Z1086⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5707,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3008,(R (R Z6592 u99 99) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z513 15),Z4046,(R (R Z7562 u24 24) u88 88),(R u15 Z513 15)⟩,⟨Z1344,Z4953,Z1344,Z1344⟩,⟨Z2384,(R Z6016 u68 68),Z2384,Z2384⟩,⟨(R u94 Z3213 94),(R Z6760 u68 68),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4238,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5125,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2596 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z6943 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3677,Z7169,(R Z163 u36 36)⟩,⟨Z950,Z4648,Z950,Z950⟩,⟨Z2099,Z5402,Z2099,Z2099⟩,⟨(R Z2880 u40 40),Z6444,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3873,(R (R Z7398 u24 24) u88 88),Z349⟩,⟨Z1129,Z4801,Z1129,Z1129⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u127 Z3057 127),Z6659,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,Z4104,Z7674,Z565⟩,⟨Z1390,Z5001,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6050,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4296,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,Z5192,Z1785,Z1785⟩,⟨(R Z2672 u36 36),Z6219,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3432,Z6978,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7031 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4354,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),Z5245,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,(R Z6310 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),Z3738,Z7219,(R u65 Z237 65)⟩,⟨Z986,Z4708,Z986,Z986⟩,⟨Z2144,Z5491,Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R (R Z6534 u98 98) u99 99),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3971,(R (R (R Z7502 u24 24) u88 88) u98 98),(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),Z4904,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,(R Z5958 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6712,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4164,(R Z7765 u98 98),(R u15 Z632 15)⟩,⟨(R u90 Z1434 90),Z5065,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2529 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z6879 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7079 u116 116),Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4456,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5302,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2802 u102 102),(R (R Z6371 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z281,Z3774,(R Z7269 u116 116),Z281⟩,⟨Z1051,Z4744,Z1051,Z1051⟩,⟨(R u108 Z2178 108),Z5636,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2990 u26 26),(R Z6564 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z486,Z4020,(R (R (R Z7535 u24 24) u88 88) u99 99),Z486⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4933,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u38 Z2362 38),(R (R Z5992 u68 68) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3182,(R (R Z6738 u68 68) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z696 u30 30),Z4206,(R Z7837 u116 116),(R Z696 u30 30)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5085,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2546 49),Z6155,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z6907 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R Z7131 u98 98),(R u1 Z89 1)⟩,⟨(R u90 Z908 90),Z4508,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 Z2066 104),Z5345,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2837 127),(R Z6410 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3842,(R (R (R Z7311 u24 24) u88 88) u99 99),(R u15 Z314 15)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4777,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5820,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3018,(R Z6598 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4056,(R (R Z7566 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1361,Z4963,Z1361,Z1361⟩,⟨(R Z2395 u102 102),(R Z6023 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u94 Z3218 94),(R Z6767 u68 68),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4244,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5173,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2609 49),(R Z6195 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R (R Z6947 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3684,(R (R Z7174 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z961,Z4660,Z961,Z961⟩,⟨Z2108,Z5412,Z2108,Z2108⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6455 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3878,(R (R Z7407 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4811,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2314,Z5852,Z2314,Z2314⟩,⟨Z3068,(R Z6664 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z579,Z4118,Z7684,Z579⟩,⟨(R u32 Z1399 32),Z5035,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6068 u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z6814 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4302,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5201,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),Z6226,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,(R Z6993 u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7035 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4362,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1931 38),Z5255,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),Z6346,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z247,Z3756,(R Z7235 u116 116),Z247⟩,⟨(R (R Z1018 u88 88) u116 116),Z4718,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2154,Z5498,Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6539 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z3980,(R (R Z7508 u24 24) u88 88),Z455⟩,⟨Z1277,Z4909,Z1277,Z1277⟩,⟨(R u38 Z2350 38),(R Z5963 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),(R Z6716 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4174,(R Z7772 u99 99),(R u79 Z646 79)⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6124,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z6884,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R (R (R Z7086 u24 24) u88 88) u99 99),(R u1 Z39 1)⟩,⟨Z864,Z4466,Z864,Z864⟩,⟨(R Z1999 u40 40),Z5307,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2806,(R (R Z6380 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z290,Z3799,(R Z7287 u116 116),Z290⟩,⟨Z1070,Z4750,Z1070,Z1070⟩,⟨Z2209,Z5649,Z2209,Z2209⟩,⟨Z2997,(R Z6572 u99 99),Z2997,Z2997⟩⟩,⟨⟨(R u90 Z497 90),Z4030,(R (R Z7542 u24 24) u88 88),(R u90 Z497 90)⟩,⟨(R u90 Z1330 90),Z4937,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2366 38),(R Z5998 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3199 u30 30),(R Z6748 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),Z4225,(R Z7850 u116 116),(R u94 Z705 94)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5094,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2550 49),Z6162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6915,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R Z7136 u98 98),(R u1 Z103 1)⟩,⟨Z924,Z4624,Z924,Z924⟩,⟨(R u104 Z2076 104),Z5351,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2847 127),(R Z6416 u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R Z7340 u116 116),(R u15 Z320 15)⟩,⟨(R u94 Z1110 94),Z4783,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 Z2280 108),Z5832,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4064,(R Z7646 u98 98),(R u79 Z544 79)⟩,⟨Z1375,Z4984,Z1375,Z1375⟩,⟨(R Z2399 u102 102),Z6031,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u94 Z3222 94),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4254,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5177,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6200 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3395,(R (R Z6953 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3699,(R (R Z7188 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z966,Z4676,Z966,Z966⟩,⟨Z2119,Z5417,Z2119,Z2119⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6460 u99 99),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u104 Z394 104),Z3882,Z7411,(R u104 Z394 104)⟩,⟨Z1171,Z4846,Z1171,Z1171⟩,⟨Z2326,Z5865,Z2326,Z2326⟩,⟨Z3089,Z6670,Z3089,Z3089⟩⟩,⟨⟨(R Z588 u44 44),Z4123,(R (R Z7737 u98 98) u99 99),(R Z588 u44 44)⟩,⟨Z1403,Z5045,Z1403,Z1403⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6091 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3252 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4310,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1874 38),Z5207,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2719 49),Z6235,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R Z6999 u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z7049,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4422,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1941 38),Z5292,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2775,(R (R Z6356 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u38 Z263 38),Z3761,(R Z7251 u98 98),(R u38 Z263 38)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4728,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2163 108),Z5506,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2966,(R Z6548 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z470,Z3988,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z470⟩,⟨(R u90 Z1318 90),Z4918,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2354,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3154 127),(R (R Z6721 u68 68) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4182,Z7804,(R u79 Z660 79)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5073,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2537 113),(R Z6134 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6893,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R (R (R Z7092 u24 24) u88 88) u116 116),(R u1 Z43 1)⟩,⟨Z887,Z4490,Z887,Z887⟩,⟨(R u104 Z2006 104),Z5311,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3820,(R (R Z7293 u24 24) u88 88),(R Z297 u102 102)⟩,⟨Z1075,Z4761,Z1075,Z1075⟩,⟨(R u108 Z2218 108),Z5698,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3003,(R Z6586 u99 99),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z502 90),Z4038,(R (R Z7553 u24 24) u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1334 90),Z4948,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2377,(R Z6007 u68 68),Z2377,Z2377⟩,⟨Z3208,(R (R Z6754 u68 68) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u94 Z709 94),Z4232,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u94 Z1550 94) u96 96),Z5099,(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u113 Z2576 113),Z6168,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3333,(R Z6929 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3649,Z7151,(R (R Z139 u68 68) u99 99)⟩,⟨Z940,Z4636,Z940,Z940⟩,⟨Z2086,Z5397,Z2086,Z2086⟩,⟨Z2855,Z6435,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R Z7366 u99 99),(R u79 Z335 79)⟩,⟨(R u94 Z1120 94),Z4793,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5842,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3049 127),Z6623,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4092,(R Z7651 u98 98),(R u79 Z555 79)⟩,⟨Z1382,Z4990,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4268,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1729 38),Z5188,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2665,Z6210,Z2665,Z2665⟩,⟨Z3413,(R (R Z6958 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3716,(R (R (R Z7205 u24 24) u88 88) u98 98),(R u1 Z212 1)⟩,⟨Z972,Z4690,Z972,Z972⟩,⟨Z2131,Z5450,Z2131,Z2131⟩,⟨(R u49 Z2926 49),Z6472,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3898,(R (R Z7489 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R Z1179 u88 88),Z4886,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2330,Z5872,Z2330,Z2330⟩,⟨(R u108 Z3100 108),Z6694,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4127,(R (R Z7745 u98 98) u116 116),(R u108 Z604 108)⟩,⟨(R u32 Z1413 32),Z5052,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2509 49),Z6098,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4324,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z5218,Z1886,Z1886⟩,⟨(R u113 Z2733 113),(R Z6260 u99 99),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3467,Z7010,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7023,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4348,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z5240,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6299,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R (R Z7212 u24 24) u88 88) u116 116),(R u65 Z227 65)⟩,⟨Z980,Z4700,Z980,Z980⟩,⟨Z2141,Z5486,Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z6487,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3927,(R (R (R Z7498 u24 24) u88 88) u116 116),(R u65 Z440 65)⟩,⟨Z1248,Z4899,Z1248,Z1248⟩,⟨Z2342,(R Z5954 u68 68),Z2342,Z2342⟩,⟨(R Z3119 u116 116),(R Z6706 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4144,(R Z7758 u98 98),(R u15 Z621 15)⟩,⟨(R u90 Z1424 90),Z5057,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z6870 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,Z7066,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4450,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5297,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2794,(R (R (R Z6367 u24 24) u88 88) u99 99),Z2794,Z2794⟩⟩,⟨⟨Z268,Z3767,(R Z7261 u99 99),Z268⟩,⟨Z1032,Z4736,Z1032,Z1032⟩,⟨Z2172,Z5630,Z2172,Z2172⟩,⟨Z2986,(R (R Z6560 u98 98) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R Z483 u26 26),Z4002,(R (R (R Z7529 u24 24) u88 88) u98 98),(R Z483 u26 26)⟩,⟨(R u90 Z1323 90),Z4924,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u38 Z2359 38),(R Z5984 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3166 127),(R Z6730 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,Z4194,Z7814,Z693⟩,⟨Z1499,Z5082,Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6140,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z6902,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,Z7114,(R u65 Z69 65)⟩,⟨(R u90 Z904 90),Z4502,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5325,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6398 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R (R Z7307 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1095,Z4771,Z1095,Z1095⟩,⟨(R u108 Z2271 108),Z5817,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u90 Z3009 90),(R Z6594 u99 99),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4048,(R (R Z7563 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1349,Z4958,Z1349,Z1349⟩,⟨Z2386,(R (R Z6019 u68 68) u116 116),Z2386,Z2386⟩,⟨Z3214,(R (R Z6761 u68 68) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u94 Z714 94),Z4239,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z5134,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6184,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,Z6944,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3680,(R Z7170 u116 116),(R Z164 u36 36)⟩,⟨Z951,Z4653,Z951,Z951⟩,⟨Z2104,Z5404,Z2104,Z2104⟩,⟨(R Z2881 u24 24),Z6446,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3874,(R (R Z7399 u24 24) u88 88),Z353⟩,⟨Z1148,Z4806,Z1148,Z1148⟩,⟨Z2300,Z5849,Z2300,Z2300⟩,⟨(R u127 Z3061 127),Z6660,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,Z4108,Z7677,Z567⟩,⟨Z1392,Z5029,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6063 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4297,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z5193,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),Z6220,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3434,(R Z6979 u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7032,(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4356,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1923,Z5246,Z1923,Z1923⟩,⟨(R u38 Z2756 38),(R Z6312 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7228 u98 98),(R u65 Z238 65)⟩,⟨Z990,Z4710,Z990,Z990⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R (R Z6535 u98 98) u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3974,(R (R (R Z7503 u24 24) u88 88) u99 99),(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),Z4905,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2347,(R Z5959 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3136 63),(R Z6713 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4168,(R (R Z7766 u98 98) u116 116),(R u15 Z633 15)⟩,⟨(R u90 Z1435 90),Z5066,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z6880 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R Z7082 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4458,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨(R Z2803 u102 102),(R (R Z6372 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z284,Z3793,Z7270,Z284⟩,⟨Z1052,Z4747,Z1052,Z1052⟩,⟨Z2181,Z5639,Z2181,Z2181⟩,⟨(R Z2991 u26 26),(R Z6566 u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4024,(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4934,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u38 Z2363 38),(R (R Z5994 u68 68) u99 99),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3188,(R Z6742 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R Z697 u30 30),Z4208,Z7838,(R Z697 u30 30)⟩,⟨(R u94 Z1534 94),Z5086,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2547 49),Z6156,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7133 u98 98),(R u1 Z91 1)⟩,⟨Z913,Z4510,Z913,Z913⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5346,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2840 127),(R Z6411 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3843,(R (R (R Z7317 u24 24) u88 88) u116 116),(R u15 Z315 15)⟩,⟨(R u94 Z1107 94),Z4780,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5822,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3019 63),(R Z6600 u99 99),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4058,(R (R Z7588 u98 98) u99 99),(R u15 Z531 15)⟩,⟨(R Z1364 u31 31),Z4964,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2396 u102 102),(R Z6024 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u94 Z3219 94),(R Z6775 u68 68),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z719,Z4246,Z719,Z719⟩,⟨Z1659,Z5174,Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R Z6196 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3686,Z7176,Z194⟩,⟨Z963,Z4664,Z963,Z963⟩,⟨Z2109,Z5413,Z2109,Z2109⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6456 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3879,(R (R (R Z7408 u24 24) u88 88) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4812,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨Z3071,Z6666,Z3071,Z3071⟩⟩,⟨⟨Z582,Z4120,(R Z7685 u116 116),Z582⟩,⟨(R u32 Z1400 32),Z5038,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2477 u44 44),Z6071,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4304,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z5204,Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z6227,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R Z6995 u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7036,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4364,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),Z5256,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2768,(R (R Z6350 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u38 Z251 38),Z3758,Z7236,(R u38 Z251 38)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4720,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2155,Z5503,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6540 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z3982,(R (R (R Z7509 u24 24) u88 88) u116 116),Z459⟩,⟨Z1287,Z4914,Z1287,Z1287⟩,⟨Z2351,(R Z5964 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R Z7783 u99 99),(R u79 Z648 79)⟩,⟨Z1464,Z5070,Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6130 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6887 u24 24) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7087 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z876,Z4468,Z876,Z876⟩,⟨(R Z2001 u40 40),Z5308,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z6386 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z294,Z3800,Z7288,Z294⟩,⟨Z1071,Z4751,Z1071,Z1071⟩,⟨(R Z2211 u44 44),Z5650,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z2998 90),(R Z6578 u99 99),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z498,Z4032,(R (R (R Z7543 u24 24) u88 88) u116 116),Z498⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4939,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2367,(R Z5999 u68 68),Z2367,Z2367⟩,⟨(R Z3200 u30 30),(R Z6749 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z706,Z4226,Z7851,Z706⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5095,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2551 49),Z6163,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z6918 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7146,(R u1 Z104 1)⟩,⟨Z925,Z4628,Z925,Z925⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5359,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2849 127),Z6418,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R Z7356 u98 98),(R u79 Z328 79)⟩,⟨(R u94 Z1111 94),Z4784,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5834,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3036 63),Z6616,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4072,(R Z7648 u98 98),(R u79 Z545 79)⟩,⟨Z1376,Z4987,Z1376,Z1376⟩,⟨(R Z2400 u102 102),Z6032,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u94 Z3223 94),(R Z6791 u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4262,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5183,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z6202,Z2652,Z2652⟩,⟨Z3397,(R (R Z6955 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3703,Z7190,(R u1 Z206 1)⟩,⟨Z967,Z4680,Z967,Z967⟩,⟨Z2121,Z5436,Z2121,Z2121⟩,⟨Z2912,Z6462,Z2912,Z2912⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3884,Z7432,(R (R Z400 u68 68) u88 88)⟩,⟨Z1174,Z4879,Z1174,Z1174⟩,⟨Z2327,Z5869,Z2327,Z2327⟩,⟨Z3093,Z6672,Z3093,Z3093⟩⟩,⟨⟨(R Z590 u44 44),Z4124,(R (R Z7739 u98 98) u99 99),(R Z590 u44 44)⟩,⟨Z1404,Z5047,Z1404,Z1404⟩,⟨(R u104 Z2494 104),(R Z6092 u116 116),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3253 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1875 38),Z5210,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2727 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,(R Z7000 u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,(R (R Z7054 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4424,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1942 38),Z5293,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2781,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z264,Z3762,(R Z7253 u98 98),Z264⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨(R u108 Z2165 108),Z5507,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2968,(R Z6555 u98 98),Z2968,Z2968⟩⟩,⟨⟨Z472,Z3990,(R (R (R Z7523 u24 24) u88 88) u98 98),Z472⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4919,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2355,(R Z5978 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R Z6723 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4184,Z7806,Z669⟩,⟨(R u94 Z1478 94),Z5075,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2538 113),(R Z6135 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z6895,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7093 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),Z4492,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2007 104),Z5312,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2820 63),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3823,Z7294,(R Z298 u102 102)⟩,⟨Z1076,Z4764,Z1076,Z1076⟩,⟨(R u108 Z2219 108),Z5702,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3004 90),(R Z6587 u99 99),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4040,(R (R Z7555 u24 24) u88 88),(R u90 Z504 90)⟩,⟨(R u90 Z1338 90),Z4949,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2378,(R Z6008 u68 68),Z2378,Z2378⟩,⟨Z3209,(R (R Z6755 u68 68) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z710,Z4234,Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5100,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6174,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3335,(R (R Z6932 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z146,Z3651,Z7159,Z146⟩,⟨Z941,Z4638,Z941,Z941⟩,⟨Z2087,Z5399,Z2087,Z2087⟩,⟨Z2859,(R Z6438 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3864,Z7387,(R u79 Z340 79)⟩,⟨Z1121,Z4795,Z1121,Z1121⟩,⟨(R u108 Z2287 108),Z5843,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3050 127),Z6624,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4096,(R Z7656 u99 99),(R u79 Z556 79)⟩,⟨Z1387,Z4998,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4282,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1736 u36 36),Z5189,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,Z6211,Z2669,Z2669⟩,⟨Z3417,(R Z6968 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3718,(R (R (R Z7206 u24 24) u88 88) u99 99),(R u1 Z213 1)⟩,⟨Z973,Z4692,Z973,Z973⟩,⟨Z2133,Z5451,Z2133,Z2133⟩,⟨(R u49 Z2927 49),Z6478,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3902,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u1 Z415 1)⟩,⟨(R Z1180 u88 88),Z4887,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,Z5883,Z2338,Z2338⟩,⟨(R u108 Z3107 108),Z6695,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4130,(R Z7746 u98 98),(R u108 Z607 108)⟩,⟨Z1414,Z5053,Z1414,Z1414⟩,⟨(R u49 Z2511 49),Z6102,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z6847 u68 68) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,Z4340,Z758,Z758⟩,⟨Z1887,Z5220,Z1887,Z1887⟩,⟨(R u113 Z2738 113),(R Z6283 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3488,Z7012,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z7024 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4350,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),Z5243,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6302,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R Z7213 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z984,Z4704,Z984,Z984⟩,⟨Z2142,Z5487,Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6490,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3955,(R (R Z7499 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R Z1256 u26 26),Z4901,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2343,(R Z5955 u68 68),Z2343,Z2343⟩,⟨Z3124,(R Z6708 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4158,(R (R Z7763 u98 98) u116 116),(R u15 Z622 15)⟩,⟨Z1428,Z5058,Z1428,Z1428⟩,⟨(R u113 Z2527 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z6873 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,Z7067,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4452,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5299,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R Z2800 u102 102),(R (R (R Z6368 u24 24) u88 88) u99 99),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z275,Z3771,Z7266,Z275⟩,⟨Z1046,Z4738,Z1046,Z1046⟩,⟨(R u108 Z2174 108),Z5634,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2987 u26 26),(R Z6562 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4004,(R (R (R Z7530 u24 24) u88 88) u98 98),(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),Z4929,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,(R (R Z5990 u68 68) u98 98),Z2360,Z2360⟩,⟨Z3175,(R Z6731 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R Z694 u30 30),Z4202,(R Z7815 u116 116),(R Z694 u30 30)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5083,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2544 49),Z6146,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u96 96),(R (R Z6903 u24 24) u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3618,Z7117,(R (R Z87 u68 68) u98 98)⟩,⟨(R u90 Z905 90),Z4504,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z2064 104),Z5326,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2829,(R (R Z6399 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R (R Z7308 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4772,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5818,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u90 Z3010 90),(R Z6595 u99 99),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4052,(R (R (R Z7564 u24 24) u88 88) u116 116),(R u15 Z519 15)⟩,⟨Z1355,Z4959,Z1355,Z1355⟩,⟨Z2390,(R (R Z6020 u68 68) u116 116),Z2390,Z2390⟩,⟨Z3215,(R Z6762 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z715,Z4240,Z715,Z715⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5136,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u49 Z2598 49),Z6188,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z6945,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3682,(R Z7171 u116 116),(R Z165 u36 36)⟩,⟨Z952,Z4656,Z952,Z952⟩,⟨Z2105,Z5405,Z2105,Z2105⟩,⟨(R (R Z2882 u24 24) u40 40),Z6448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3875,(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z374 u24 24)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4809,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2312,Z5850,Z2312,Z2312⟩,⟨(R u127 Z3062 127),(R Z6662 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z573,Z4112,(R Z7682 u116 116),Z573⟩,⟨Z1393,Z5032,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6064 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4298,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5195,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R Z6222 u116 116),Z2700,Z2700⟩,⟨Z3436,Z6980,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7033,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4358,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),Z5251,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2761 38),(R Z6340 u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R Z7229 u99 99),(R u65 Z239 65)⟩,⟨Z998,Z4712,Z998,Z998⟩,⟨Z2146,Z5493,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3976,(R (R Z7504 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u90 Z1264 90),Z4906,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2348,(R Z5960 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3137 63),(R Z6714 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4170,(R (R Z7767 u98 98) u116 116),(R u15 Z634 15)⟩,⟨(R u90 Z1436 90),Z5067,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6881 u68 68) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R (R Z7083 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4460,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,Z5304,Z1990,Z1990⟩,⟨(R Z2804 u102 102),(R (R Z6378 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z285,Z3794,Z7279,Z285⟩,⟨Z1053,Z4748,Z1053,Z1053⟩,⟨(R Z2187 u98 98),Z5647,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2992,(R Z6568 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z491 90),Z4026,(R (R (R Z7537 u24 24) u88 88) u99 99),(R u90 Z491 90)⟩,⟨(R u90 Z1328 90),Z4935,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2364,(R (R Z5995 u68 68) u99 99),Z2364,Z2364⟩,⟨Z3194,(R Z6744 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4222,Z7839,Z702⟩,⟨(R u94 Z1535 94),Z5087,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2548 49),(R Z6158 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6913,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R (R Z7134 u98 98) u116 116),(R u1 Z92 1)⟩,⟨Z917,Z4512,Z917,Z917⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5348,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2841 127),(R Z6412 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,(R (R Z7319 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1108,Z4781,Z1108,Z1108⟩,⟨(R u108 Z2278 108),Z5824,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3023 63),Z6607,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4060,(R Z7591 u98 98),(R u79 Z539 79)⟩,⟨(R Z1366 u31 31),Z4965,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2397,(R Z6026 u68 68),Z2397,Z2397⟩,⟨Z3220,(R (R Z6776 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),Z4250,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5175,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6198 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R (R (R Z6950 u24 24) u88 88) u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3688,Z7184,(R u1 Z199 1)⟩,⟨Z964,Z4668,Z964,Z964⟩,⟨Z2110,Z5414,Z2110,Z2110⟩,⟨(R u104 Z2888 104),(R Z6458 u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3880,(R (R Z7409 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨Z3073,Z6667,Z3073,Z3073⟩⟩,⟨⟨Z586,Z4121,(R (R Z7733 u98 98) u99 99),Z586⟩,⟨(R u32 Z1401 32),Z5039,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2478 u40 40),Z6079,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R (R Z6819 u68 68) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4306,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z5205,Z1871,Z1871⟩,⟨(R u49 Z2713 49),Z6230,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3454,(R Z6997 u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R (R Z7039 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4366,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1933 38),Z5285,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2769 38),(R (R Z6354 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z261,Z3759,Z7237,Z261⟩,⟨(R (R Z1020 u68 68) u116 116),Z4724,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2156,Z5504,Z2156,Z2156⟩,⟨Z2961,(R Z6546 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z460,Z3984,(R (R Z7510 u24 24) u88 88),Z460⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4916,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2352,(R Z5970 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z6718 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4178,(R Z7792 u99 99),(R u79 Z657 79)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5071,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2535 113),(R Z6131 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R Z6891 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R (R Z7089 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z877,Z4484,Z877,Z877⟩,⟨(R Z2002 u40 40),Z5309,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z6387 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3810,Z7289,(R Z295 u102 102)⟩,⟨Z1072,Z4752,Z1072,Z1072⟩,⟨(R Z2212 u44 44),Z5689,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3001 90),(R Z6579 u99 99),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4034,(R (R Z7544 u24 24) u88 88),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4944,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u38 Z2368 38),(R Z6000 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u30 30),(R (R (R Z6750 u24 24) u68 68) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),Z4228,(R Z7852 u116 116),(R u94 Z707 94)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5096,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2572 113),Z6164,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z7148,(R u65 Z126 65)⟩,⟨Z926,Z4632,Z926,Z926⟩,⟨Z2083,Z5393,Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6426,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R Z7360 u98 98),(R u79 Z331 79)⟩,⟨Z1112,Z4786,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5838,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3037 63),(R Z6620 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4074,(R (R Z7649 u98 98) u116 116),(R u79 Z550 79)⟩,⟨Z1377,Z4988,Z1377,Z1377⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨Z3224,(R (R (R Z6793 u24 24) u68 68) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),Z4264,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2656,Z6203,Z2656,Z2656⟩,⟨Z3399,(R (R (R Z6956 u24 24) u88 88) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3706,(R (R Z7202 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨Z2125,Z5441,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6464,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3885,(R (R Z7450 u98 98) u116 116),Z406⟩,⟨(R Z1176 u88 88),Z4883,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,Z5870,Z2328,Z2328⟩,⟨(R Z3094 u44 44),(R Z6691 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4125,(R Z7742 u98 98),(R u108 Z595 108)⟩,⟨(R u32 Z1411 32),Z5050,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6095,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),(R (R Z6842 u68 68) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4320,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1879 38),Z5214,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2731 113),(R Z6255 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,(R Z7005 u99 99),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R Z7058 u98 98),(R u65 Z28 65)⟩,⟨(R Z810 u96 96),Z4440,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1943 38),Z5294,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2783,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u38 Z265 38),Z3763,(R (R Z7254 u98 98) u116 116),(R u38 Z265 38)⟩,⟨Z1025,Z4733,Z1025,Z1025⟩,⟨(R u108 Z2166 108),Z5508,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2976,(R Z6556 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z480 u26 26),Z3992,(R (R (R Z7525 u24 24) u88 88) u98 98),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4920,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2356 38),(R Z5980 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3163 127),(R Z6727 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4186,Z7807,Z671⟩,⟨(R u94 Z1481 94),Z5076,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2540 113),(R Z6136 u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z6898 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R (R Z7094 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z889 u26 26),Z4496,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2029 u99 99),Z5315,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z2821 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3826,Z7295,(R Z299 u102 102)⟩,⟨Z1082,Z4765,Z1082,Z1082⟩,⟨(R u108 Z2225 108),Z5703,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u90 Z3006 90),(R Z6588 u99 99),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z507,Z4042,(R (R Z7556 u24 24) u88 88),Z507⟩,⟨Z1341,Z4950,Z1341,Z1341⟩,⟨Z2380,(R Z6014 u68 68),Z2380,Z2380⟩,⟨Z3211,(R Z6756 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z711 94),Z4236,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5101,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R (R Z6178 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z152,Z3661,Z7162,Z152⟩,⟨Z948,Z4640,Z948,Z948⟩,⟨Z2095,Z5400,Z2095,Z2095⟩,⟨Z2860,(R Z6440 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7392 u116 116),(R u79 Z343 79)⟩,⟨(R u94 Z1122 94),Z4797,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5846,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3051 127),Z6626,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4098,Z7663,(R u79 Z557 79)⟩,⟨Z1388,Z4999,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4288,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1782,Z5190,Z1782,Z1782⟩,⟨(R Z2670 u36 36),Z6212,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3418,(R Z6972 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3719,(R (R Z7207 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z974,Z4694,Z974,Z974⟩,⟨Z2134,Z5453,Z2134,Z2134⟩,⟨(R u49 Z2929 49),Z6479,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3903,(R (R (R Z7492 u24 24) u88 88) u99 99),(R u1 Z426 1)⟩,⟨Z1181,Z4888,Z1181,Z1181⟩,⟨Z2339,Z5903,Z2339,Z2339⟩,⟨(R u108 Z3109 108),Z6696,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4138,(R Z7747 u98 98),(R u108 Z610 108)⟩,⟨(R Z1418 u26 26),Z5054,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2515 49),Z6103,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6859 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4342,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1891,Z5221,Z1891,Z1891⟩,⟨(R u113 Z2739 113),Z6292,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3489,(R Z7013 u116 116),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7026,(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4352,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1920 u102 102),Z5244,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6303,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R (R Z7214 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z985,Z4706,Z985,Z985⟩,⟨Z2143,Z5490,Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3970,(R (R Z7500 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),Z4902,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,(R Z5956 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6710,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4160,(R Z7764 u98 98),(R u15 Z630 15)⟩,⟨Z1429,Z5060,Z1429,Z1429⟩,⟨(R u113 Z2528 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7068 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4454,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5300,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2801,(R (R Z6370 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z276,Z3773,Z7268,Z276⟩,⟨Z1048,Z4739,Z1048,Z1048⟩,⟨(R u108 Z2175 108),Z5635,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2989 u26 26),(R Z6563 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4018,(R (R (R Z7533 u24 24) u88 88) u99 99),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4930,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2361,(R (R Z5991 u68 68) u98 98),Z2361,Z2361⟩,⟨Z3177,(R (R (R Z6734 u24 24) u68 68) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z695 u30 30),Z4204,Z7817,(R Z695 u30 30)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5084,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2545 49),Z6147,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z6905,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7129 u98 98),Z88⟩,⟨(R u90 Z907 90),Z4506,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z2065 104),Z5340,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2834 127),Z6402,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u15 Z309 15)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4776,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 Z2275 108),Z5819,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3012,(R Z6596 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z524 15),Z4054,(R (R (R Z7565 u24 24) u88 88) u116 116),(R u15 Z524 15)⟩,⟨Z1356,Z4962,Z1356,Z1356⟩,⟨Z2393,(R Z6022 u68 68),Z2393,Z2393⟩,⟨Z3217,(R (R (R Z6765 u24 24) u68 68) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u94 Z716 94),Z4242,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),Z5168,(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2607 49),(R Z6194 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,(R (R Z6946 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3683,Z7173,(R Z166 u36 36)⟩,⟨Z960,Z4657,Z960,Z960⟩,⟨Z2107,Z5408,Z2107,Z2107⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6454 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3876,(R (R Z7405 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4810,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2313,Z5851,Z2313,Z2313⟩,⟨(R u127 Z3063 127),(R Z6663 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z576,Z4116,Z7683,Z576⟩,⟨Z1394,Z5034,Z1394,Z1394⟩,⟨Z2454,(R Z6067 u99 99),Z2454,Z2454⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6812 u68 68),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4300,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5200,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6224 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,(R (R Z6992 u98 98) u99 99),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7034 u116 116),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4360,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1930 38),Z5254,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2765 38),Z6344,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z244,Z3742,Z7234,Z244⟩,⟨(R (R Z1017 u68 68) u88 88),Z4716,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2153,Z5495,Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R Z6538 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R (R Z7506 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1265 90),Z4908,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2349,(R Z5962 u68 68),Z2349,Z2349⟩,⟨(R u63 Z3138 63),(R Z6715 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4172,(R Z7768 u98 98),(R u79 Z645 79)⟩,⟨(R Z1445 u96 96),Z5068,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2532 113),Z6122,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z6883 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3587,(R (R (R Z7085 u24 24) u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4464,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1998 u40 40),Z5306,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2805 u102 102),(R (R Z6379 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z287,Z3797,Z7282,Z287⟩,⟨Z1064,Z4749,Z1064,Z1064⟩,⟨Z2189,Z5648,Z2189,Z2189⟩,⟨(R u90 Z2995 90),(R Z6571 u99 99),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z496,Z4028,(R (R (R Z7538 u24 24) u88 88) u99 99),Z496⟩,⟨(R u90 Z1329 90),Z4936,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u38 Z2365 38),(R (R Z5996 u68 68) u99 99),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3198,(R Z6747 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z704,Z4224,(R Z7849 u116 116),Z704⟩,⟨(R u94 Z1536 94),Z5090,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2549 49),(R Z6160 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z6914 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z7135 u98 98),(R u1 Z101 1)⟩,⟨Z922,Z4621,Z922,Z922⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5350,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2846 127),(R Z6414 u99 99),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7333 u98 98),(R u15 Z318 15)⟩,⟨Z1109,Z4782,Z1109,Z1109⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5828,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4062,(R Z7644 u98 98),(R u79 Z543 79)⟩,⟨Z1369,Z4983,Z1369,Z1369⟩,⟨(R Z2398 u102 102),(R Z6028 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3221 94),(R Z6777 u68 68),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4252,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5176,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6199 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R (R Z6951 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3697,(R Z7185 u116 116),(R u1 Z200 1)⟩,⟨Z965,Z4672,Z965,Z965⟩,⟨Z2115,Z5415,Z2115,Z2115⟩,⟨(R u104 Z2899 104),(R Z6459 u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3881,(R (R Z7410 u24 24) u88 88),(R u104 Z383 104)⟩,⟨Z1168,Z4836,Z1168,Z1168⟩,⟨Z2319,Z5863,Z2319,Z2319⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨(R Z587 u44 44),Z4122,(R (R Z7735 u98 98) u99 99),(R Z587 u44 44)⟩,⟨Z1402,Z5040,Z1402,Z1402⟩,⟨(R (R Z2479 u40 40) u44 44),Z6087,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z6825 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4308,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1873 38),Z5206,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2718 49),Z6232,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3456,(R (R Z6998 u98 98) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7047,(R u65 Z24 65)⟩,⟨(R u79 Z789 79),Z4368,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1934 38),Z5288,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),(R (R Z6355 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3760,(R Z7249 u98 98),(R u38 Z262 38)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4726,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2159 u44 44),Z5505,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R Z6547 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z463,Z3986,(R (R Z7511 u24 24) u88 88),Z463⟩,⟨(R u90 Z1316 90),Z4917,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u38 Z2353 38),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3153 127),(R Z6719 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4180,(R Z7793 u99 99),(R u79 Z659 79)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5072,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2536 113),(R Z6132 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6892 u99 99),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R Z7091 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z885 u26 26),Z4488,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2003,Z5310,Z2003,Z2003⟩,⟨(R u63 Z2814 63),(R (R Z6388 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3813,(R Z7290 u116 116),(R Z296 u102 102)⟩,⟨Z1074,Z4753,Z1074,Z1074⟩,⟨(R Z2214 u44 44),Z5690,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3002,(R Z6580 u99 99),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z501 90),Z4036,(R (R Z7545 u24 24) u88 88),(R u90 Z501 90)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4945,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2371,(R Z6006 u68 68),Z2371,Z2371⟩,⟨(R Z3203 u30 30),(R Z6752 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z708,Z4230,Z708,Z708⟩,⟨(R u94 Z1546 94),Z5098,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2574 113),Z6166,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3328,Z6928,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7150,(R u65 Z128 65)⟩,⟨Z937,Z4634,Z937,Z937⟩,⟨Z2084,Z5395,Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z6434,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R Z7361 u98 98),(R u79 Z334 79)⟩,⟨(R u94 Z1119 94),Z4792,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5839,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3045 127),Z6622,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4076,(R Z7650 u98 98),(R u79 Z551 79)⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4266,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5187,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z6204,Z2658,Z2658⟩,⟨Z3412,(R (R Z6957 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3710,(R (R Z7203 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z970,Z4688,Z970,Z970⟩,⟨Z2130,Z5447,Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z6470,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3895,(R Z7487 u116 116),(R u1 Z411 1)⟩,⟨(R Z1177 u88 88),Z4885,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,Z5871,Z2329,Z2329⟩,⟨(R Z3096 u44 44),(R Z6692 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),Z4126,(R Z7744 u98 98),(R u108 Z601 108)⟩,⟨(R u32 Z1412 32),Z5051,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6096,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3256 127),(R (R Z6844 u68 68) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4322,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z5215,Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R Z6256 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,(R Z7008 u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,Z7060,(R u65 Z29 65)⟩,⟨Z811,Z4444,Z811,Z811⟩,⟨(R u38 Z1944 38),Z5295,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2790,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u38 Z266 38),Z3764,(R Z7255 u98 98),(R u38 Z266 38)⟩,⟨Z1027,Z4734,Z1027,Z1027⟩,⟨Z2168,Z5591,Z2168,Z2168⟩,⟨Z2977,(R (R Z6558 u98 98) u116 116),Z2977,Z2977⟩⟩,⟨⟨Z481,Z3998,(R (R (R Z7527 u24 24) u88 88) u98 98),Z481⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4921,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2357 38),(R Z5982 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3164 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4188,(R Z7812 u116 116),Z689⟩,⟨(R u94 Z1482 94),Z5080,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2541,Z6138,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z6899,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7108 u98 98),(R u65 Z66 65)⟩,⟨(R u90 Z901 90),Z4498,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5320,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2823 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,Z3827,(R Z7297 u98 98),Z300⟩,⟨Z1083,Z4768,Z1083,Z1083⟩,⟨(R Z2241 u99 99),Z5705,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u90 Z3007 90),(R (R Z6591 u99 99) u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z512,Z4044,(R (R (R Z7561 u24 24) u88 88) u116 116),Z512⟩,⟨Z1343,Z4951,Z1343,Z1343⟩,⟨Z2381,(R Z6015 u68 68),Z2381,Z2381⟩,⟨(R u94 Z3212 94),(R Z6758 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z712,Z4237,Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5123,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z6179 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z158,Z3672,(R Z7167 u116 116),Z158⟩,⟨Z949,Z4644,Z949,Z949⟩,⟨Z2096,Z5401,Z2096,Z2096⟩,⟨Z2870,Z6442,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7395 u116 116),(R u79 Z346 79)⟩,⟨(R Z1125 u88 88),Z4798,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2291 108),Z5847,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3056 127),Z6628,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z562,Z4100,Z7665,Z562⟩,⟨Z1389,Z5000,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4294,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z5191,Z1783,Z1783⟩,⟨(R Z2671 u36 36),Z6218,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3420,Z6974,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3721,(R (R Z7209 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z978,Z4696,Z978,Z978⟩,⟨Z2135,Z5481,Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z6484 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3915,(R (R Z7495 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1235,Z4894,Z1235,Z1235⟩,⟨Z2340,(R Z5915 u98 98),Z2340,Z2340⟩,⟨(R u108 Z3113 108),(R Z6703 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z612 u68 68),Z4140,(R Z7755 u98 98),(R Z612 u68 68)⟩,⟨(R u90 Z1422 90),Z5055,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z6861 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4344,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z5235,Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3491,Z7014,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34980 ok34980)
