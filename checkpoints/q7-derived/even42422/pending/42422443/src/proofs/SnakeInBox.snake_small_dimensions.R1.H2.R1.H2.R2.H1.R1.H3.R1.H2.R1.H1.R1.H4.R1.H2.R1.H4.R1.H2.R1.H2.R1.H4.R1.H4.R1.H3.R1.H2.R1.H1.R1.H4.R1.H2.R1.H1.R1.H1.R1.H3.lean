import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 828755793951522858) (lf 57349)) (node (lf 51131384569877) (lf 11544059948) (lf 51131384569877) (lf 51131384569877)) (node (lf 21744091220) (lf 1135039058768003184) (lf 21744091220) (lf 21744091220)) (node (lf 7047274567) (lf 765686707470549000) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188963496839159812) (lf 3522871) (lf 1099005860212703280) (lf 1188963496839159812)) (node (lf 10773348923200854310916) (lf 1135026965952036954) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 8265123232001670463546) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 76969840869388) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3309923) (lf 8117513257211776352326) (lf 1187857)) (node (lf 59927477723179) (lf 123154966773776) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134423) (lf 76972189777932) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028083) (lf 945837291111579668) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7822122132367603810436) (lf 13087408144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134152365310100) (lf 100066027552796) (lf 134152365310100) (lf 134152365310100)) (node (lf 9298167940976811344028) (lf 7248273468) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 90167201628196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3490065) (lf 97860561813552) (lf 1597575)) (node (lf 990878240020267148) (lf 963877534318641198) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 9297996777246626889772) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 7748434226463977652232) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3260741) (lf 909824988512075826) (lf 10403029131)) (node (lf 100616656707719) (lf 6715317483540607893520) (lf 100616656707719) (lf 100616656707719)) (node (lf 1080987069898670224) (lf 138552827412566) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946257) (lf 828739301277106188) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 3457393) (lf 9003002015344788996178) (lf 79724190736521)) (node (lf 11611177100) (lf 85772107743256) (lf 11611177100) (lf 11611177100)) (node (lf 1843353) (lf 936830092729516052) (lf 1843353) (lf 1843353)) (node (lf 7986896951) (lf 909808493555843092) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 8265123215508996046876) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 990906273606893648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 7748569349845961801764) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 172037) (lf 3440927) (lf 1098979471933243440) (lf 172037)) (node (lf 1826977) (lf 963877535123947578) (lf 1826977) (lf 1826977)) (node (lf 1486246157188972619) (lf 9298239971626505338924) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9150666052579048063144) (lf 8560280116893024223240) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887652997285959254020) (lf 3211601) (lf 990893079265771576) (lf 9887652997285959254020)) (node (lf 128105521160329) (lf 1080956279210246160) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541480) (lf 1044912086612508684) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 26941189365777) (lf 95667712540696) (lf 26941189365777) (lf 26941189365777)) (node (lf 9224371956933029675210) (lf 1098968476817285156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466164280) (lf 9002920916466635718676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88520954912905) (lf 10940022812) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 954858789789138990) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 990883183661023270) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 936859778536783920) (lf 10134560903)) (node (lf 1319065) (lf 963883583041880142) (lf 1319065) (lf 1319065)) (node (lf 61028197556295) (lf 8855392014166615818286) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 9002677717688710758412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140973575) (lf 3440987) (lf 990906273405468732) (lf 1140973575)) (node (lf 129205167055019) (lf 8855220860888101011472) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443416787) (lf 74773166424072) (lf 16443416787) (lf 16443416787)) (node (lf 16443662515) (lf 6567806583544469602324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182728842672787832836) (lf 1597475) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308986035) (lf 8265123213309972791320) (lf 16308986035) (lf 16308986035)) (node (lf 12839492374438441861204) (lf 97862910705714) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615731) (lf 747687701318516772) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 107214598897718) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1135009371954053178) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 1098969576329019430) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 93465736609834) (lf 90119)) (node (lf 85837127663781805736280084) (lf 981891932693938220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595274244) (lf 7822203208151649861676) (lf 178127595274244) (lf 178127595274244)) (node (lf 6912794663) (lf 801715503818473480) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 3326265) (lf 909824986230259762) (lf 11342520453)) (node (lf 11342749829) (lf 1117024662070427760) (lf 11342749829) (lf 11342749829)) (node (lf 62128917192721) (lf 131955220676686) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 990868890009862156) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143082815497) (lf 3228009) (lf 8560226109981379395658) (lf 18143082815497)) (node (lf 59926672416805) (lf 8855364976076177129488) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 945832893937762316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 1098959680723877908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 1116999919636250640) (lf 3691192343) (lf 3691192343)) (node (lf 65424767508519) (lf 116558702215196) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826911) (lf 945864779774967878) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 9002812838871671652388) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 3277077) (lf 990889780730806320) (lf 1335443)) (node (lf 778273) (lf 1116988376039227438) (lf 778273) (lf 778273)) (node (lf 14027382921) (lf 131952938975276) (lf 14027382921) (lf 14027382921)) (node (lf 1621361844068098150) (lf 828737105475076104) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624270987) (lf 3211591) (lf 8560226096787239862322) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 7895909104260166680592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 136354475212896) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926084186193) (lf 936825693676208140) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114909770817677) (lf 3178869) (lf 1098999263142969436) (lf 114909770817677)) (node (lf 61026184060967) (lf 11275534360) (lf 61026184060967) (lf 61026184060967)) (node (lf 51133398278219) (lf 1044916484390510612) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 1044916484390223892) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 981891931351760920) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 819749701456150572) (lf 12416639145) (lf 12416639145)) (node (lf 17248821469) (lf 1098992666072973375) (lf 17248821469) (lf 17248821469)) (node (lf 140754468946140) (lf 8560235096289913225252) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 115454224334896) (lf 11074084997)) (node (lf 999887088542466190) (lf 1116999922454822970) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314800843) (lf 102266258800686) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 9003056017858387312648) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049483) (lf 3227987) (lf 8560226100085774745656) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 6715389541134645952528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 140753663492304) (lf 738671706776043540) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 1369121227842879504) (lf 102264782405656) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9224371956382669815962) (lf 1098971775352168490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 936830093601931284) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416393365) (lf 963877533110681628) (lf 12416393365) (lf 12416393365)) (node (lf 32439015923739) (lf 1135002774884286510) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 630578718649188360) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 7748434242956652068902) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 990906273405468720) (lf 13355835527)) (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 114912858300615) (lf 8855446057362144362542) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630956) (lf 8560027917512914272268) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301723143) (lf 3318163) (lf 990907372917112892) (lf 5301723143)) (node (lf 8633859947400709554314) (lf 100065222246416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704470319253) (lf 936823495659749384) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 7674611227969055965204) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187332) (lf 734172510832263184) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416606357) (lf 837761900137103388) (lf 12416606357) (lf 12416606357)) (node (lf 123709890978005) (lf 1044932977064665138) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255332411) (lf 765702100633337892) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627475) (lf 1597608) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064000028) (lf 15033761888) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 893029) (lf 9002677715489687502856) (lf 893029) (lf 893029)) (node (lf 2105597) (lf 891806189405732906) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 9002947950159027896362) (lf 1106053)) (node (lf 121506572230797) (lf 1135014320024813612) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468229558850871302) (lf 6863008545114027376684) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15638257831) (lf 936823494652854280) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3506491) (lf 1044932977064640562) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 756688309945827344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1513271053890756624) (lf 123159530176596) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040943823) (lf 801717703512834060) (lf 16040943823) (lf 16040943823))) (node (node (lf 26940249612297) (lf 3195245) (lf 9003002010946742485066) (lf 26940249612297)) (node (lf 33538124849165) (lf 9298113855443775946768) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950551) (lf 1098955282677751820) (lf 16711950551) (lf 16711950551)) (node (lf 139104664461525) (lf 7674647256766074994708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838659591) (lf 107213659242520) (lf 5838659591) (lf 5838659591)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1098987168514957382) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 891802890870947876) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3424537) (lf 101159096746032) (lf 872488965)) (node (lf 778267) (lf 13087719478) (lf 778267) (lf 778267)) (node (lf 1908945) (lf 7896161321232462676012) (lf 1908945) (lf 1908945)) (node (lf 15638257833) (lf 1044909887320457224) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3342663) (lf 9002956961756329164850) (lf 1155085)) (node (lf 92919941079177) (lf 774711504548495376) (lf 92919941079177) (lf 92919941079177)) (node (lf 12470512453668838203410) (lf 138555109113976) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129454063665) (lf 8560181039900245147660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233928) (lf 3252619) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 91277957943849737030778894) (lf 1134999475275661336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357895706) (lf 90166329212964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 8117459186528457113620) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 1008900885806055468) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1098993765584617535) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 1044925280752042020) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3309861) (lf 134148203708464) (lf 1105927)) (node (lf 6509830173) (lf 14362894422) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 123156980039726) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 6567707499954620760076) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049477) (lf 3359063) (lf 9003002001051137835064) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933397) (lf 9150593986731289870426) (lf 5704933397) (lf 5704933397)) (node (lf 7852679251) (lf 9002749779680795328532) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 119856968712216) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 114354578513968) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 945837292856688660) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6789122479188201341064) (lf 1116999920441557020) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124557991190806554) (lf 1080963977402253366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 630578721870413832) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 1044926379994873894) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 990907372917112880) (lf 7305658333200028598407)) (node (lf 1351843) (lf 1080980471888609364) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 123157516910646) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314358828) (lf 8560036924712169029644) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745239183) (lf 3473761) (lf 120953527566396) (lf 11745239183)) (node (lf 26941055131685) (lf 7600896307069098344464) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 74774039224328) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867123) (lf 765693307761541140) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525670547) (lf 107213659176976) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443138197) (lf 1080956280015552540) (lf 16443138197) (lf 16443138197)) (node (lf 121510733455517) (lf 891813887665029176) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 828752495148138532) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 123158389915744) (lf 14698373275) (lf 14698373275)) (node (lf 1507488) (lf 1008919577503727694) (lf 1507488) (lf 1507488)) (node (lf 827429) (lf 7305649318299359805448) (lf 827429) (lf 827429)) (node (lf 17248952545) (lf 93465736511530) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1044928579286925354) (lf 1597573)) (node (lf 121506572181645) (lf 878304193596047406) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843527) (lf 102266124582956) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 74774038839304) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3547567) (lf 7748524321546269409330) (lf 2885804043)) (node (lf 10847144912192639614982) (lf 8264825971336519286800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353743) (lf 119861129461846) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 8117369110137863028748) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429028706310520840) (lf 3211631) (lf 9003002014245277368400) (lf 82209907429028706310520840)) (node (lf 95119232770189) (lf 9150593946049359642640) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843413) (lf 81368088805396) (lf 1843413) (lf 1843413)) (node (lf 9298276040563618513108) (lf 801722104780570644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 12282175639) (lf 12282175639)) (node (lf 1107986675685277846) (lf 8043735265026314502172) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 90167201726500) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 945857082320945200) (lf 1409392645)) (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127557309087880) (lf 8855446056262632734764) (lf 127557309087880) (lf 127557309087880)) (node (lf 16712081641) (lf 9002920909869565952008) (lf 16712081641) (lf 16712081641))) (node (node (lf 80999653353768227677749252) (lf 3359055) (lf 1044932977333436466) (lf 80999653353768227677749252)) (node (lf 128104447402121) (lf 11275468816) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 9150548944137946316878) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991998988336) (lf 936825695555420172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 96218677297294) (lf 8264916047727113371672) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003542139083) (lf 945846088077295652) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122665) (lf 7748542319452104507412) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84122774184073) (lf 878297595318222876) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 819750800967778350) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 1098999263142838335) (lf 942183) (lf 942183)) (node (lf 974959) (lf 765703203366191142) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 990900775847247920) (lf 4764803079)) (node (lf 10805813401) (lf 16107044899) (lf 10805813401) (lf 10805813401)) (node (lf 44535523139655) (lf 7822347324439237607470) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 7748299120674179547148) (lf 16846250155) (lf 16846250155))) (node (node (lf 774704907479523466) (lf 3490135) (lf 1098987168514752572) (lf 774704907479523466)) (node (lf 129204361732267) (lf 6715398548333900709904) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 9298240000213807661152) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 7674593213570546450452) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 107212852977692) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 138548666662936) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057749) (lf 127550328922160) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018041) (lf 9003001981259928535060) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959660571) (lf 107213927809068) (lf 3959660571) (lf 3959660571)) (node (lf 137451504287898) (lf 963872586113663034) (lf 137451504287898) (lf 137451504287898)) (node (lf 1597603) (lf 6567707497755597504520) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 936839989206581286) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9739988966106397196292) (lf 3326259) (lf 1044956066809086000) (lf 9739988966106397196292)) (node (lf 1351717) (lf 1008926174237950042) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 116560715481146) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 8560054939110678544396) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3162467) (lf 134148204101692) (lf 11745222791)) (node (lf 33538124898341) (lf 113259361976336) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248672278) (lf 765688908842614796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936103172250681444) (lf 81367887380500) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14295441557) (lf 878301992559493136) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 8855211860285916020764) (lf 16443023509) (lf 16443023509)) (node (lf 139103322218653) (lf 115455096930364) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 936838887815643172) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025429) (lf 783720904101576748) (lf 33537051025429) (lf 33537051025429)) (node (lf 17181376672) (lf 1008926174573494362) (lf 17181376672) (lf 17181376672)) (node (lf 134155989721252) (lf 738665112927502344) (lf 134155989721252) (lf 134155989721252)) (node (lf 3187075) (lf 8117369126630537445418) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 936842186350624810) (lf 90117)) (node (lf 51131384569869) (lf 13087637548) (lf 51131384569869) (lf 51131384569869)) (node (lf 21743960068) (lf 1135043456814514296) (lf 21743960068) (lf 21743960068)) (node (lf 7047274535) (lf 8560054936911655288840) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3178809) (lf 134148204101680) (lf 9731907719)) (node (lf 11611218085) (lf 1080987068958376032) (lf 11611218085) (lf 11611218085)) (node (lf 62128917192783) (lf 116562057658446) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 891789696731316236) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3342691) (lf 9002956972751445442630) (lf 9346855575561)) (node (lf 59926403964941) (lf 131951059927056) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 891789698409218060) (lf 16577650887) (lf 16577650887)) (node (lf 139104664576213) (lf 990873288056373268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 927848735286345744) (lf 1237015) (lf 1237015)) (node (lf 134152767963284) (lf 9297978754052024352796) (lf 134152767963284) (lf 134152767963284)) (node (lf 1135030266232520860) (lf 7248535612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084845) (lf 1098968476816900132) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1204363) (lf 3522833) (lf 891810587452260400) (lf 1204363)) (node (lf 990879889489035404) (lf 981891932828155950) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 113261241024556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 8117369107938839773192) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3293509) (lf 9002920932959310135346) (lf 11476770955)) (node (lf 127005875364007) (lf 6862891436130552741904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 7674674273965792755724) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114908697059469) (lf 3482023) (lf 9003056058540317540434) (lf 114908697059469)) (node (lf 1433647) (lf 774711505085366296) (lf 1433647) (lf 1433647)) (node (lf 2039961) (lf 945837291984273428) (lf 2039961) (lf 2039961)) (node (lf 7986798647) (lf 936830091722719252) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 927848735823216664) (lf 14429642887) (lf 14429642887)) (node (lf 171527639580696) (lf 9298140883638609985564) (lf 171527639580696) (lf 171527639580696)) (node (lf 106390194929471084095471648) (lf 1044949469739343952) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224719069) (lf 8560226089090658467876) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 303109) (lf 3473695) (lf 108856349261872) (lf 303109)) (node (lf 1269911) (lf 981891933633462330) (lf 1269911) (lf 1269911)) (node (lf 1486237360290619402) (lf 9298276000423524368428) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1925227) (lf 990866692060708872) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605188) (lf 3244369) (lf 101162318004280) (lf 9887652997286160605188)) (node (lf 828755251310133384) (lf 1116985076229275664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929188018558074372242) (lf 8265123246295321624660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124957392) (lf 9003056020057410568204) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570453523) (lf 3375485) (lf 5570453523) (lf 5570453523)) (node (lf 62125695688749) (lf 7822203197156533583896) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191345281055680184474) (lf 936842187357421610) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259417144) (lf 7748569341049868779540) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805780629) (lf 13087506460) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1008901985317683246) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 6051162634893771505672) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 91266713255974) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 1044946171204288560) (lf 11208302727)) (node (lf 1319057) (lf 981897981551394894) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 9150539919346505515054) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930661) (lf 6272631652368769122316) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 3490139) (lf 1044949469739221052) (lf 3154255887)) (node (lf 129205167022219) (lf 9150368766067990708240) (lf 129205167022219) (lf 129205167022219)) (node (lf 14295916693) (lf 74773166522376) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 765693304540315668) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046451145187346) (lf 117660831105059) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16308920467) (lf 774711505353801756) (lf 16308920467) (lf 16308920467)) (node (lf 12839366271999406669852) (lf 936846585403932722) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615723) (lf 747687702123823140) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361547) (lf 107214867333178) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 13825802318) (lf 68723570745373) (lf 68723570745373)) (node (lf 860261) (lf 7748299118475156291592) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 801734195516145706) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 9002920928561263624234) (lf 155655)) (node (lf 85837127663781805736280076) (lf 1008900885470511148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 8264925065921484406828) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 828737101985349640) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 3359035) (lf 936846584397135922) (lf 10268844169)) (node (lf 15369314469) (lf 1135039060579942512) (lf 15369314469) (lf 15369314469)) (node (lf 1513271053890756686) (lf 136353267253326) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194343) (lf 1044912086343614476) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175837705) (lf 3309929) (lf 9002947967751213940810) (lf 26939175837705)) (node (lf 33538393350157) (lf 9150512881256066826256) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101255893) (lf 990868890211549196) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 801722101559345172) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 1134996725959720976) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 990900776048754758) (lf 794719) (lf 794719)) (node (lf 70926889558077) (lf 828752495416639524) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597587) (lf 3293461) (lf 1044932977064558640) (lf 1597587)) (node (lf 221207) (lf 1116999921649516590) (lf 221207) (lf 221207)) (node (lf 1908935) (lf 136350985551916) (lf 1908935) (lf 1908935)) (node (lf 1621361844068098148) (lf 9002839845076273135624) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476885643) (lf 3227975) (lf 9002947954557074407474) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 8264843985735028801552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668972429395) (lf 138553498501216) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 70926084186161) (lf 1044912086343712780) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 720655664502898824) (lf 3228021) (lf 1099005860212736104) (lf 720655664502898824)) (node (lf 61026049777679) (lf 954855490180513816) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278171) (lf 81371108990996) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880247) (lf 81371108704276) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 837764099965665324) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 990907373118521426) (lf 15101304993) (lf 15101304993)) (node (lf 139105000128732) (lf 945846088949710884) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 120952453562416) (lf 10000375941)) (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 7822257252446690033710) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1098953083654602760) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3277139) (lf 936849884811231288) (lf 86321394720901)) (node (lf 1044936279962452104) (lf 6862963493724590800912) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6241820755) (lf 8265123247394833252438) (lf 6241820755) (lf 6241820755)) (node (lf 1990771) (lf 7748371182666264117268) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660497452) (lf 113259898847256) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1810525) (lf 101159298072624) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 9002947938064399990804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715631349897) (lf 981891931620196380) (lf 101715631349897) (lf 101715631349897)) (node (lf 67623924949035) (lf 12215189558) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 7674476113383164837896) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 801732000385220646) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 1044949469739221040) (lf 11208417415)) (node (lf 319523) (lf 1135020368882270286) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 9150666020136072118318) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144620) (lf 738667311950757900) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301985295) (lf 3375457) (lf 115455969345596) (lf 5301985295)) (node (lf 8633913990596238000266) (lf 8855256889685120040976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443482325) (lf 945830694914506760) (lf 16443482325) (lf 16443482325)) (node (lf 16309182643) (lf 7748398204264028389396) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 878287698908119056) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443187379) (lf 11275567132) (lf 16443187379) (lf 16443187379)) (node (lf 139103322218715) (lf 97863783145522) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266875) (lf 7674611236765148987428) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698111123) (lf 113262785265742) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 16107503728) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 738665108900970504) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 945849385739485226) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 9002956957358282653738) (lf 1138821)) (node (lf 88521223348365) (lf 819750800632234030) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229559387742214) (lf 100067101294636) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911047) (lf 945830694041813000) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3522875) (lf 97863783120946) (lf 1138699)) (node (lf 1368103) (lf 6346364587667236257808) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 131955623329876) (lf 15101206735) (lf 15101206735)) (node (lf 16040943791) (lf 7305712370893166362636) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3244397) (lf 9003056054142271029322) (lf 44533509398537)) (node (lf 59927477723173) (lf 8855401004873196158992) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101255833) (lf 738671709124853780) (lf 15101255833) (lf 15101255833)) (node (lf 16980549861) (lf 7748434233061047418900) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 878296495538143256) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 136349911810076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 936859779543466058) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 909817289648865316) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 891813885987192880) (lf 1409359877)) (node (lf 516119) (lf 927848737836482614) (lf 516119) (lf 516119)) (node (lf 1712265) (lf 8043735273822407524396) (lf 1712265) (lf 1712265)) (node (lf 136905372803301) (lf 74774038937608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944059559947) (lf 3162443) (lf 8560280139982768406578) (lf 15944059559947)) (node (lf 128104447402149) (lf 783718703803252752) (lf 128104447402149) (lf 128104447402149)) (node (lf 12470512453668972421138) (lf 7896161339924160348238) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111225898279995991999184976) (lf 891789699281633292) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936836693155217544) (lf 3375481) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 891802892548751396) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 891794097328144404) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 92369916755996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515689) (lf 1080958479844114476) (lf 1515689) (lf 1515689)) (node (lf 876645) (lf 1098993765584724050) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 9003056033251550101540) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 909835981346619440) (lf 1006706695)) (node (lf 2214797329) (lf 14631329882) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 131953073193006) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 666609714691473420) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 1044936275868319800) (lf 6346382602072256233604)) (node (lf 90068884532266470469812234) (lf 8855211853688846254096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 9298167939321234718810) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 747678905225494548) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 11289920815357227327522) (lf 123155503644696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605909) (lf 114355585286192) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114361) (lf 9002956945263654748180) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1135007172930797622) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 9002641686692668473352) (lf 1925315) (lf 1925315)) (node (lf 1153058960071049438) (lf 91266713354278) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1122313) (lf 3227955) (lf 1044950569250865200) (lf 1122313)) (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 131953610063926) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 747674511205515276) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3490145) (lf 1098999263142838332) (lf 13892722831)) (node (lf 33538393350187) (lf 8855274904083629555728) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 1098953083654496264) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 9002776801278559600660) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321931657349) (lf 774708755769425936) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416491669) (lf 1116985077034582044) (lf 12416491669) (lf 12416491669)) (node (lf 139103053766813) (lf 936849883938816056) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 90163980402724) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 131954482937968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2097336) (lf 1080977171541786702) (lf 2097336) (lf 2097336)) (node (lf 16443580645) (lf 7748371176069194350600) (lf 16443580645) (lf 16443580645)) (node (lf 2105585) (lf 1098971775351783466) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 9003056036550084984874) (lf 1138823)) (node (lf 720662262378037388) (lf 13087653934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893165191) (lf 8264979109117012951084) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1098953083654111240) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033385995) (lf 3178821) (lf 8117459203021131530290) (lf 5033385995)) (node (lf 100617059377319) (lf 8855121781696298680336) (lf 100617059377319) (lf 100617059377319)) (node (lf 123709085573265) (lf 123159664394326) (lf 123709085573265) (lf 123709085573265)) (node (lf 8855513644349823500462) (lf 8560090967907697573900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 1044949470007853136) (lf 82209907429036952849072140)) (node (lf 11611226276) (lf 9150666003643397701648) (lf 11611226276) (lf 11611226276)) (node (lf 2040021) (lf 81370236289044) (lf 2040021) (lf 2040021)) (node (lf 2023543) (lf 9002812830075578630164) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685179542) (lf 8265096193911231774748) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 111057922941002) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 891802893421166628) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 990893079265738800) (lf 2483134469)) (node (lf 1319067) (lf 1135014320695902262) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 9150593961442522431532) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 936823496532164616) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887580933094851559428) (lf 3457359) (lf 9003056040948131495986) (lf 9887580933094851559428)) (node (lf 101716168319113) (lf 927833891879370768) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361377491) (lf 8265123242996786741326) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 9002947933666353479692) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 130853629149350) (lf 8855211858086892765208) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733373595) (lf 990882084351082532) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 8117477200926966628372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893333) (lf 878301993364799516) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 837765199477293102) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 127550597431391) (lf 942187) (lf 942187)) (node (lf 974943) (lf 91263492030502) (lf 974943) (lf 974943)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 1044943972181000240) (lf 4764852231)) (node (lf 10805813393) (lf 16107724912) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806795) (lf 8855364992568851546158) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 8117234002149041668108) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907278172292) (lf 3539287) (lf 990902974870536252) (lf 774704907278172292)) (node (lf 102815948431499) (lf 95667175669776) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852433429) (lf 630578720997998600) (lf 7852433429) (lf 7852433429)) (node (lf 16577896691) (lf 747678909252026388) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 13087604771) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 7896134288639582126104) (lf 12282388627) (lf 12282388627)) (node (lf 53332555767837) (lf 7248535600) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712016057) (lf 1044916484659019796) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107144219) (lf 95668787241006) (lf 6107144219) (lf 6107144219)) (node (lf 137451504222362) (lf 1008908582387449914) (lf 137451504222362) (lf 137451504222362)) (node (lf 8929278100447367282850) (lf 6789068426640514777096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 9002947947960004640806) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188959098322862084) (lf 3359031) (lf 120953527566384) (lf 1188959098322862084)) (node (lf 1315106069726666786) (lf 1008926176385433690) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8781650092566125297806) (lf 123157785346106) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 765688909715030028) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3195235) (lf 8560226107782356140102) (lf 13892706439)) (node (lf 24741897609229) (lf 116557896908816) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 76972189679628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724918087124272316500) (lf 891794094777827348) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312389) (lf 837748699420712976) (lf 10537312389) (lf 10537312389)) (node (lf 101167016476820) (lf 95667980976156) (lf 101167016476820) (lf 101167016476820)) (node (lf 139103053717661) (lf 120952655151164) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 945846087204601892) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477269) (lf 819749693805658147) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 1080987067146436704) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 8560090984400371990570) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 990885382684377130) (lf 155653)) (node (lf 85835946946058649289785356) (lf 927848737165393964) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 21744091140) (lf 6715398563727063498796) (lf 21744091140) (lf 21744091140)) (node (lf 7449927751) (lf 765686710691774472) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778631) (lf 3211577) (lf 7748461271151486107698) (lf 10268778631)) (node (lf 95119098552453) (lf 1117015865977405536) (lf 95119098552453) (lf 95119098552453)) (node (lf 53331750412305) (lf 117661569302606) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 936825693676109836) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 3178857) (lf 9003002008747719229510) (lf 26939175854093)) (node (lf 33538393350181) (lf 136349106503696) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 1044916484390125588) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 963877532305375248) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 909835982755938374) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084797) (lf 7305712384087305895972) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335435) (lf 3178773) (lf 936846584397054000) (lf 1335435)) (node (lf 270359) (lf 1080959575597105187) (lf 270359) (lf 270359)) (node (lf 1712327) (lf 116559775957036) (lf 1712327) (lf 1712327)) (node (lf 1621357445551800420) (lf 801715507710803976) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624254603) (lf 3342661) (lf 7748569357542543196210) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 85771570872336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 138553095848026) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 828739304498331660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 3506545) (lf 1098993765584830546) (lf 88520417976457)) (node (lf 26941189349415) (lf 783718704340123672) (lf 26941189349415) (lf 26941189349415)) (node (lf 1117015867253227672) (lf 990873288056496148) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7986667575) (lf 945837291111677972) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 963859940656201752) (lf 14429905047) (lf 14429905047)) (node (lf 171531867463704) (lf 9298167905236374257692) (lf 171531867463704) (lf 171531867463704)) (node (lf 12987084341976450596896) (lf 114356457701439) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 140754468946164) (lf 936838889694953508) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 111055640952880) (lf 9463472261)) (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 1486246156383641610) (lf 100067235512366) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7449976939) (lf 9003001974662858768392) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 3162451) (lf 1098979471933276216) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 1134999474738790416) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206032956583854226) (lf 9298140914424935563348) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140753663541456) (lf 1098955282677858316) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688721) (lf 8855220865286147522584) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 1044928579018416170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710125199416) (lf 8117504222524730900500) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 101715094446217) (lf 927848736091652124) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 1080959579355742254) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 630578717843881992) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 1098969576328527910) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 1098989367538040880) (lf 13355786375)) (node (lf 15100813457) (lf 1008919579315667022) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 9298113871936450363438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 738667307924226060) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3244381) (lf 114356457701436) (lf 5301739535)) (node (lf 6862972516324592599178) (lf 9297942718657935556624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134705007206611) (lf 891787499385962504) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880243) (lf 7305676346494193844244) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981044251920580612) (lf 136352529055779) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 783718704608559132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492372788973043740) (lf 945853783786119218) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615707) (lf 747687705345048612) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 1376291) (lf 12550643867) (lf 12550643867)) (node (lf 1423171021246398492) (lf 14228455508) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 7047258149) (lf 8117233999950018412552) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 828755793683021866) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 8560226092389193351210) (lf 155659)) (node (lf 86322065875085) (lf 1008913530458210348) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229559387799623) (lf 9150368781461153497132) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16577798375) (lf 74770817613832) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342585993) (lf 3391803) (lf 945853783786094642) (lf 11342585993)) (node (lf 15369347237) (lf 1135043458626453624) (lf 15369347237) (lf 15369347237)) (node (lf 1513262256791076880) (lf 138552290541646) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194319) (lf 76973062094860) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 3342697) (lf 8117513259410799607882) (lf 44531361882121)) (node (lf 59927477755949) (lf 9298086833846011674640) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761493) (lf 1044912086343999500) (lf 1761493) (lf 1761493)) (node (lf 16712114405) (lf 7305712375291212873748) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 119857237147676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1044943972181205062) (lf 778331) (lf 778331)) (node (lf 70926889492541) (lf 7305739405685070168100) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 97863783039024) (lf 7158066364012550996100)) (node (lf 221199) (lf 1135002774548742190) (lf 221199) (lf 221199)) (node (lf 1630345) (lf 138550008840236) (lf 1630345) (lf 1630345)) (node (lf 136905372803303) (lf 936823494652952584) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3260743) (lf 8560235103986494619698) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470404365078758055954) (lf 136355548954736) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 62129722499121) (lf 76973062193164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 3277173) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 91277957943850287122169870) (lf 1008898685709058072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 50033349713947) (lf 1098959680724262932) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781975) (lf 7674737328758622568468) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 1080971123154092056) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622839) (lf 11544100908) (lf 16711622839) (lf 16711622839)) (node (lf 141302345474257) (lf 1044950569250971730) (lf 141302345474257) (lf 141302345474257)) (node (lf 140754468896988) (lf 9002956954059747770404) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 127550328635440) (lf 11074117765)) (node (lf 2214830105) (lf 13826023502) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 8855274920576303972398) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960491) (lf 6272559594774731063308) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 3293523) (lf 9002947957855609290808) (lf 95117487743109)) (node (lf 1400875) (lf 94567664025616) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 9150566962934502342742) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986913395) (lf 8117306064141126238228) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 116558433779736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332555817045) (lf 4228350000) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018101) (lf 8117513229723985657876) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780617) (lf 1008913529384468508) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 927841590071377974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 8117197971152999383048) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 9002812839971183280166) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 114356457701424) (lf 13355901063)) (node (lf 352291) (lf 1008922875703066708) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 9298239972726016966702) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314407980) (lf 9002749775282748817420) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956875) (lf 3408225) (lf 1098993765584617532) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 9297978747454954586128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832803989) (lf 990866691188293640) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 8117333085738890510356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876947) (lf 92368640696336) (lf 10268876947) (lf 10268876947)) (node (lf 12013838485) (lf 954855490448949276) (lf 12013838485) (lf 12013838485)) (node (lf 123709890977949) (lf 97863783407666) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 8117333094534983532580) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 117660831776854) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 16644374648) (lf 516151) (lf 516151)) (node (lf 958565) (lf 6567779555349635563528) (lf 958565) (lf 958565)) (node (lf 17249018081) (lf 990885382684278826) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 990885383758381098) (lf 1204357)) (node (lf 121506840682645) (lf 878301994572759086) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504854511622) (lf 8264961094718503436332) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911015) (lf 990866690986606600) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3326269) (lf 1098976173398392882) (lf 2885787659)) (node (lf 56628540203047) (lf 6420151563962208682000) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948559) (lf 136353669906516) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 7674647252368028483596) (lf 16040911055) (lf 16040911055))) (node (node (lf 82208726765350394861289480) (lf 3260781) (lf 1098989367538319434) (lf 82208726765350394861289480)) (node (lf 59926403915789) (lf 9298140877041540218896) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040023) (lf 765693306889125908) (lf 2040023) (lf 2040023)) (node (lf 16980549845) (lf 8117369114535909539860) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893331) (lf 783715955561054232) (lf 10268893331) (lf 10268893331)) (node (lf 828762948696850582) (lf 138548935098396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 945866978798223434) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 936838887815741476) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 909828284765110320) (lf 2483101701)) (node (lf 778263) (lf 963877534855512118) (lf 778263) (lf 778263)) (node (lf 15638077577) (lf 8265096202707324796972) (lf 15638077577) (lf 15638077577)) (node (lf 16175145189) (lf 1098953083654209544) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559941) (lf 3195211) (lf 990889781804892210) (lf 15944059559941)) (node (lf 101716168335497) (lf 819747500822282256) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 8265096221399022469198) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 8560199054298754662412) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 131403384971431) (lf 6862963498122637312024) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 909817291058266148) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393833) (lf 9002902902068126203924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598996) (lf 107213659275292) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515673) (lf 1116987276863143980) (lf 1515673) (lf 1515673)) (node (lf 942181) (lf 1044956066809110620) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 1098968476817391652) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 936857579513495600) (lf 1543577607)) (node (lf 6509830169) (lf 15033720928) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 136351119769646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 7453151215494289850380) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3424599) (lf 1098979471933669432) (lf 702640716170477700)) (node (lf 102816082665643) (lf 9150359758868735950864) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852499029) (lf 9298239996915272777818) (lf 7852499029) (lf 7852499029)) (node (lf 7986896979) (lf 6567788569145960087572) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 3506559) (lf 14161436819) (lf 14161436819)) (node (lf 11289920813158002606098) (lf 131951596797976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294557) (lf 115455096930352) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 8560280123490093989908) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946378259) (lf 94569274638371) (lf 1946378259) (lf 1946378259)) (node (lf 102816283967642) (lf 12483625018) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990851) (lf 6272559592575707807752) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 891803992932794406) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 115455969345584) (lf 13745036271623)) (node (lf 1400995) (lf 1080981571400237142) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 8265123229802647207990) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 765688905688498188) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3514795) (lf 127550597431356) (lf 11745222795)) (node (lf 26941055131661) (lf 9150422809263519252496) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426781003847) (lf 666609717040283660) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867093) (lf 801722100888240148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537345173) (lf 783715955024183312) (lf 10537345173) (lf 10537345173)) (node (lf 16443187365) (lf 1134999475544096796) (lf 16443187365) (lf 16443187365)) (node (lf 139103322218709) (lf 108858027065404) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 891802890870849572) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 136352529449080) (lf 1286173) (lf 1286173)) (node (lf 17181376672) (lf 1080980470076670036) (lf 17181376672) (lf 17181376672)) (node (lf 15638241445) (lf 8117306057544056471560) (lf 15638241445) (lf 15638241445)) (node (lf 2105569) (lf 6789203553321033809962) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1098971775352274986) (lf 1204359)) (node (lf 990879889489084564) (lf 927848737299611694) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909063) (lf 8855274919476792344620) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 801715504489578504) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3195205) (lf 891810590002561074) (lf 5033517067)) (node (lf 96218610196615) (lf 756690508969115664) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079633) (lf 131955757547606) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 801717706734059532) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 9003056057440805912656) (lf 82209907429036952849072136)) (node (lf 95119165653132) (lf 9298239956233342550032) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745049) (lf 891794096455729172) (lf 1745049) (lf 1745049)) (node (lf 8121147479) (lf 7674674278363839266836) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 10200834072) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 9298113862040845713436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450695248) (lf 1098989367538212938) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792889672121417788) (lf 9002902910864219226148) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 106501) (lf 3359007) (lf 1044936275599491120) (lf 106501)) (node (lf 1319063) (lf 13087752250) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 9298167914032467279916) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145129) (lf 8117513223126915891208) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887652990688889487364) (lf 3490127) (lf 1098976173398786098) (lf 9887652990688889487364)) (node (lf 128105521160357) (lf 954855489643642896) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410953375891) (lf 9150593980134220103758) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279994892218925104) (lf 8117513225325939146764) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 130853629149326) (lf 9150359763266782461976) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003407855819) (lf 1044925280483532836) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 8560199058696801173524) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715094462601) (lf 837759151358033948) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 11678318638) (lf 12416524441) (lf 12416524441)) (node (lf 13060808272824844976162) (lf 1099005860212703327) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 909407) (lf 891803990382477350) (lf 909407) (lf 909407)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 108858899480624) (lf 4765048839)) (node (lf 1319069) (lf 16644595832) (lf 1319069) (lf 1319069)) (node (lf 61028331806791) (lf 7896161322331974303790) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930667) (lf 8559955859918876213260) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907479523460) (lf 3359067) (lf 111057922768956) (lf 774704907479523460)) (node (lf 129205167038635) (lf 7822203192758487072784) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308438262509879316) (lf 666607518017028104) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846332147) (lf 9002758786880050085908) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496389) (lf 107214061027363) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308953267) (lf 8043735262827291246616) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057693) (lf 134148203995184) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 9003056024455457079316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959644171) (lf 107214062026798) (lf 3959644171) (lf 3959644171)) (node (lf 33539064438813) (lf 1080966176425508922) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 666607515668217864) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 9002956955159259398182) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1188963496369373188) (lf 3424567) (lf 1098999263142838320) (lf 1188963496369373188)) (node (lf 10773348923200854310916) (lf 1080983770423492698) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092566125265038) (lf 131953878499386) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960527) (lf 801717702841729036) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892968591) (lf 3228003) (lf 936857581392625734) (lf 13892968591)) (node (lf 59926403964965) (lf 117657408552976) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134471) (lf 801717703714160652) (lf 14430134471) (lf 14430134471)) (node (lf 13724936101522781798484) (lf 909808493555744788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670533) (lf 837759150552727568) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152768077988) (lf 7822203199355556839452) (lf 134152768077988) (lf 134152768077988)) (node (lf 1135030266232520916) (lf 127550328660028) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 990882084149395492) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 878301994438541356) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 1117015864165466208) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 765686706665242632) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 801734199408476202) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 1044928579018129450) (lf 286725)) (node (lf 85837127537679366701088780) (lf 963877534184423468) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 178127595274244) (lf 95669054717996) (lf 178127595274244) (lf 178127595274244)) (node (lf 7986798663) (lf 9002776794681489833992) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342520455) (lf 3277113) (lf 891810587452342322) (lf 11342520455)) (node (lf 125905692598437) (lf 1135030264486920288) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843434513) (lf 123159127523406) (lf 62127843434513) (lf 62127843434513)) (node (lf 110620845065368920025317422) (lf 945832893065068556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898509) (lf 3211625) (lf 1098987168515063878) (lf 44531361898509)) (node (lf 26941055082509) (lf 138548129792016) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 936825694683004940) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 81371108605972) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910023) (lf 1080971122617221136) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 113260167282716) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232471708) (lf 936857580520210502) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732019261) (lf 8560090981101837107236) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1597579) (lf 3195157) (lf 945853783786012720) (lf 1597579)) (node (lf 270351) (lf 1080971124630487086) (lf 270351) (lf 270351)) (node (lf 15638077639) (lf 123156845821996) (lf 15638077639) (lf 15638077639)) (node (lf 1621361843598311524) (lf 9002812823478508863496) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476787339) (lf 3162439) (lf 8117504239017405317170) (lf 11476787339)) (node (lf 8486322024707362447522) (lf 7822122127965194256400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 131956428636256) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695729) (lf 891789696731414540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697043081) (lf 3539313) (lf 9003056064037875679324) (lf 114908697043081)) (node (lf 26941189316623) (lf 837761899868667928) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794139) (lf 990873288258060308) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 990873288056471572) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 963877532842246168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515703) (lf 783720904437121068) (lf 1515703) (lf 1515703)) (node (lf 15101305041) (lf 114356457824336) (lf 15101305041) (lf 15101305041)) (node (lf 1153060609606975708) (lf 9002947946860493013028) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 114354578489392) (lf 10000343173)) (node (lf 1237135) (lf 1080971125435793466) (lf 1237135) (lf 1237135)) (node (lf 1486246157188947978) (lf 7822239238048180518958) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8255283307) (lf 1044909887589253128) (lf 8255283307) (lf 8255283307))) (node (node (lf 95117487743115) (lf 3195219) (lf 7748569360841078079544) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 6420241635954756255760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 8855446078252865290324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 738671705970737172) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 100065759117336) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029609626) (lf 93465736896554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130805) (lf 8560226080294565445652) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268876937) (lf 954870333855924252) (lf 10268876937) (lf 10268876937)) (node (lf 67624059232307) (lf 1116988376374771758) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 6567671468958578475016) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 801731997163995174) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 945870276460675120) (lf 11208351879)) (node (lf 1843361) (lf 1080977167783411747) (lf 1843361) (lf 1843361)) (node (lf 100949364644900102929432590) (lf 9298140893534214635566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 738667308729532428) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3277149) (lf 1098992666072973372) (lf 5301723147)) (node (lf 8633913991695816810658) (lf 6863008529720864587792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510330785941) (lf 909801897895477256) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315731) (lf 7453250299084138692628) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 878285499884830736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416606373) (lf 819747501627588636) (lf 12416606373) (lf 12416606373)) (node (lf 12839492374438441811996) (lf 990889780932476978) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615675) (lf 765702099828031524) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 1376419) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114716) (lf 14362673238) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852630117) (lf 666607518889443336) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 93462515286058) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260681) (lf 936842188229836842) (lf 9518673074317735018500)) (node (lf 121506572230805) (lf 1116987273641295907) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468220762757849094) (lf 9297942734051098345516) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15638257863) (lf 891787497708060680) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342651529) (lf 3440955) (lf 990889780730888242) (lf 11342651529)) (node (lf 15369281669) (lf 5756068777307456864272) (lf 15369281669) (lf 15369281669)) (node (lf 1513271052884099088) (lf 117661971955796) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 1098955282677366796) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398541) (lf 3178861) (lf 9002956974950468698186) (lf 44533509398541)) (node (lf 59926672416781) (lf 8855391997673941401616) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843415) (lf 76973062479884) (lf 1843415) (lf 1843415)) (node (lf 16712114389) (lf 7453286327881157722132) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838659603) (lf 878287699444989976) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 123155772080156) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 108858899685446) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 8560118002699601379364) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3375385) (lf 1098976173398310960) (lf 1089541)) (node (lf 516123) (lf 878304194132918326) (lf 516123) (lf 516123)) (node (lf 15637995657) (lf 8265069181109560524844) (lf 15637995657) (lf 15637995657)) (node (lf 16175145191) (lf 990866690986704904) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3293511) (lf 945853785531105330) (lf 13624500363)) (node (lf 101716168335525) (lf 9297861653864642740240) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470512451469814947858) (lf 138554572243056) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 70926084153393) (lf 1098955282677465100) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 936836693155233932) (lf 3309941) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 91277957943850287122137102) (lf 1080956279747117080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 90164181729316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 7748524305053594992660) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 1116999920173121560) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639145) (lf 927836092513239084) (lf 12416639145) (lf 12416639145)) (node (lf 9445746397716005126304) (lf 115455969452114) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056887) (lf 990882085223497764) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 7248248880) (lf 11074183301)) (node (lf 2214830097) (lf 14228676692) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 116559910174766) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266859) (lf 666609713886167052) (lf 8255266859) (lf 8255266859))) (node (node (lf 95118293082253) (lf 3424597) (lf 990893080339775544) (lf 95118293082253)) (node (lf 32438747504683) (lf 7600833256674315042832) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852433491) (lf 9298140915524447191126) (lf 7852433491) (lf 7852433491)) (node (lf 8255348851) (lf 738671709997269012) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 1369155862660497424) (lf 117657945423896) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 68725987057755) (lf 108858027065392) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 8560235087493820203028) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416393353) (lf 1080971123422527516) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550600218) (lf 1008906383364194358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 990883183661121574) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 1098992666072973360) (lf 13356032135)) (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 116560447045686) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590572) (lf 747674507984289804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956871) (lf 3440993) (lf 1044956066809086012) (lf 9731956871)) (node (lf 1417261) (lf 102264245534736) (lf 1417261) (lf 1417261)) (node (lf 16443416725) (lf 1044909887320743944) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 8560054943508725055508) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 92369916657680) (lf 10537312403) (lf 10537312403)) (node (lf 16443138213) (lf 1008898685977493532) (lf 16443138213) (lf 16443138213)) (node (lf 139103053766869) (lf 1098976173398679602) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 765702103854563364) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 119859855032410) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 16912810108) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 738665109706276872) (lf 7852564517) (lf 7852564517)) (node (lf 2105593) (lf 1044928579018031146) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 9003001993354556440618) (lf 1335429)) (node (lf 121506840682637) (lf 837765199141748782) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430101703) (lf 9297978762848117375020) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 1044909887320358920) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3350935) (lf 7453376416366379712562) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 83572547584016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448465) (lf 138552693194836) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 7748434228663000907788) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907356971112272592904) (lf 3309933) (lf 9002956978249003581520) (lf 82209907356971112272592904)) (node (lf 59927477723149) (lf 8855446040869469945872) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761433) (lf 81370236190740) (lf 1761433) (lf 1761433)) (node (lf 16443547861) (lf 8560090972305744085012) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 10268893319) (lf 10268893319)) (node (lf 1107986675685277862) (lf 7896134290838605381660) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 990902975072010314) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 1044925280483246116) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 73733) (lf 3391773) (lf 936849882931986480) (lf 73733)) (node (lf 778255) (lf 1008913531129298998) (lf 778255) (lf 778255)) (node (lf 1908873) (lf 9298122878036193493036) (lf 1908873) (lf 1908873)) (node (lf 15638241449) (lf 9002902895471056437256) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 3244363) (lf 9003001997752602951730) (lf 24740957921293)) (node (lf 128105521160359) (lf 837761899331797008) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 8043744299713359953998) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225344864161882050265136) (lf 8560226075896518934540) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971407) (lf 94568200896536) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 936838888822538276) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440295481) (lf 7674755343157132083220) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428900450345598984) (lf 783715955829489692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2039993) (lf 1135001675372658732) (lf 2039993) (lf 2039993)) (node (lf 876647) (lf 120953527591004) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 765703200144965670) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 945864778902454320) (lf 2617319431)) (node (lf 6509830161) (lf 15033983072) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 138550143057966) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 7674512144379207122956) (lf 16846250187) (lf 16846250187))) (node (node (lf 774698310208405636) (lf 3473751) (lf 108858899480636) (lf 774698310208405636)) (node (lf 96218878664843) (lf 9297933711458680799248) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241820693) (lf 9150666047623862812768) (lf 6241820693) (lf 6241820693)) (node (lf 8255332403) (lf 747678906030800916) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920815357025861650) (lf 136349643374616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 120952655151152) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 990873289130475540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378251) (lf 94569275613228) (lf 1946378251) (lf 1946378251)) (node (lf 137451504287914) (lf 954865386858905658) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990819) (lf 666607514862911496) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 8560226090190170095654) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 1098993765584617520) (lf 13745036271621)) (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 113262180548666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 765688906493804556) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3539297) (lf 1099005860212703292) (lf 13892706443)) (node (lf 59926672416811) (lf 9297996761853464100880) (lf 59926672416811) (lf 59926672416811)) (node (lf 47834326425623) (lf 738667311078342668) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389332) (lf 828743699055116308) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268876933) (lf 878297594512916496) (lf 10268876933) (lf 10268876933)) (node (lf 16443187349) (lf 94568469331996) (lf 16443187349) (lf 16443187349)) (node (lf 123709890928797) (lf 114355585286204) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315739) (lf 909817289648767012) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 138551552704636) (lf 15944730714125) (lf 15944730714125)) (node (lf 2097312) (lf 1135023665605214292) (lf 2097312) (lf 2097312)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 801734196187250730) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 828760191729549360) (lf 1335431)) (node (lf 990879889489084556) (lf 954858784151683107) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430036103) (lf 9150422824656682041388) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 7674647250169005228040) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3227973) (lf 7674755359649806499890) (lf 9597722763)) (node (lf 127005338443943) (lf 6420169578360718196752) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206673) (lf 136353804124246) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 9002812825677532119052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 1098992666073202768) (lf 82209907429036952849055752)) (node (lf 11611226252) (lf 756690509505986584) (lf 11611226252) (lf 11611226252)) (node (lf 2040033) (lf 909808494965243924) (lf 2040033) (lf 2040033)) (node (lf 8121147447) (lf 891794094777925652) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 10939990040) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600452128) (lf 945870277333106768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792886373586534460) (lf 909817291930681380) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 101162317971504) (lf 2483200005)) (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 58829979607051) (lf 9150666019036560490540) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712016041) (lf 9002956938666584981512) (lf 16712016041) (lf 16712016041))) (node (node (lf 9887652997286160605194) (lf 3178833) (lf 936849882932019256) (lf 9887652997286160605194)) (node (lf 128104447385737) (lf 1008898685172187152) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929206034056162730178) (lf 9150666037728258162766) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731804368) (lf 9002956940865608237068) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 130853629116558) (lf 9297933715856727310360) (lf 130853629116558) (lf 130853629116558)) (node (lf 120410684874907) (lf 90167202013220) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515448) (lf 909808495837659156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893321) (lf 878304192388087836) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 927837192024866862) (lf 16711622825) (lf 16711622825)) (node (lf 1892581) (lf 134148204101727) (lf 1892581) (lf 1892581)) (node (lf 909375) (lf 936839987327270950) (lf 909375) (lf 909375)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 1098987168514752560) (lf 9597689991)) (node (lf 15100813469) (lf 16913031292) (lf 15100813469) (lf 15100813469)) (node (lf 44535523106831) (lf 8265096203806836424750) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722712109) (lf 666609717912698892) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 3391835) (lf 1098989367538040892) (lf 1171471)) (node (lf 102816082649227) (lf 8264925050528321617936) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832804051) (lf 738665112055087112) (lf 14832804051) (lf 14832804051)) (node (lf 16443662547) (lf 765693303735009300) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 107214866432035) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 8043744270026546003992) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556701) (lf 97860763222066) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 1098959680724369428) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 100066832859171) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 1116994973444538426) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 7453151213295266594824) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 9003001991155533185062) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188963496839159814) (lf 3506487) (lf 127550597431344) (lf 1188963496839159814)) (node (lf 1315106069256880132) (lf 1117012567442522202) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 138550948364346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960495) (lf 828739301008605196) (lf 7449960495) (lf 7449960495))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 9002947965552190685254) (lf 7600842263877932630150)) (node (lf 33538124898317) (lf 119856431841296) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650899) (lf 801717705861644300) (lf 16577650899) (lf 16577650899)) (node (lf 13724936103172250566740) (lf 936830091722620948) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295474325) (lf 878304191582781456) (lf 14295474325) (lf 14295474325)) (node (lf 134152768077972) (lf 8855220867485170778140) (lf 134152768077972) (lf 134152768077972)) (node (lf 1008927827197329564) (lf 127550328922172) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 1044925280483147812) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 878304193461829676) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 1117024660258488432) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 6567806576947399835656) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 9002812842170206535722) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p30726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b643f88d991ea236243ec93910f949ae34786c0a4d3079410d52678df649962039263914624ba930c13b2475497e13083f6a4bb20ac497525b80de186c211525981f203d401652578032171406e52558b9a0084154419983320e62929cf03209607f474444c387fe130a914c271009248a42df80dca4a309c430891db00220aaa927c1d9041108963ef858f2492129446e88df129e251c47588d30b42089427c524d8fbe156c91f924b84a223dc104883b913220ea924c1df0eda129429752478eea0f5a2d2c58b0b49491634586890bb5490e4778937927224da91fc58b04a2156c2d04de5819e08826e6d23f1b9a08041018dc09b9b37940fe8dcca4831844320523f9bba37240ff8e2ea47b3d642689120a47701040b2923990c6101a261c6eb098548de3f287a4a46b3c2426890768987055426152338b9a008415552318092018c0484867912e219a917c14b098948b600c8021012148ae00e8090a453018c15552278b2a165c25f52258c3218543e9522385aa0f5a1aac26f06a9488612c81d0a43f0c3418b8e64a43b0ffc0a584c2a4371dd41ec51b78fca46da1fac7e907e948661ff84c2a42f242c408c8e9102145b682f906508b241ba434d16d10d14856071832ea427079410f52118cb602bc175520f84b6033c097520d84ba0fc2905d20b1cf639dc17b8eac9cf744bc1798e7aa41739d474083011d1944fe185913ea413178c313520786761a5e34b86930bb54816136809505a547ee18191faa407178c20352018fb21e6a8ffc03d081147f6136809d05a510262f48408a3f717a4325826d012a00f416988610811228e47488a2905723a4415514b83fe23f68c791b310c72294416c8971059207e30d914a8e431fd48da418d8fd21ea208ec48904ae1f842c5867b07de038c1e188eb11e2253c491883d10d2253440f892123ee0cbc08d811d0d721aec166860300ae0254018864b0bbe0b4c432886311d224c440288fd10b2003c2de8299031a1c8411c87c103a61d7c1ed51f98fea099c1fb51f78cf60fbc1a280e30659247e4a28947123d47d63f483f6a3e719ec33286b8a3e3162c3f084890b4547be13183f68f5b033c06487ad00ce00b28f6c5e9080947ae0868b008503179c01a8280a34f02548d351e98bce1e44337429184ca0a423a5c74b0eae1f4a8f3c09d05a121c649f8870a3cb309c3328caaa3c717a42f6911ea3c30554263438b87da0e2a8efc037080a01e48eec80d1139476e2fa80dca3b300dc20251d787f601a407e8422a3ab17d48e9c31923a3013406e51cf814a113a8e6c02d03c2092257cc48909062be28e5c94f10d147262c585a3040e471e4768837928e20da3b7c7710ede176a8e2c263052303c409840dd84e20a4206cc0d900260372154c2730551470e0528450a29709cc8a5413384c604ca8e0c1db0a6111ee2cc80fd08f546fe0528452896f1ddc25b854491e723d447951bd84c604c28ddc04b22d600b28dcc77d236f1a243e951b584ce0fe2111c0f104c604aa110c2210476088a8d0c5bd234219ba8d9c4db0276059a8d8c5e504fd46be304805d082546b603d91ab909620364a0880ca3531a3c362428184d20c4c14051a78062043405e51a58ff2226a8d1c5bd2343243c49f88f8a33f09a401d831505014676324866aa337034c10682130491466620291978cde465644f89139262244a8c8c7910df921868c888609007200c49686fca3271cc40d28398916722cc8c8c93f113509f601e826d05f617c413e518f8bda01048c6c4db0811462e269813d02cd46262f78280a30f094411c85a1107a253c475518582ce213e4278829923620a28c1c1b70e86460641988f5127545fe34686c4a2fb08fc11e833f0f9e0e6a8bdc68f067d45de1f681890e3e0e343a1887b129e24ca3aac75506120c1c6e847559b860c3c6fc47498146034a364c7490eaa1f4a338c3fd22ed19b633885b30cd91b0e36187c70d9145e6324866ea2ef196c0578450a2eb3c241b78ef4a2e71df41eb516f8b6e1892003c007000a45ba8b5c147028a092242ad16b10a911ee34c847aa263166434c847e9edb0c047b647ad841a084c0648249028a44c23d5c7ab0f861eb2898c27301aa00b41068213226145c6001915ea2df1b4c1aa485f8b3211ea404c80910bd22be47488aea2b34564430516d929e2472453c93f11651fe63fc88a6a2d724fc4825169927e21828b3c8a9116945960cd82489113202444448cb9006232a8b1c00122c3180420849078c4e1ff63fe890690eb200c43a48a98ffa22a28afc64908894576337915b9166456649f890e90af250442b51578fba1cfa8aac93f10a9454e43991519262218a8a7c6030c4d068e478819f9246207a0cec19f034600b20cbc1a1033a00b20cac197032a00b28a6c77303ce15128a5c06f0555452612e83f6a28f222c4a7894285af1f1c16b833ca28b450c73a83151fe1450e184830705e239ea8a0ce651f020c0c7b3513f861e0bd480450d38d621ab4869513d83c6079c229513b8f921f1c1fd83fd08fd44e62f0873b0ded43ce134827ca1db294c2528a50a1bf1f0c0f283d88a530ffc1fe90df21da43cc2948a52a26f44dc35686a5209944de82786b121e944d689a902d0d6242e289ac6ad0d4a40aa899c067226301ac124512f862e0c341808e74a25b0c0418683131ecd) (ReplayFast.packedGroup 6 0x4b2612f92c8a6131fd42d75307808e0184016530580c20242981d24924b54c061228130a5ff106c23c52fd906e082a97dc1f107b14be606f8806a5ef235447752f581ca046a968d2c1080d4ab60728822a5371f9c94d42d5a55a0b541fb823b047e4b42979c23f07ed200646888eb0b49061e3f991ee830b061c0c2835510ea2002978c15903694b2e0ec92ca83c707840f1802ca5970f8496552ef84c647d2421c19f10854b8e33d80e311d623c48e5819f124247dc971811aa5db1f143e587a8a5d71ca43e952e98d0a1192372c6e50fa54b9e12e92e58fe60fda909c25d24254b8e18186b8a5c31ff442552df8f8e0cfa96ec03d01814b6e21982c8a5b31964176468387c21a0a96bc63d24d54b562ae87db0b454b4e3f4925ea55b0b543e187c707b60914956411d868a0472968d2ad259f1f341ed52cd83b24b2e3b383cea5931fc42d751658b2e4592363c7f30d8d05ae0b9816b00594b1e3fa92b4a58b169493b81b6a4cf1f8493391f0a5871ff4488481d816e2072349c339067e1a4c17552c190a6229240ec34701c60b3c08d91f7239620720e8c24703a14afe0cb839aa57b03ac23352bb8aba4a2295cc77f0a914ade31e86c6a56b09841de83f8a51309442448347016e47c494488f1045a067c08d52b3819a031c01651878a92151c25a85868d071d9c0ec83eb0aba1f6c128858b11d623b44458837125a0f3c1e6820904161e743cd9187012a192c369813b0cd6243c8b4887111f20b441aa87230d0623fa958c87111f20d54391867711fd4a4633c9290a55f012c06a52ad85aa0cf2148c08d05214aae41b883e92971e7441dc83b12954aa60468132a54f18f436152a583be14c2951c2cd06394a8603182a8a53f499c2d1529d8c220aa294dc25f0af216ba94cc1e70a8d4a5e33c8464a52710b4098528984a24a4a943d2890d71254e3b389530cf60b3c196c91d2396222c943832c8f6307c43bf85468d7b105c23c46b78d7a1ec435b529581e20cf2949d1f1238e082a948c0e508c94a3e0ec820aa51b029406d528b8ee6151a944d2830b494a1e11683cea50b076c3b284a50a5d4a0e4798924a5031a6419e432f8d0a0cba93fc8cb114149d63b2852ea4cf1e74924c92d11d9487e451884490cf219c4235215900e23aa901c25d07f1018602f80610491249e11c89029047046c35c8823124d47ce06991e7803602428e4c5ed24cd470648d85bca36f1d9449151b38d1a1b1a8d8c7db234f157492d519b92421ae28c4c89311ed461e3cd85e70f391eb602587aca2ef012c8cd514b8b16461a73dc27324e9089638e822492af09448e44955861639ea2d0c7df0b41254e3ec91f292a30e848bb494f8b1a49224a6c03724051dc63b891b6928f0c4c90f494587de48524a0c041229524fe32891e692730c0c8d349318fe61b12491c58d238123d63f891b491d300fc8c448e384d246c244cc04123650cb61f7832c85a709b416942d184da0b422d1c58b0b450e361f6838c853309ac14c429784d60a5a197c3ef065d0cc61f7833084ff09a413f427b84d209ea1abc26f06ad0d4e13783528a63163429844658b221192420c8991081224e44c88929103226444048239132208a11cc8f5047120e647a8838917b23d445e489791ea238a410c8f5104120ce47a8832801f225c0074895912e2252437c89710dd214e44b88529037225c40d4813912e204a43cc89710f120164748804903323a440c48cd91d22332490c923124122ee49188ba919f24e446748d592722352496c9471289237e4a388de911b251c44648ff929e23fa403c94f100d23764a788dc91a3253c46848b9929e22e2445c94f111521ee4a7887a9237246c49648e79236239a443c91b110d239649888e4918724c446148b7926222da436c93110d9205e49888168d0f250434348c192822302442c941110923e649f88f88fef24fc3fb48c5927e23123e0c9570f8124664a887c0920725543e0490192a61f0247fc94d0f811a1e48c86868b7b23fc2de48fb91f616f247cc8f90b79211e48185bc908b24042de4239908a08e2421c843047121064238238907b210411c4807907a08e2007c807001d2016402800e9003200400747ff8ffe003a3fdc7fb001d1fde3fb800e87a30fac1e843cd87d60f321e7c3eb079d14be2c6852e89f3163c27c44fb8b1e13ea233c59108cd496e2c585a08b3b162c2ce459f8b16167a914c2b1245149461599250a4630ac4918522f87fe48ba8f8c25723e147f632891fca39f0ff48e751e18dd647828dfc3fd237d470e1fe91c2896f165425b514d8ae6453223fc59908fd0b9613a82e485d309d417442e784ea0b9a2a0c5950a8111561fe8454889f0ff4227444d87fa113223cc59908f111de2cc847688fb166423e44bf87fe12fa155c27305550a9e13982a6855b09cc15642eb84ea0baa263c3ff098d13061ff84c0854b09cc15245098b2e142216bc0f505ad0d9613b836485db09d4176442387f6108a228c3fd08a1114e1fe8452898b0ffc26245498b2a15222a2c5950a89150e2ca85428a8f16542a3513d87fa44f22d7c5930b5d48ce1fd925aa44f0ffc913521184ea48422ecc5d9246549f612e91f4a4f704c403382a8a4f306d493bc8ef106324e44185275854a0aac30a833ca4e73e0c3c78f7c907f20fc11c52718082101a937d23902cd)) (q (ReplayFast.packedGroup 6 0x51969888624a7f7053c9fd546380ba0a5aa30c31511d1206604b86491031517e3b98540a8bb0ba42e482a8a8b7196c22952e18bbe504497090f2a8b306a429254578216420aa2ac57d03ce161aa29c1e70a91457e04b915ea8a3180402c8410a89f50640fe892f1056462a902c64b06064812a26c38f0555512e3ba87a4a89318043134857a88a43ca3fdc8570ff550ee38987a4a6b71cc49ad515d812e19248ae844485b70b6c0f683d490b3050c1ab943b21e50d3614b834d10da2162a23c02301b5511642b884aa88714cc917544186ae22641f086fca87f1e0c3c4943d91fe24cc3a1543b90e22122a1cc1430db212c2a1bd3cf120550d60068356a8670d1414b543192362452423c35710f2211aa17c5c10ba21c62a16c809114950ae2dc8354a853228c8c75427a2aa0a5aa12c1b12475508e325866aa843006c06b541f802a008c06a541d8a92160aa0dc64b0cde0f848fe541989a646463689190a82f1cec37d54158c020164312807b090e1042a09c02306c9504630086a50c49503e3009170a81b01ec90b8624a817210446d937ea2e31ac4312516788b245c48b39162a813241431254078c021892961c5df0c021a9431292c30cd52c2622c8b08a80b1b7c90c53e1a7c209faa01c5d105d950068ee8406a7ff00dc20391dd00f54ff62f692d180864b429fdc4e12431219e40188ac8ca3194443391fca7f300dc452889d10261ff403e83a124114f2600880dc91af0b9c9e482e4917722ec46b53f7a30206d29fac533097d498626d9260a7e7016403e53f1902a02e29f7c6df029613a490c52d1a5a209fa9f6c059036201f29f5c0a305d94fa62e485fb2386115c20853e7812a02f29f2c7fd0c494f8e22b9160a7c321449efc8a308094f7642888a323b14f6e32d80af05d94f663538624a7af192c47c53d58ca211129e9c8cb11594f468d5807ca79f16440758238a79b22a43fd48cd919a21429e5c61b00de0ab29e4c5c900360ab29e3c01b01a920664248851109a229c40c8913088a02f4243866aa78b180420653c38a6646fa9e0c09d0ca2111a9dfc09701814ef636f8718a77705543758364a54702c495153b9922619a29dbc5df0d4e19aa8ccc5e923314ed61e2864b24094ece05182e4a76318049d7c05908254eb63009208a75713f490e53a98db2050c25753a78da61bea936c72503260e3493684faa74b1b7c91753a387d61d9c47f53a180861004960d2c121e54e7e13a827306751ba63f992b48dcb1ba4372539d8ece1e729cdc33d067e0b6414f85daa73308fc42f53978fee20940b252e981d64ba29cac7c50f9e1b029c9c71d031613ea99cc25701ca4ce42d2539184c20fc29c7c057006e01f48ee8402a6671f6c999538d81da03bc01643cd83b21d9c1e6530984ce4c2297ac257090a4bd21c6c72503260e329c5c26326f70efc9bd53898f8e4522966c3e3059e4b3260ec3e307c230729c3c55d04154dfe0c5871d09f14dc68fc8be897e347e49b5937117d12dbe3b383eb0fb22dbc5e78bf1259a1c7c446859126fd4e161a886ef07014dc69c083b504c64df49b89383a6d62ca29c0c26307e14dfe33c8918a6fb0edc9bdc7ef07f1252e1f0894aa6e34dc49b58beca6e3098c1f893710fb6098c078937505264dac1cf83a7179609540c4936510fe23cc41985a5036e120403991c4a6ef462492d5371a6ee4dc29bcc5a526ca220644088f6a6ef098c3ea83f6a6e3098c078937505264dc41d383f086b7065c016835b07314dd619f87c707ed4dce1af83d8a6e34dac078826307ee1f1c19f9373103e4d3c3f792e525de32c49b88c8d090632ba9b9d36b04c60fdc3f792ef26e54dc612a85a511de21f49b85373890209542d288ef10fa300c9b8d36517a54dbe00880daa377028c13a91baa6db028c06d536b84c64da61d983f0a6cf155c2aa8cc8a6ab0e849aa53658742062438f838ca6c74d8c18a830f1efd4d8e74583091cd14d867d8907f060e3b028f2d1e5194d4d7e2728548a6bb19943cf535b834a14229acc255036d4d5e38e873ea6ab06249a8414f82a6053c12453538972160a9a8c7df258b09549624cd78022006c06d4cbf83ca092265ec56d0b5d2c660f283da96172c2c66b8b1b090a32fa585cb0b0912121c65e4b0b9632120c585534f8d3203f423e46f7a4c61bda9a6cf731d020bec7f3532b83264caa989d31308094a963b692a4a6934d24582534b83ca486a9a4cca9091232b29a3d2d5268b068c08d48439086046a9a1c04501a548562c5818b242a16929a0c05705314cb634c932ca67f128494080fd0d32484499ec42508fd4cee0db883310fd4c969928208a673119499bc8bb11e1466e2ac919aa66b0d1c5da5333a4b649243cd47c191021f0294fc7db253d4cc692c833ea65f0ffc1fe8542a65b03f419f532b8e4a0e2a994c47b24224a02411c7d9049e199405b8822a64f091442f5319875e0fe43e287c726314c9641c8890a64719ec1498944929707643b3894b04154aae9558208a33719941a384890fb647c493388f10f6a466a98fc04b01a514c61e7931f0a614c861f5888b100e0f340c1835107314c7e44b8890a63b09142a3531b8ffa23ea98cc29b067e091c1cd528181fa4a0298bc0bd1036229298ac80510c94c4e31393118ffa2272987c0730526187c164530d811a04c2985c1710a49) (ReplayFast.packedGroup 6 0x17743e68367074e42441ec86d302764ac417386fb06ae23ac34c85a316dd0f261b98f291afe35f41b3909102761b4c325826d0d561ab426d80410f1e1e0c8c7889b114a21c495888f9105a52cc1ab88eb106a1c8c44c81650792168c4818189041608e40828ad08f170f2ca70878b2a3953862f985f71f611e2e1e5878b051618dc7d8478b8f9a1f1c3d283cb2a3e1e2ca70914929f51e2e3e687c70f4a0f2ca8f95231f6a2ecca8f87c70ce647e41fb8263176e2ec4558878b0f2647c4244952591e2248435955238f9a1f1c3d287c0aa4350a443b551fa1ea17d47cc551d8f8e0fca1e5c7c707960fcaa8dc3350d355466078825b0261545e14585f8aa2b0c94a8843cb87660f2aa89c0a301ad53f611d8245025553e68fc84a0a8130f6c58c81ed01b50f2ea7c94fd07963e947cc85c10bba2eb4a7f82f31ede53ac0518f6505d2180c191950f1bf25264a889155068e5022a88c0372953015ca4c94a900f5543e093804501ad54360858ab0aa0b096c10d43cb879653f63588bea87970f2ca7cc6a717d5509623591c287971f343e385f70f4a0f2ca1287c729f20d9ca3454e18f8e5382a7cd4e118020f7c5ee54e1a29253e2a12c3730bee177487290f91e56010426d8407113622748aa87fd284a3f4c30194fd06861892a12c3731e5601042ee85f721f2136c20388a11236226c4388d831b0219cc14994e1284a424c369813b2a090f2e3e687c70bee1e943e083caaa17010426d86d3239154260c592c48f831f343e38bb70f822eaca7794f48f830f848a48b62879743945d985bf0bee43e41b98f2b0082177426d8407113645542e086af07963f4ca7e8323068a1a6c24b8ab087970dcc79585f721f2360c6c085dd0ce60a4ca7594e1201250945d5909307961b4c26d804123921cd43e094acaa0f21c41ab5505a3920d5c1aa86fd0e721c7ca5687670f8151a63e687c728d1540e369813b06ad53862e0836729c15406a328404a9ff53fc186830b1cd553fe733830f1f3153f6a4c94c51c66017421490d6a9d717042df94eaa9f730041f18b70a9f30d1c1fb8263158a0f8c54e54f78c924662a7ac36707b153ce12d812aa9e304eca5954ef84760fdaa76c8ff12661cfa956c0571136229444e915510261ff495654eb866a0aa400d82e8a9c31f341eb83d9066a522e05582e8a8d30fdca26c23b07b150962e185bf071e513400e8364a007400c18682f3201d400e87282f720051eb613987ac90b31b6442c53fb8bc65092913d22727f54e6e34b939aa42b095490a52e3868e4b8aa0bc5e1282d1336266948aa89f1f5ca3453dd8bce513a9ecc5df27b14d8e2f493dca673121499c5361a6c64d829aec7d926b94e1e128938692a70f7c4a9496fa9c225baa74c5e90801269e12889a6a68b095c9a253a18be24e82a5bc551296d539e01f827ea4e3178c938546184d25182a72c03d080d50462ef9410a2f317a48bc53cf87de4f3a9dac30127694d9e2a89366a5770f8c95d52858aaa4a122d0c58b0b4153663ef8950a99717c4a72546b86065362150c1a105414eae346946a879b0f841e653a589c64eaa65ec25f19794b5612892d4927f09b449f48e984d223a28a6c049299513a627493a48b2b16548a654e580861012a71c23b048a04baa70c34113ad537e2f191d8a9bb1a9c5d954db97c612145f454d9812a535e32582d0a9ab14cc22954d3808609faa68c60b0c1a1f4a1c5c71f07154b262b692c8a99f028c04f833ca99b008c00a8129042e0352a65c2bf23b553260f38544a98f1f3c3e686ed248901a6034824885430a841cd4f5589aa136c7aa43ad875a0ee415354c58c060a5a2ccc59901e609224d3c55124b526964d289a70bb5530e34885daa68b0d140718489268a47c2a60c6650fb21ae2a5fc0e5090e19e423354bd8dc21c62056c0ad0a76114aa5dc0a305d50f063f783c0a96f076ca5b54b984a20822a5bc251041552d63ef9356a9671b4c1aa48018fbe0954400937ea963153c5ac5185807e461413f4b9b89d615fa5cccb99173552be4578850a7db00cc9f644d389a61beaa45c2010f26522aa56c041080e226c438813b06aa4d9491d54ab913e244c33354a9a2aa202aa53c26d05e60c9449f54a581460ba2a51c813116145c62f29170a9434c6c31253d784da177c9eb522789c2489a988c1430db2211a904d31124110d36192834ca93f050c1ab549d88b25232a4dc7810b0152663018057052d525e453889b0809525601e80c12927206c4528404a9234a0c35c548f8be209eaa46c05d0c121042a45c6d124ba462aa44c255290f1f7c92d9485a4861d0aa41c18b04aa1f6c93c925a9193192446488cb116e22842238003081152062e082eaa8ff015c3fb480390062282a3ec5ed247551ee17780c0a8f302bc32d845488c713dc27a846308c2249a074c48316a9039e07380e90fed51de49b8742a4bb497437e51e1a3c213c2a3ac7e1091247c4a39d2830d7551c640b87fe973b22944098b9d27e550ce19282968f931f2412083f6a44f1b7c9135415829613028f0c3ff23c14ab6312943300f52e7644e87fd114a204c44d87f90c025054a2880590c4a01ec33c834704a64ab23cfc7db0f3d2e665ce854f173151be3bf81f107b551b636b876706ad0f0613083c107f151ae24a847ca8d3162c2ac86f50b42490c39f54678802))) (q (q (ReplayFast.packedGroup 6 0x528e0c984f8a8c751dc34954458766547299ccab12a1936961cf83f295630ecc1f9409b84aa1f8486993791b4a026c1a38ab50312215c7eb94a92669026e12a87e10b4a23ac45c858b156227545d4933901ca52fc1f6818910ae3f5c403936100ba4cd403b813901361feaa1dc7c7074e0fca925c48517e5460692585a2959f12245674c39a30230e2567c483159d4de655d8347175d4ac655f834717614a3e12a8253157d434e86992b0a383471c92d519f8fbe2ffa8c1c0592762528c03d5181962e0d04634511b955a0d045bf510980ca11e2571c343068e2b8a56fcadf068e0d146054adf95be0d0c56850fdaa3e4d826d2c48304aa369287dc359243543461158956a19306241c5500d84a20f749474fd98fbe3f5e12a93789d6f1f842d24eb5831206d2758d1c10df939e62b585469ce30164723ce6d280d380e8b581a69b9f1c7c1d087429b4b1f84a9285a483af4d740eb4c4182a20922436c71f0312460a42bc48326a921363ca879121a110563c188fe8793182420a427b83e207a426241d78792550c13481d70792550c13d8c288f1706dc8c0873e8c9f24148aa9360869306941cd427b84d21f1c13d83f30f8e4ad434c834900e6115c31b85dd056a0ebc1df94fb18821e2c32786ad0d4e3f5c75b919f10921fe4453948d22be43ec23791088f171204249943b068a2a4c9aa8ad08c9f1774327803b21e621243fc878b021e2b323c5c4571fb2523421690fc8c9f3b043588eb8869318dc13c83b3059509ee31b85c10bba16fc34d83230f160d2435686a704f60ad419a87210c9e467c424916928d61284806464f89423ada13dc5dd04f600ec6e7919e84f7177475b8e7108523ac413d944526c10d263c585c10b7e1a6c19186370f8e09e42ee867310ae0b1439083f9066a092ca59803b21e62124426884b22d221b43fe8349021e0414250911b2192369c6d2900f0d5e025449f82d10b6e193c3138737120623cc45e85a508ca30ba42bc3230c6e0ad442b803b0bba43cc6e7c851114653aa42bc5dd1d8239cc3588eb908523acc42b95408f1717042df869b064618dc13c85dd058e0cd43c586a71b9e2124426916910da380c73c864b1d691e2e2e085bf0d360c8c2ee94631c8e43cc426886d069253e43c554eb8bba1012701c323066a0d24a35810b1c0552ce76086b108663ae26e7d0f3233e00d46e74eb5a8d624fc16894b31d69518e01a803b1ba150ee599935518154e263e687c70f514b0602192c09c8f1ac4a938e4690af010c42b53618c12518a960d2c12995075e3e391ef03ad4d763e391ee8eab1f343e3943a83af0f24aa181d704d22eca0ebd35d0be65434191827903ae0c248a18307068e4d84a7586b11ce63ae4a8884330ea9075e3e383f326ba1c4c9c495352a1a1a642ee83b523f2075a9aec7c707e61774a8686990f9a1f1c8fc83f722921e94130826917662d8c0ebc3b7074e075a134c30506120c1c75641d784d22ac45d7954517622c8c5db827b176a2ea407287e10aba21441f6818926aa452c03b807503aa075c40252498aba4b54924935caa8b2ac42438baeaa871f1c8a480d8aa6b2a741a38b62aa1b2f14a868bb2a3af48cc8eb8338963731ac1a08b1aa1a72b0c1a38bfe957b0d1c55e50c9a1a6432c35390c89cd754d4735554180ba5312a9fc0a501ad2f165e2834706862acaa9ecc930cca325aa9dc06f055147768ee8080872301ac1c855398cca2fbaa9bc0570f8139ae7b782f51cd551de07a947690ab180ca4c88550c4954d618782f71cc53dae7d282f71ed5528630194a0aa671c7ca274bc595820d045e254a9806652a2a98d11d0d4e447aa96c80b00f53d1ea968f46aa5f3d547ae552d8d621ab47ad4f479e921a9c7a351a3a34619a2a95c71f0312249aa94c7df04aa1692a93c113159950b6a169270aa471d9447f5521a32a1022a8fc85d115e46ba1c8c391055554365588345174d3e8ea8686ad1f4554367d886b11f493e8e3538fa2a9f730141a28ac8a9c301649ff54b381261142a3bc0a306714cd693c85a4a5634cd456a52178c0618927d3c247025539b690b807a9cd3098c1fc4d7d8866447a620cad5183b0d146064b798aee12823c5ceb9021638ea355c49702610f2e01180d287931f1c1e5878b07e61f343e383c90be617dc7cb830d0d560fdc8a4823b16f230743898c40983b30741b583d88d570f241d985f70be63e5c3568fa3061a1f1c1fb914904c60364734950d086637da1e4c7cd0f8e1e941e48d7d061a39b43558fa718811aae3e687c70f4a0f246be8e6d061a0e7c35686ab077e47e41fb83af04963e9c6218c3d182e030c2d24fa78f223e9a7e8c71f0e85030e477871f28ed02fe0618003017d3e9e31b8fb29cdb0c345d9830d0f8e1ab45db87911f663e9c1fb914904c6036421a8e6d2a1a37ea6bec3c91f2e35f47e894fe8f8300dc3e04fd18f8e0fdc8a4826301b135fe90f918e9afb30a43568b6f88623e523e0c07b0e4747748ec43c98f9a1f1c3d2828b07911bee92185a4879317d42e0837307920c3c18682f71d5643dc794900729760d9c1e190910cbb1b4c09d952106ad0f263e085f521ee2ecc2fa83731e521f1c1fb82630476092c8a491f90bba19cc35686ab176e1e3c3c1918f1136228448d83c90cba17d480394eb1fa209ac43883731e52136c6bf8d7d0b82) (ReplayFast.packedGroup 6 0x23aaa1dc38f0595469e3eb91a68daf1b5c96553cf905a24329e3c04501a94e1e051831aa6ef1ac4356912aa6bb447c2d39128a67324b43cb4c41988200b2573c7cd15ce1d54922532b8fbe5212987c155098948860ba922090730d6441c83d8879301741e45303847616ba61cc31b07ee028c11d8c38a603005c01280d4a5631ac4a6c52a180224f1a93cc6d3293d2abe1018aaea49705bc10d51478f9a1f3c950511b81d60cc2620c7d1029a3102871c28306410e761cc82b5073940360558af69fa3052c0c04fa7a1ca1a9c87144b989721522758c0f308f112e62a384b90b0d39a6077807098731f341ec8af696e318049ec4b458992161a150c2a106b52c368c483d095ef19541764af184b6033c0954aed847a3e9a573c705246d2aee11e9568863b09d4138831c9553155c6514aa78bd21f02551c65308a12a862c184f0953b028404f8248931b4c0c55c498ba4fa036204dc7c724be026a4bfc0a1265525ee32a82e8884710e428b842292db02ac1244969841a036a480c23b260120e6121839881374d7404d476b80260ba23b4c02303011d1627584df298d1aae1d092b083ab08f4987409b83aa283404d8341152d119e2ae92cd0e8a224418788392019026e04d81d5152a28341a39549168907560ea8a0d08ce1aaa3a2c3e3259a1b5e8a3939c8d57075404d8c5488cf0d0458242958ab653ea0ead1f903aa4bbc506938706821f1c14a8ab1157d0a5635581d5270e026c93e8a0d06821f1c1f9829507662a7214ac7c707e60e7ca1d87df04aa162c3468781141a0d040eb867308ce53bc1d98abb12da2ad455b82cf03b2062414a46ab83aa026c977933886bb03cc04686aa852b1c7c1f780eb279e21ac49d890306623f4439f87690ed60a542f08eb083ab4e1c0ea835d030e28341a08b0086bb075493c809b0f8e47bc61c41d5941a4e1c1a092790136075c3e381d50dae53bc0c387c722921f7c12a858b07de19cc3e78969155e2a744b58aa3248a0ecc3b383f9047a0d74550871f074254cc4808aa70e8a143455446d7a292446c5b883b31cd107569c3809b0f8e47bc3ef8255141a0d040eb87c7267253bc0ea839f07420fe411e86d715da2b9c2ae937725991b5e3e7835d073255849228351131a25fc1e6855d26ed07560eb94ef0d1a1f7c506834107de1f1c3398467287607545628b11131626345868af715da0ecc92280eb03b206241fc93f7229608ec9258b1483ab1f7c12a858b07de157492d88ef11d621f449b888b259a25ec5738af10e3e432407588ff0e7e1b5c37981d4a6731f1c99c53f78aa2076c8a5538781361f1c1f983b3177947062ae91c1270d119e3ef8466a6f31954173527981361f1c8f7955488cf09542ad846702be48fc93c830b11da08ac41b8206a49b4fdc3a1409ba49a026c34787c723f24de2958c7d725614de65588bfaa56309340af86f52ad949363e391ef288a026c8fc92b0a497152c25b513f85ee3da27ebd13f2415119e93c822b08cd026e3e391ef0135119e0af924c81870e84921409baa3a0ecc1cf95730d1e434c1d3809b165e1a643478bf315821f7c3478699064619ccab780c32aa62f42061c7df249655bc0728bd111d63f5c45c84668137283434790d30fbe1a641918673068e4de4a548ab50906095404d95470d4e030aab9d4452ae55216aa3871d290955d61d983f8aae74d740eb868f141a55cc3e3827504e64bcc19c55738d2e21fe4b8834713e521ee1c5887f10f623cc41989330b4206d426c873eaa6b54d45b850d3a1a62ffa5facc01068e2b1255ecabd17e955c631e82caaadf095c24285a4aa4b0c94603469b8b96174434d527b8c7a54920eac71f03120fbc3eb824d10f6201c47f93650716075493d556d83121c7caa552fb86c24beaab5d1d101ba012409941a187320e5c0d082a8a917522c1ec5569848e04c2987c247025d490e12a954724861f7c98754ef8f8e53bc34487cd07b20f6c13b836105d2009c92242098abe0822ab3c26f2621559612a944eaac707941ac83d8aac309cc13b8396aabf1954a52555da4861d02aadd3a30ece0f84aacc9430f35555e46f89188c17182c3205325879a0f840ec9324a9871a54a6155558f8e1a7499c55538e8a23ba87ec36107b1119e87e8466aaa31f5c37a873ea6f70e7c39051cd84ce4dea0cac19523990a4624f82908e8b24dc3a286ef26ad553e0258180a6a31f343e387a4a6330efc1f9517d875e4c6414d917ca61f3f5c9aa930f1fa12836a228bac9417282c50685daa657084406d435d86ba0e623a2c72503261f343e788d510fa1d1293cc25502be49e491f5293884a4a4a3d7c76d03be14ba205c2552a8e23bc46a88310e3a062c27d9351036a102c019807a8e8b13e499584a306a21bb23a0c7450f5e1d02807c75b07e53dae8078f6aaa9b03fc1245543aa862b32a75c0a705d14a862a482430a11403e184900e907709540c494fa84131e6c41d8208a01f403c1788fa4a4f71d8c14a8846a2874a8493d41d783ae061ca754e6ba28639aaaa5d3f70e7d53aea2294eaaa931a3c5a055478fbe1692aa2d2e701b1550e2428c22aa83008c00e80feaa4f20bc0da5525893a1b0aa7dd2790b3d53ae0eb868f175a2ae41a08bbca9b71524a5fc4df0b0d4c0e2cd94da8f3f09343eb855d26061e7aa59c49f261152a659183471521)) (q (ReplayFast.packedGroup 6 0x2314473840f1a5a575c11b8d891b0a362c474827c9043139c9174819808e019402885f5022a16442c784d509b6133c410889b0ff2103c6a288191b112086a6591ed1a76344c69c803d038e55fc67b40479a8209f402381c7104123a62739442904318dc048427d822a17d42c8858b24ca344c8c7889d1182122c3568d30846f16342c595ca822b01cc2ee87bd045208dc3d995d3008657546a494cb1a22226c45288a710a61fe46d795db04fa34ac47483470d6a249441081150622360a13ec5c70b8a16442c68047029600b404984431b3602940578d0f04fa351aaedc5910b1e014403295dcabab133caed55d3aba636ea6a0c1011a82014403295d4abbb103c6c755d58b22163c2c58d49091a22fc3fc840f1a8b36342fa8d329a8304042e185910b1e162caee84db099e35046a4848d117e23043fc889d23da00046a2840f0bea34cc68993a51a71350608085dd0b22162caea8d410809577608085dd2ba1576e203927f2bad57666db8d0f1b364f0c6d755d78b1a163c36884aaabab010c6a295d38bea34faae8c5910b16123436e84009a8b010401e85c70b8a16246868d29024a04846dd91411ab246ec8b586ad1a8a4acc17b8c28ab9f029401655cd814600b2960c58d0b1e133c36892c10811206602185c30b821774ae68d03062a523c9d088190992135426d8d851b16510c68e55cd8b1a162cadf84091136228445388e71a5a36149e18d8b2b971e3c2b055bf89aa136c6c58d1d278b071cabf52c1a4fe12aa6dec7f9081d367604f80a510bd34b62c8858d0c921102679c5910b1e4f12488c9111a5a0104ae685910b1e162c44d889d0ff223042458d9d1b7a10ac21b8cf2916322c440993eca2c7025c2214dbf808213442018db3a4fe16342c7813d095936763588d5c9b231fe49d84cf399e636446b7c059081d35262c8858b2996350636e848c922335744888d410be216442c594cb1a222274460848d068e4b02688c5910b1656fa488c5910b1a163c2c58271009e573c68889111b7a178cae58cf31aba1ac424588bf11821fe445388c5113a1014001800522c6110c6c88d9d07f60194052802d029605246d98d6f0db212ca488d5cf1a223574488914d2b9633ca488c5910b160bbc18c8d491b7e192c35685e90cd6244424555cf9aba043c01e95ceab9700dcae595cf8b22162c24688c1113a57368f68dbeab97044c6ae55c98db20d52ae3c7e907e55716018807aa5ef180c02b889b27f245549a044fb9d6e4bdc27d55c38f22179c334435d84c60d72a2dc0af28b557063f8868d0b5e08fc23e5133a2660ab2371c6e70dc61f4aadfd4cb0dba122aadec24d049e2a5a36ec8c3113d1b6e36e86db0fa556ee12783e3016e082aadcc7650aa61e5aadbc3d902ae1dfc3bc84be865f03ac19755b585060e0aad9c7ef076e480a9e7d3cf02cd02063f08080a4bb112c23f408184ae12242d2407f8102000403f456589b2463c4728564913317b444c86d324b9185e30b87d2ab631fd48a455afa73e00b492c8063067d213e2a984a5224100fe01f827f109e0582ad6d06909ae3bfaad5c67b11fd568ead1907d09b63c0a370c38306f61b841b255a98aa61bd491e55a7a0e21344781524b847e09140679505249605ec9c655a5876a480aacec7cd0f861b02ac6c62f0c6a1dbaa0cc0b1063d18ce89b904682d318cc316876e82c705a400281629c8f016435385df1c8d080e0ff82031df14f762f394189cd700e49ee49538686254a112c54d04490bee73582faaa371954a8d55858be25632abfc2192afd39e63b98e78aaf71fa455850c98742432297dc77f25f54af634292bc86931cc41a4553b8c3654eaa12c6532849118e2c88462908f09bc423541b8602506a0c2c189030945168ca8400922323044885141824e1b0a611c4370d850bee8a0959d228a0bec7464a7d9846309c2418c2894e329d453e84a514e153ee3e687cf0a12090c2a253e18ac22396472889ea4cb17c402193e0a247448c2688f5c9d973b2cac28ed09d97133c26d8eca8dff17b402084db24ca1bfa91ad57b29f648d2acdd59b17d5568e26b84d51e11185630a82a6a9231f84a48551b8c2a546aad0c5e500b246b2acfc5f50c1556768a082fd22890a56128815f0529566e5f4848317c5566626a8406a7ab02749ea559789aa4722acac26307e9564e2f68fb2ab2304f4268923aab1f17bc841558d8bd2178c7d8558b8c2a0aa2ac4c4e31fa1561e36886d31c41378eac38de3099e37a2ac3c4db09a238faac2c4d11f59560e3528e18ab031b4c37e557f8096139c7e8557d9136229c22354e1a9c23dd2abdc4db2469511e00a9446aaf31b4437e557780ae46b2ab4c5eb235b00d48d6827ea3bb476401b91dc988309dc6204fd580b2015c7ea530f8082136c8e44fbd80b2015c7de512d8dd64c3a7f8d569225a3fc417c8f80aae73f9c181904ea25f0bfc8978ff0aad33f9c82782fd1ee5555613882890059554e0af824d2a930e84ab65547802e009406d5533899e3d32a5cc1db0aa252e2a8ec5f1258153ee2678f00a5074a0c35b52878fc24a1aa48d4910b3d04b611e8247025946260a586eca01b4b548c492ca897307ac25c46fb8fbe1beca5a444d8ca611ac22647d18fa21954176900d014e0922a77c6f50ab24ccaa54c23b07f1527e02e8298a90b06ac4035321a642) (ReplayFast.packedGroup 6 0x1bbc3dd858d045208d43d9858b0dbe22d628785170a2a105c5b08cd126b61ca663a83a12a96057c5d08bf90766480a0f5c1eb005904b612284710a91011e2c8858d0b1e162c240812d1196011c6658cbb0e5213f423b84790ef71f1c9794729890204b446585910b1a162c0238cbb0b1e332c45a848b88ee11e43e78115848e1422023c12d091624442408a6d008e1ca423b84790f9a09142a4404794da04b4240811508ee29b41ff88cb008e162c64684bb14aa530a08ac77b09162444215842d19de17b426a81151b6932362c7858b1935322e23b84790f9a4c725cfc5410a861f349934b5f83e24ae2536c5910b16232c643477b919604b4023848119ee16442c6858b0a1a32d45368cc314de105c3bd91470976530a465c51f0a1e122c488858d0b1e12042908c8b199a34445af86f5199e4a6c3f38b9f02be232c1cf91b499171464287812d1222163c2408c8d0fce322a646cc9f19421bd46474c8b8ad64c0c73c477b88ee217c27e8421048a15243bbc7770ef6176a096cc8b0a1e011c1fe8c8b0b1604b4488848119ce32342c8858b190e1634651844b14aa322c09683fd008e24442c4848109fa12f429f84b509763244a6184db09aa11f46938d0b047e03cc8f5930719d9339e2c8858b190e16346518a5519ce13f425e84b50976324469c84db09aa012c6934ce78b1632362868c91099e13546d54c8b8b1e162c64d8481025a4c22465c7bb045208d43d9924c915b03cc23e412d9222122c0968533191610dc39485910b1e22b46758d89006e016420787f9113647b46d748ad9222122c09685330e52322c21b8ce7191a22b446584cf2bad339e2888ce4991b16442c7840d081e16c400095d499171ca42c8858f1b1a36b42f684cf2baa575c00093d3081d1ca6216842b19de36b4288c037097f17b4aea412d825a16342c78c98825b04b425f446f8f9e11bc284450b873e0e848c98c74825b143c286850b08962444023848b0a2214cc40c84db099e348c6d68c8b1a120ff42c58a550e5212046468417086e04b2646c58b23d610dc6754c8b8432012c2c392ef01a920662c58c908053005c01481808ed3004c3b4412d825a1422394c60d0e52176a288c4bf0892142e48885910b16321c285856b0a22320c64686f5191512fe287858d0b16328a246c4fd09be14cca6a85d1097d122e488848d0d4a178469a848b117e23043fc889d19e6463c20091ed23b21354267802f007a35046738401099e47646a38819014a0ff420084d523b2463c27e8d491a62349c6768271029601940164d498b1a163c2998c989a8f133c6c495bf19c934462c6858f0b16344466044438b2216342214d39a98611dc23e80a501f600b2246c9110bc216342c7848d007a3514aea84051b3636bc44d8d390ff236dc67985331b1e13f464c448d9222178424684cf2baa575c01b88c719e222a4679842d1b1d123668785e10b1236bc69c8db709be123426d8d2b00960864abf81a9038e070c0dd8cf1153a035408091dc891b162c2468cf69a7317842a584d51a7210026a2c03d292e09f26a0cd03085a336a673cd051b2e365467393c51a3d22d62c8858d0b1e162c66584171975122e2c8858b1a5a122c46088b48bbb0bbc06c448d8a1e3242023c9110bba011c2468d410082351426a8401113634e446295d69a8b170c2ee8db71a4e34d445f88c10ff2227467984011b16133c9d28daa9a831774aea84051a73226c44e87f9118233cc69a8db71b5e363c26a84fd19ed34d62c8858b0d4a122a698d4cb0802135469d4cf78b1e33dc6474d118a32332a67bc58f0b16146464d448d808e24442e185dd0b22162c246803d2baa101444d889d0ff2229c4608cf304fa122c3528daf1b1e366c29984fd09be12fa246c9110bba123426795d71196230e4508400888722ac3fc88b71136110c0018404891b2444023848d0a9616442c7858b118633cc67b84db231e2274460848b0d4a36bc6c784fd09be323a461c5c10bba16442c6858b11561fe446188b71136122c20286a50006110caec4cf78b8616442c58cf709161a946d78d2b274a363a67bc5c30b8217742c8858d117e2304453889d29be101400184431a8a33dc6ca93a51b0933de2e093c31b1220662168cea891b170c2ee85910b16343c352848b117e23043fc889d19e6463c20084cf1a8109f62c8858d22c5011e48885c30b82011c13e85f51a62226c4528d11114e214c2468cf119be34b402192c119ce33ac29993c31042336ca308cdc891b2274460889b114e17042ee85910b1600dcaea88191a5a1234086926519ee34e49e18d349a8b347c9e18d229a83342467a93a51a0534c62ee91d919e2337c02191ec9a2322844738d1119e233b4689c4d5046d344644d87f90b8617742c8858f006e575468884d509b636ac69393a51ade362a688c8a111ce177440c82372ba2044c6ab4819aba635240898d5a84fb1774677827d1b6a1354ae881131ab109f62ee80372baa36b42e18115104234a426d84df04f904562998d9923b2226c4538d2d1b75011e48885c30bba16246a08115008e17e402488190992135426d84cf1b6a34a46d681c7245e3f4429b9517042a4c1240cc5910b16100444e88c109161ab46ac427d8b1a163c2c58cc10a1e330a023c1150b8617742c8858f008e014403288190802226c45087f9114e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2636f84c48e031c0438485daa8e74cb43384fa7a26e3e9aa30cbc7068a2b0aa25cbe916522fb45f18bcb10ae2faaa21c7e9289550d617482e5283319641ec541386320ba29d5c2f727554f4e01e8404a78b09d403283fb008a57329d5c3250c96531400482d0a72f123c22b8670a70f14cc2c1537b876a4e429a9d3530b0d12e625c8582a64f08fc19f531da99e035a98cc04108094c5e024828301214c363698356a607178c3019500a5e74e1c19052eb86325292971c30b14f14b460fc813902cd4ae61e2943505a54a0e2f892d0a49b010426b926ea47310a4361520f81e20cfa45dc71d0316121c33c80e508ca22ec27c52098f2e247c35a43558da60d52897d23902c525569058955225d0c46188830529fd0c464a38f8106223a328f5d20929bd46d6299912ca2c7125c4564303a1063a3c1818ff29b2b13946ca51598bee037287ec6570a72114a858d45b2502113a73cc0a908da113a29dc53b041e15fa701c06706791fee19287fa9b2b1b7c29984c4877b0ef49c84d59860219bc8ac91fc841707641f0820a9a931354a724d478ba213122cbc59725d5350616694188dcb1b941b242279fca407c1e29030823f096c10e41198232089c08f4d3987da06244204d3596a603a60748b4a8cc71bcc33187969a63090c1ec4d118fde0edc1f94cf78fde4c62673d33d08f533463f983f2999f121496a4ccd8ef243f2665c7ef23dd32f62f193fe9977122494191f092db0b94053896c86a71b4c1e2835299730d1433d87e101021224a394cb78fc2020424492e2903b093c40e4cb5a25a4d6a4d0c9a1133e00b2659c1432b91327e760873b1d8932667018248991f17a42f185ed22552fe62f19592973f524c05f4b978b9217043204b618b9a171432045c78b9e171c3204b5ba48a1b023fdc7fb052d2d3e135805703624e5a53cc03903fa03024a7c5d1282524d6325866e8407080c72782011d0124465c48c970aba32421aac603070e189c482915510e20a64005835491bf013c8ed48cb84da02543fb47eda62e476238bc0a32a1d162636884b08ad315a478d84cf1e2515a626d84d12161142e3f986c08a0b157412893328a07154c4a74475847a0fe21adc8df11a504b6131930c808f1644023812d0b1a0d6c2c7850f196d11ce1d9872083df492c9074047808e1204984835a808f0d6c09680470dde1eec2c88229046a1ecc2c785690ada143c28f8521172e32cc5ad88cb197107ae0f781ea88df0114ae7444b86de0f621adc12d054316442c58c8684371fac3f28718825b011c10d874d0a060d6c23a87c70f861f142c7858b0902326c096850b04361f1c240858f0b16140c64d846f09fa11f407d835b08ee112c22484bd008e295c23a85bf054111be2c585030902011c10d87c50f861f1c23a835b0e9a163c64d812d0a2e11ca096ca5514ae1384096846f0892108438b85da88e711cc292435b8a0a1ccc23a821b0f8e011c3dd858d045208d43d9858f0b1612042818ccb082e143423e80f701f60d6c285c7e90e31141610d85050b1a163c2c58ccb0fda3332282c50f0436011c2c6858b0e9a334223ac21b0fea162c23a858d0902086c3e287c7008e1b7c2c78473199511d6281821b09021f0c3e380470dbe11d42a2824508fa163c2c584171935140e3fa821a88eb163c2c58475193616a410d412d88ee04b442f44758436011c36f87c70f8a1204239c41708df045423e421b8a0a086c023846f09d62062237c58d0a0a162c237847504361434661446f88ea12042378b9f09fa322a237c47508de0914239850b0f9613fc2a2446f88ea120423787cd096b105c23e446f8a0a086c2c58c9108ea162424084b50a8a090c23787d30a0611f23c5c7770bb611242a345058a1e11d667b821b8a0a086c2c6858f090211d465e8c9888eb086c3c585050a42141423a821b008e1bbc3dd8229046a1ecc2c78b4f1197057c9bd954a916b0e9c390478b8b1e2e2a282c58b0b1e1412398d2d30a491ca60f8877f07b11af62688dae88eb163c23a858b0a0b086c64d44758436163c28f8c9e8437086c23a850f0b1a162c28a8cd088eb086c28784170a2e132402386ef0f76163411482350f66162c5b0872926b644b48c983a917f10d6e53c8a7b0dde17cc21c851700e62d843c583a1073e31d45fc873101120d6a10dc50f08ea120410d850b0a0a11dc22483fd0e5a1c9c3988589008e1b6c079858b0a2e1af452a85da8d7b011c37787bb045208d43d9858b090217cc35f8439269201cc63886bd16a514163e585050259142e123858909021f4c20b85090a7a11da23ac7cf0436091c23a8509097a011c36f83ff01f603dc287850a8b2b0e7c1fc450b8d221a54023858b09020a8652a85db005a17cc21c808917d1086e02386ef0f761edc11482350f66162c24089110a16143c28b8515082e11e49d5847d07fa112422587cf14aa2d4c654821b0dbe176c2f9843900e61e2c1cf83a117d231c404482a0843729543e783fd26b653ec2848c710a9614ec11e819d074255b439f815902be24d45c7892d0b2a32ac3cb91e501a2086a2ebc5c70bae1c6235ec3a10f15142e24086bd1196132402386ef0f76163411482350f66162c24083fd0a1e145c28a8417116a29e46688b6108fa44b4a6185f3087201cc285878a94db17cc38c49118d2a108423e48cb808e) (ReplayFast.packedGroup 6 0x349669287870c9217a49d08ecd06de3c5413793110c0a181c47f4d318b3609043ed86ef004e174c698899b137e290c12a81db134e041447682ed106e24b4776820723f62a2a698ca8d0b36090401385d3020a0bb477683c51e2a0dbc667d3a11d9916563ed83fb07fa0ffc5af932f0a8208ec12187cb0f86142466783e1131e27442ca89c8999f1f6c524899b1482165638e818b04aa1654aa54a8d87c60f7c4df4a8b8f2e2a1e3b387651485274e07280e313a52a0e0158021004e00644d04a458cf629a251bc5f129a528be0a183c506ae454c8fe4a1188b24f4c459915e941707941ea44b38b1e16342594a0796be1612502c7db238127fe1ac8397072a1f2c69849fd9b22226a4f5c5e923b1276633d867913a7286c34c8a4c8e471c8c03e49ab8c12527a4d2c7cb0f49264e51d935b14ed251e1f683ef1429224e37489dc8bb30fec1fe85d8906b0fec1fe95ca9047095c24494908bb3125c758452d87f60ff4346849908ed09062ab95d113a5041e2b592c6820b2fc441181050482041c97389b503271fcc55841079302041c0c989cf136a1a644e2848707661c844e6924313a2091e3f783f2832726042a595b30312094c1f683850d3200842e683fb07fa0ffc8fc920d22922a0c1d987c50f861f1c1559453048e0cfc28480df13e2162caec85a311d622e440389f313d627b44f789f5252e14b44004107820e064c90683b313210906082824122fa0e9c90689b4848326ec90683b313c1064e1da920c820f4dec4c74105904626042a582410bb2064c08282d50d320fec1ff91f9020e29ac5258a3b150e03941f581d926b655b42428a7715161f8490a41078d32041c519917d13d5041e08391f9106a28dc8be89f0906b093c24292d5201a23b41668837063e02c4105410785aa28bc8be89e2820b064c2ec82d51302093c2a58699004217341fe83ff070a0fb40c491f91126041451f8a450b22039424292d511d6201c0e981db148615243e187cd15620fdc1559326820b06241f6824f0a961a640ec83e1106a29943ed914b238204140818107208e10cc706483583b206241f6824f0b2203944038239106a22441058d412595224e1278a6b14962a1c2c880e503b2121469c88f723e254a45458a8d076e33420c9c9810d32064c072937b1345064e34c88930bb20b544c0824f0a96064c9bd89b11332266c3b383e103b247e4ab683a707e626ac4d687c5264247c20c9c69911260b541fe83ff0326074c0ed81d91486266c2a487c324bd224e2c5858f0b2229944d1851314c1064e34c819311ee4dec4d189b123f2333c4d5419387da0e1416a824f0baa00842e285d30b9a0fec1ff88931082060c0c989470556264c9bd899b134a4b2c28482cd0f9e0cea4c9c9b10a2e29da4a3c5d50b8a174c2e683fb07fe4dec4d285090f8a2ac22ecc981049e1a642ea85c50ba617341fd83ff0bb22814508859101ca251c8be89fd07da47e4505848525aa23ac47b89d91a72201c4c9818303264ad450387c50a1127661fe83ff03b607645048b5f13fd251e4ec85d993021a648fc85d913e2152c4f580b7049e12141fe83ff13ee0f8c96a88ed106e082ca5b89e316be27ba2ecd0e10bb121fe4d48b5f133517664c080b703ea009c00c80d314b60d1c746866514bd0e4e8fc81f50b05090641191f92bc655ec4f88699130207d412095d9004e0064069854b2b8e1764abd92570fd2093c01085cd074e0fdc1c982ab047e251c19f867310fe52444f945d9aaf627621c9d28913e50906668957b0fd20fdc347823f04824b5c8bd87d307261762af1c7e92b8e0fdc11f95e322f649ac15b83a70bb1578e41192d305aa47e44c0854b0d32093c0158021004e00641fd83ff14b6293452b8a3d13421f84241859101ca47c41f581d9242a23dc5288d392bc34d6c518498592061c7c38e897926b62612aeec7df0b39208e411898087631fbc1d84a85873e571a411d5dd10452a0e5418a850fc22a22541c7dd0fbe2a0aaefc25d07e921fe43f8a0cabbb09741f883b313d1576e2a78a52aba3574454355d9890a1224534524387420ecc92155d593764d6c4e455d38f860fdaae8c55115014b5e01385d30f9a1dd4175833ca58f0ff41ff945ea39b19e4943482393d2208c52d90e18fe64b5a53dc4852019208e411957b14bd208e34c8a7b140629344e1834701ca121c33c882294f71f6434e917d0d320b5451e8a4d138628c41f581d90ece164407284870cf2093c8e68a7b21c147360158021004e006496391cd134254ac52e50e187c212848704a7b87fa0ffc55887c30a82155eae885570aba29eaae8c9cd0a9e272a537d5d10abe157453755d1938e15644e655cf82fe13c2ae6c56d2b9140561f0939c96c30fec21c852316c11a6634c83fb07fa03f423f4f6da02a3db47d7501585f20c4c80a55cb8d1a11daae4c1e7265d56fe90d877506e21e9aaacc0fd2261437e86f914887630ec41f9462d8b7e172c3168b5aa50b1d9494287d70dea2374aac52c9893a4b22ac9c25d0439220612a91a711024322ab6c3a719a155362af8b8ea4ff49fc258551787c21b5a36ec6dd091d2f0e5e18bfaa53f1574128929e97872afc1a28bc2aa1f06241d09358a9f72a74aa65493964a0d145485375a64e0fda123c23d048e4dd2551d32d1546524aa4bc23f0f8e0cf2a49c6710675)) (q (ReplayFast.packedGroup 6 0x14bc49688ef11aa20c41fd83ff070a4d6cab6829703164e4c25384a90366043403a810b0206452c1f787bf12ba289ca3a9491100a198c300864910890a5e4b18a4114ea04744e842338fb6496c4778831046608bc4c38cd12ada0e7c75a897884671f6c92d88f30b160fec1ff822f12ee0fbc33d8984845f098c3ed925b11de20c41fd83ff23de1f141f8839f074e06d4a4181830312142451a41dd8056008401380191342297412a8a5f0fb603a42cd858b07f60ff41ff81dd105e20c446888ef2a52496c240854b09e205fc4b3855716be4cbc2a08c8b137e090c3e589c52746142422e93931391077652f80e909920fec1ff81dd26b619fc14b817f09e2152c2b8822f0e3a2942117c3fb07fe4d6c4b087db04aa496c47789370e7e1bcc378874311aa08bc1199359036a10fc9bf8a50887f00cc2fe813d231620943fc88c511f212bc33e9451272508ce0c58a50845f1f6c12a925b11de24dc3a1873f11d6237446a88f30b1608bc4ac843f036e08cc0c586d492b309543ed925b11d6162c0da948304661b56a918a72845f4dfc539876524ea08bc481443f8066462c41488a112990a5e12a87db09920fec1ff895912ce27240c59359036a01cc0ac803309e2152c92d88ef11d6235449b88b927264dfc14b873f0e86180402c813d0de6462c30f882508721fe446288f90fee12048b08589087e039c33e84648cff095452f839f020a483433f938112d519fe4dc8967073e25643ed858b19a2273c33d8cb70102047447593a3137d07760ee839f074248344dd41dd84aa1f6c1ff867f09e2152c92d88ef126e0774a878a308cff05640bf81b5031226ea0eec2550fb6162c1ff887d03ba0a5c51881890e3e43246e79365036a1cfc137813b0bc2180c02b81590066462c27888250a96455443888f924b653144c988eb0cfe4e8a14bc6d50de21cfa0eec87d11aa09549bf81dd036a06244ee41dd84aa1f6c2c584c907fe056401984f10a96496c47588f7052e04e40b3882510e207744c781df13ba264e38f90c9261a1cfa0eec3fd07fe2d7c2b889bf12b226ec0ee947f26c90a5e46e854b006613241fe83ff24ea263c5af8571137e259c4dd93a30e86432469c9365065617f409d8053052e059c415885c931f1434539495b86b20e9c1bf459d96be292a2cac39f241903a60748a5e835b1f7c1fd83ff0e7e52d408bc71f132503a608284c90b2a03a4275859d0b360ff41ff895b0a8209041ff83fd0a8213243ed86ef0b16045c4da87c50fe606b44d789a9131e265c4d68765134e0f841f7867b11d623fc38e871f13a626620d6c7f307fe0ff42a087db0b16095492d88eb13960f840fc8a5d04aa496c47789370f8a06b4a5a873f0e3e274c4eec50d1469274e1fd83ff26b60e9c41c8a4093a30fec1ff8a1526b628820d6c7c5073e0e840d689d1143220e450a49d18f8a0fbc8a580df01d644ec51f88391465272e4e889b91396273c4b383ef0eca56aa4dac9d3156226d24e9c6ef022e26443ed81f923de2ac491689d312e2277407183ef2295274e0ac8027003206ac06a8dcc92b7166c3e1895b265e09044e98991956226424e9c7c313a62ac44fa49d38fb61bbc12a925b11de24dc4e98da50e7d274e38e871f15620fec1ff89ed26b627824b3c3fb07fe1c7438f95d492b71f343af87cb0fb6162c1fd83fd07fe074c12182450a1211fc4ad855d131e27444dc89c9138a09541f7818b0e3a1e7a4adc23b0f861d7c3778d2507f20ecc8f792e513ea26444b889b513ba09548d3895b07c2278a4adc95b023a27ca2cec6ef004e174c17789670b3a04141ba836f05d2045c54683d507ae08ec3e183f892cf1f6c2cd858b07f60ff41ff855d0aae263c4e88b5f265e150412a89bf03a6090c12287cb0ebe1f341f5847f0a1227144e4818b0e3a1e7c464c10513711e7e34294368b3b0bbc01385d3020a0ba47b6811787fa0ffc692875f0eca1d842a08a7f139626a43cf815b21b643a446484b081d3165437784eb2b92576c0ac87db07f60ff408b8a0313a6167492d848104ae09544b381871d6203a24e9d5c90fb623b4496959303ca2a2c3328a870f360f7c9738a4693370794ac94117805600840138019134205646f283fb07fa045c24095930476091423c8af925ca57644c3411782b2564c3ed825524b623c40cf88eb02b208840588de50b16074c0f28a3d13020fac4e99485022d165626484eb0b2a05fc4cd8f272b92576a4cdd5c90fb61bbc01385d314120bbc1ef810505d2564c0f28a4313361d942a782551dda496c1808a2fa67223b2504cd310442572401385d307fa0ffc6678a091b22153c7a68f3b1e2a1b645178eed020a504a667c2212b920ff41ff95db1e9a3cec6678f1506321b645178eec9a6357241b78d312bb6333a6c8ca090a9e333a698d5c9004e174c17783df020a0ba4ac981e51486153c7b64595899213bc2ca4d258a0a4ccc12a898e8b2b1f6c2cd83fb07fa0ffc2ca8f211e3e34647928f270aba155c4c7932f0a8209540e98243048a1f2c3af87cd0a1211fc4e48463138916563ed86ef0b36162c1fd83fd07fe16541208f4d1e763cc469883c31b22263c4e582550eca496c47588ed125a1e5c692830d1e0536461fd8f3107fa3cec1ff8f4d0fb61bbc2c5825107c6496c47588ed125a34943cb8765141227bc94182831d99) (ReplayFast.packedGroup 6 0x150424085d50b8a02d438c83fb07fa0ffc22d884f0f4e097c2d787c708ee293422c8825a206132c88247a794ae116c52f884f2b92150424085d50b8a02d438c8a5d07f60ff41ff8559220a448422c852d106a3ac42458a7109122602296c52d094a298a22dc5d308b514b65358a65045e298441e85171345116e2a08047090217542e280b50e3229741fd83fd07fe297c2be8a530fae1bd43b2852d094a29449ad848b0a2628c45268a8307da1c7c1d0845b29d914b6023848114ba0fec1fe83ff220636c422c8a4d0a5a122c2908a5b14a22a0c3d388d926fd15d611280b507fa0ffc5038a3c8a8308941fe83ff0aea17542e280b50e320ffc1fe884f221e150452984a5104915062ea85c5016a1c641fe884f07fe443c265857d0a8120f638f883c909f297436ac6f514bd174e11283fd07fe15d65af8a3c8a830ff41ff910d099e4442294c3fd2216169c88845038a4206021adc7e90f49089652e887f0fae1d9c2ea85c5016a1b5438c83eb07f60ffc11285292b9a293c52986f50b1a0d6c9ad8a510e3a213c28188e1112e169c2d489370f4e240c39e8a5b0ce6187c35f435b816a293c43f82250a522974ae68a5314621c7c1ad8a510a2616343eb876707d62a0c1d09551126623fc4ec92e714b514a62a089c2844b08942a08a5d10fe02d44e38105004e0f0c2e982ed0dea17542e286d50e3200ac00c83ff0a52404c2688ef326f60602294c54114ba21fc4e680b5138e1bd453787670baa171436a8719078600ac00c83fb07fe4dec0c085251a4a4d6c1e283650ad1089652b85752b9221fc2ea85c5016a1b5438c83c314ba00ac01385d307f60ffc5278a530d721bd4112810514a20bb49ad901706ca42dc1e285288aeb21fc36a8a5d016a0fec1fe83ff149e295c2be94530f9623249ad857510cd23261fe83ff016a1b542be94530f865694292486780560084013801907f60ffc9ad85091462066c4d0883d874255923cfc56f148a28721adc57b06b6140a2c2c5910f3d15060fa85d50b8a02d436a871914ba00ac00c83ff10ce15042c2887f0ece0f845298a4f107a56a494281810a26294243fc6d514bd219e52f855f149d15068fc81f50daa02d41fd83ff0b0e150499787cb0f86090c28480b524be149241eca5d016a295c52f8a4f04a253ba412c50f14a11efe2498a4c8f4f1f741fd83ff13b2240c3afc71d0e3e578452846d5aaf627a235cc54d149d15ee25294a28aeb1c7c518456f8cf21a14513454187fa0ffc2a494550a8114ae33f811c894f12241a386b888c7133c7a5445f87f60ff41ff8f391e86116479740b5816a2972205c255266902d628680b4840f4bbc25041f38bc649c4300921e816b02d452840e584c24b9205ac51d016a03943f4899081d31f7c4d340e5816a03942b7957b13dd0396072857b016a117c41782070daa1c540c5858f09e615bc0158021004e0ffc08287e90816164c2ba82670e4213c43d383a70eea251c0f980e91932077c97c445f81ca02d438a818b0af60ffc10386d5081615d439084f1073e4bc2205c7e9156227c2103d2ef0169039605a8715031615ec38e878109920fec1ff87df04aa039408085d9040e117c3df81b7036a0564278854b0b4223bc46a893726fe4e4c39f8743094e016430f85e1104a10e437e8481125e2044205445f80e61efc9ac420784aa1f7c0c5858f105e20c446888ef26fe4e4c2d09529134e14ac46489c508be20f20d9d2770b4103962bd80b504aa1f7c38a818b0b1e0fec1fe886702b2081ca948801266a23bc47580e5073e20c446a88dd03b615444ab810503664e4c3f483f5047608fc27687a72b7e1d7c3e6892308fe14bc9fb84630206260a297c3eb07de2862103c2070a5e25aa103c2550fbe062c0ed89a70aa223bc4768831106e06cc103810d10fd219e12a87df0e2a062c2c783ff09e2152c2d088ef11ee23549c980e503b6219c4ac848107f60ff406f845f08f22932072c8ef10fa23ac4b588c912b6201c07280e3138a1a644dc495b83a6077c4df921b21f60d4486489ba91930fbc464486784aa1c541ff84f10a96168447788d526fe129c47b87df0316163c0ed886712b34fdc69c83eb07de041450c895b1429219e38a83ff09e2152c264886710ff55ec4b8486784aa168447788d52726016c3c080e5150a1bec99588258bc2219c8b0456f8ade4b1a3dfc39f2b2915ee05a857b07fe1c54ae7452f89021224242852f139d1b56126825312d5045e1fd83ff0e3a045a33fc257196d19f64fe894c8cc72c643e191488aaf0ff41ff88ff27461d9450c8b5f144514be41a89c4816b147405a44a9873e10fe3f99202865f0a4c19742978b1e163453940b5816a146452b41dd87fa0ffc43f40e98766278a05aca8314be07742ae87db04a2496c476883711d6222c07480270ba60ff41ff80b5020a286c5298b5f147a0bb410592cd01620c7c501423387c2493a05ac1f50b360ffc29380b502b22a82117c3fb07fe28cc9ad8a60816b076c2ae87db04a2496c476883711ee162ca5c810507c60f8405a896514562924117898901c6047469c8a892ada28e205ac55d0fb6094492d810503b61d944778831046602d414b8189074206d214bc947142a038c8a5818b13b902d63ed855d03b6094492d88ed106e0414a5c83e30eca08cc10380b511d623748db809707c2))) (q (q (ReplayFast.packedGroup 6 0x9c413b837d06f600a427785d6894b0ecc4f3448b937a02dc4be4029ab6609dc13883b707820dec1be870f005111863e3823f07f10bf617e827304ea4e7c3bd833887fb44fc7cc42f584e209d41fe845f1cce0bd47b4445f85e20c1c73b43fd84e209d49a642fd85fa116c4fc42fd88be284c9bd899508c228a41d089db07fa09c413a83b31f16400417e90c288c3276c177845f14260ff413b802504e6005c3f783bf271625d490189b701a602dc7378ea1070e3a4222fc45f075e276a22fc27704e60e5e1cb83950f8a11d21ffc7d90cca1e621fec3ff07fa285c13b827106fa0dec22f8a2d07c226dcad9817f0bad117e38a95df25a600a222dc27104ea0c6a1ffc3b313b50ff613b8275065b0f5411d95d307ad0b3e167867b065a1ad21fdc7cb0f8a52a41ec41ef803207ba1a6c71f031220c443e8937036a432439f815927090cc62f68037070e26ac9ef885c863b0f641ea865929490a5e1d9920c84831d1c3a687d2845f0864115c0a5255d089602c8609069908762db94aa840717c40eec5e31efd06b62448acc833308fc122821c8323561c71386d91c7d063e01b9198822f15542af855b19a5041e1019252820b4c0418e40eb8a92150c3b9858681d317b42034019803233dc4f440b586320b2a015c39f19a100863ed925a8033041c00c89c3016a293c01580eb26960d4401080e914ba041401580eb0eea558c518410584aa1f7c38f818910f500ae1128a3c8033089451e802b016a00840d4801903ea0604074825514ba1f7c08283fb07fa0ffc5af8a4f0afe057c2ad8f4d0a4a133c9ad95491461041e54280ea81d3041452b4027806e1c8a010c105044a297405a802b0042009c00c83fd07fe28f4527896114ae08bc4d08b5f0d72145c52881170e3a03a44c082570b4223bc46a88cf020e13e44e1857f01aa063c0c88ebd007a02dc05987ff0fee205c44d90e9080a29e42f684dc81d303ac93e80e8820f089451e81e501d6297438e80b5045e293c46a857b21f628c2074c021003200ac01389a10116040452e851714a21c7408b80b5020a295c11786b90fbe0ffc1fe8225147a2d7c1fd89c30afe03a48808e3d11de01648ef89370bda178c39e41058a1e03ac082929b022e041c5268521138602d4527802b0042009c00c89a10302057c22f410781d60414117929b1386076c08b8a51020e0a5c52e802b0042009c00c83fb07fa1a6475884791436260406f83ef049e14844d0818b281504160828117816a140c527410581d61f9c1128a3d0eea04144e185790f5104162d380b5149e08bc2aa81f500560084013801907fe14844d0818102be3d32075ca5f045e045c075845b14ba1bd43eb822b0b2209042ea85c5016a1c641fd83ff0aa61d94adc8529020a06644a18461035903ae075845b0aa608ba0d6c75f11fd06666dc85a71b5104161fd91050b4e43fa075c0eb14ae116c52e86f5033200842e68105055a1c842ea85c5016a1c6412085290c92116c11283fb07fe06b42d390ff222e17a47ed84d104d618247a58369262242aa0d6c45b0baa171405a8719044a0fec1ff9105224248f47ef85e906d209ac3049311216d066645a811794ae03ae08281ad14ba090422d81170ab2577447789370b3603acaa883a7033103ae0d68225073e03ac92a89ff13c503ae05a859b035a0e7c0cc83fb07fe4d6c07586e90a4906661fd83ff26b6089452e80b50e361c74520835903321492075c3fb07fe06b49ad83850b3602d40759459074503ae52e87df0482116c08b85592bba23bc49b848b0e7a08ac22b879f035a0e1447588b9239623cc2c885d50b8a02d438c83fd07fe220c4429155114e07745af84a50aae240c07592e9257a1d949e089ab066112961ff83ef1b62288c25289d083bb089452e895f0a5e291c48186230c421d8c3b088fa835b2974120845b022e1564aee88ef126e23cc3ef822b0b22089451883ed0e3e20f4aa8839f020a06b44818765272207720d6c6850ade224c4cb411789162974120845b07fe0ff41128a4b16be2a042a695dd11de24dc0d6839f11aa045c2cd85d50b8a02d438c83fb0a5628ec9ad8a77094a448488b84f90b0210cc2928183244114ae1d089b1077a27da245ca5d0daa116a115c45b14ba1b542968a570456297a117c22507fa0ffc51e8b5f14a508ae52e824108b61564aee822b0d32122c11284950bb228f44b08a1b14b614ac4c0422b8a5a116c120822514ba0ff41ff8a6b147e29943eb8b5f0b161564aee8a6311de23ac47688f30eca235449b88dd125a56e42a0822f0e3a129427c822b24e915063eb83ed0e3e1cf448195510d3e0e7c6688a688a5b1efc245c3fb07fa0ffc296848b149914b622d8a5d0daa116c12085d50b8a02d438c83ff222e140e2e990ec88b702d4527425f8de61bc46bf4241816a293c12f857514ba1b5412f85d50b8a02d438c850304820ffc22d91208483089405a83fd07fe0904537859c88b7120412f85410baa171405a871908b61164281822514ba00ac00c83fd07fe132c91e81810b5e28fc5af852c8b5f0fec1ff923d038e0ff441a8477288a2d82281c5d50b8a02d438c802b00320ffc2d787a70996140c91e47a7805600641ff912109ae140c7a945af816a00ac00c83ff09aa133c26d85031e99116e1fd83ff08b61354267910088b70fec1ff882484bf) (ReplayFast.packedGroup 6 0xc1c1828ea91d5627a41638dc92796232475349e9856a39bc4f0c60313c245c24e0c309060a0bbc13489f113ea040455d890104c626b412480ef13d2517471990e521ea3f4c01a85e50c06015c73689c093eb0bbc4f9d545178927c6184830505de10b41308125030e04841fb87c708fa27a44a390dd21ca435c22c913717e527be22c8bf284c301141778bc525ca4b9c13091f2825f098c09749ed80ae01ec40988a5299527a618482f1060a40224f3c38f2795278e02b86032819278648588a32995275e022951286b34e041ac43fd8856435a1acc3fd05de274c4eb89e105960b0c318920d07e208eca7f80a30e920b94008835893c3275c4e983fd05de0224906874929fd275e4eb82ef06120c1c90680d91d59277639d8eae87fb27744eb83fc93bb275c17883092011275e9c089d693b7248c15649d9935a035a4ebc30b05e60c144eb8e6305de483406c49d793ae4e04177831101460b94a5285c9241a0fc43a49343047600441618359863a0d6415649d7a702274e6688bc493a31e3c3ca9050939f017c88449cd8bde539a258c0bd0b76190c258852708a9272e9f388cb102927263258d5882af04bca7181570ec9271e1b38320938b06c48ee416b809606e40e089ad02d60354106806083a308fc0e8463b8fd618ec93549c3a8de44b21fdc35907f507b616f81ed259e0cf20b5c017135a012c0b580d4936f430c1bc90f9136e1cec30091ea9383187c89b8624937f13cc27e93b121ad1e76035806704911b5e2f0918c83ef139ca0a405b8bda00f4369813b09b6463c4c188fd1136228412691c903ee21c448d94f106ae1bf40c487670fae1e7436b892d1196016c41f44af8da212ba4b9c03712e526f62f0914e937743e426d92829373180c95649b7884a435a4dac9b5099613547a949b5aa663d624d9c0ab049114163b383e10a09151612e926888a3114422786570a891f26094875e80d31f2403449b18f924c12120c7c9048106563e48194935f1f24a7d46c98f921b224b6c7c912d91b963e486e4935b1f2454e46e38f921b8a36dc7c90db526a63e49132934f1f24a6849a38f9232fa3afc7c90ebd053e3e4814e8e8f1f243a340618f9201824d0c7c922ed1dc63e487708de71f24379474b8f921d2a4ccc7c92371265e3e4916a8fa71f243e942498f92092205ec00d000a02f24cace6f056237224c9c5bb0b7211140048410932316ec37e498f90961ff4a0349898db20d5a4c3c5c30c811fee66685da84d709ac04e87fa930b1b449eb49838bda49824c0d42d135525f618a951c92f30e1c659497783fe49324bac041225d218e020816710c6100a4b9c10d0fd925c6369895e92df1bf42dd91e892d74bdca6f496982fe564a2a7cb070a9e2bfa4b3c18b08152596a588b508fcf15445ca854f171915462a8855d1949184e00894208b27164c3f387750c25258e3f286c48e4b1a5c43444758e4a528a1fdc3a707f620e41cc87c308e9258636985e70f22192c37e892922d221c495c44af827a1344257495f8bda13543c788030811257605b934692b71a3424a92b68237095c08d495991e602024abc8372b7501a60368068928f02bc32d82e892471f2491248fb81f600b246eccd70255236606880c90339233e13d921a9193179401a88b580b2044c736940e912f0c24a8e40018002002c0b2489380864f4451b4883827a12c243fc7730f491a16342911a90f702844b4475da3862d7a380c7cf0f8e1d72315c4e7243918a6a8f89aa8c2f18ac2d886288c27184c30b401980321c02316c0190c5921a600c933088df0064237478b80321e2a3bbc0190eed219e00c8b5a83d700640f5484f803256ba0f1c01903c520d600c924a82d300640b4482580324afa3dfc0192b191eb600c8c408f530064aaa47a780322b9a3cfc01929851d1600c87448edf0064a63476580324e323b0c019273505ae00c816a8ebf00648dd469780321a5a3a3c019260d1c8e00c92b28e1f006492246f58032481a379c0190f591ba600c876e832f00640cb419d80320672016c0190059176e00c85da8dab2b8c58d41958032533c0ca93428d7304ec36988468d33094450246518bd228422ecc5ed1a9117562f88bf88ba71fcc8d445cd8bca539a2e2c4992b8116be0238d208b3b011c6a9457b808e33a22bcc0471b4515d60238da08adf011c6b14557808e35ca2aac0471a8515060238d368a5f011c683452d808e369a295c0471b2514a60238d9e8a07011c6c344f980320c8c17e925889bb0fb4a9544a584a246020c2c26f0309119e3ed846689170f8c924445f8dbe489a22dc26d0ca10be612691a685eb4a048eb41058bd2199a014c0f310bd005e014927d002d034ea94802587420d34477401788b600a400b957b13ad005e22f8105005209c4012801705ea0be417f92ef01a6399217ad54705e9117e082845f05e60bc4252445f8052117c977897288bf00a417e81012af625ba082c02908be4bbc0828a0088bf117c177827704ea00a492382fd004a005c27c80d312fa122c1a08e7488bf09d413884dd07ba3da417785032a8e117a281c27509ba0f747f344f9a5de00a226ec4dd005256541d989b289bb0bbc012801701a613744e044a78cf61f848fb8869094d13761ee82f4894b0bf4138827304ea3dcc7b483251ec50df60238d7686f713242624029894a)) (q (ReplayFast.packedGroup 6 0x13cc9ff86d709a23ed422f8faa805f01bc217802905de0d3c218802e869f012c06b9513299e4a0404d851f094100beac282ef085e01bc0ca82b906120e3c1a3834f2a2600bc211830d1bf23ec42128f9b0c020164a03890512161fe44518411080e115c26b84a10b4e3eba211cf97084a09847c8438f86125614177842f01b201bc0ca82b900520d3c1999513005e0e3c1868df91f6210947cd918300b213cc9ff84d709b613447d78fb51f56085c22f438f9f323e5c3538b02869f00a494094f886130ae4767830d1d910c1e2128f9a80df0bbc21780d9032a0ae40148307061a3e946fc811300de2ae415b920c80df37e401b806e860f0bbc217838f01b101be7d28df902263ec47d19585087222d41a7861b00de0c2422b842309fa143428a850f060e3eaa1c7c2b9032a37bc1778029085e3e6417b8f6906661d5c76480331f2a1ab419191ed114a21bc7ca838f1bdd115627e9232832b00a45f8842f008a0bbca898195061a0bcc15c8f6e832b0ae40ca842f024e23220cacc23085e0ae47cc82f71ed2028c0228029002e0bbc0ca845501e204940419463067e00b40f487cd0ebd115615c88c9085d065615c8195086e3e5a0cac42f008a005c15c8f9905ee3da40518063005a00a41998f950d5a0bbc2ef8195020204940a7842d269e3e4430084551f2611643248a67091e22fc3fc88a7132623e222ac0a30cb648443ae8454832b10bc00b82b91f320bdc7b480a300c600a419a833305de4d0c0ca82b52419065602282ef032910be15c94fe87fb01ec3e0880b0b62509a1a7c6dd29bd0c261498ac116260b2c14d839f24da2baa183cb0f162e2b0454d8b0b099e134414d82550fbe552457543058bc6042c35893d305e32294437834e857300a418282f106120c1c75690090e2e0ae41fe842e8ebf1eb41ec442f9fa64cb408083230be210bca9b8e32885f049c21790e521ae4d8442e88af293a26ea1fec02905721c5c184830505e240241838ead0ebe38cc2f8810107f926fe02c87c0937719c486e475f866a03c4051804500c60494427875f029e3cac12c90ea85731c5c184830505e240241838ead00520bbc15c843121ca3f4c2f889d71c66015c43dc1130f810ae6218801701460ccc19a82b91c66439408985f107fb1f0402c83fc8573011415c8063268606560ca80908e2f0c24182887b1fa600a487a83230e2e38cc4d0c625068e544243dc9a106120c14178900900520c1c75682ef137638cc19990f5137e04a44e047c98f9221ec3ce49c18202568494990d6937f47144ddc335066643d42f280a3008a018c4278125026a1d7c0a78f2b21d6036c0fa84d1230909662689282832b09640ca49a186120c1417783071d5a0bc4804802906661c5c71990f501b21d5c79589a1006a238c941884909ae13443fc90f121d6085c4df845e934326ec795475781462684109806b0ebd1c5e3ab82ef06120c141789009060e1c5c7564757860a0c2487a90e500521ac418483050646010ca6589af114a180443790d7085a38cc1c7c113069d0d6612c916484c318044d74029871e061c1c789c1005209841ac82ef04c60fdc3ab94ff13e20bcc1868f6f294a028c1728b97056e27ba4f8c26129fe0d64014838f04c60fdc3ab89c105de37bc7cc82f71ed252945cb82b71ec6015c6f78101154d27be2188df91eca015c0808901063a0dac3e085ed1f690e3e0148261071e18f44fa94fe871f0e3c1ac49e188623e924e0c437005123261778f9905ee275c7b4402984c253fc1ac82ef138200a44f082f3061a3dbcaaf94a501460b942e4850b071e04a44648beb06862ef24f0c02913820984a7f835905de3e5c7cc86a705ee3da4aaf94a501460b942e4850b071e04a45f588c9858e0ebc15689a903ca335a1c7c3b3178900a64e0826129fe0d6417786c313c2240446482f3061a3dbc7d289472abe529405182e50052172418e838f058e27b68fc959a871f0e3c4d482ad04b64dba464c9c113c224041308fa30d8653fc1ac82ef1f32232417b8f6901460b9418e89e713d30b1c5f549e184c23e8c361835905de2f1416383bf075e026c9e588c905e60c347b78df91f4a3e6c4a381131f3e11dc58448c984c20bbc7cb8def1f323e547c8811305ee391c7b4916711912706219826129fe0bbc3618fa313820234092842d07ee1f1c45689e105e60c347b78fa51f36251c4f78f9e93c310b41308fa30d860bbc7cc8f9505ee3da44a3845917e5270613094ff008a0bbc4e082f3061a544c7b749c184c253fc1778f9905ee544c7b444599f2611647c849af8bc65402464c9471f25072e0e581bd1359189602b8603006e178c31242698bc651949e9426184c210c4130826906b20adc1608309060a43947198fd3006a044c4f6426986b20984134830905e20c1417790092abe52942e485c10cb21d2c320818713e909861ac83b311920c24178830506b20bbc1308269201238cc87a955f294a028c2f2850b0b920b94a86810104c6048c4d795771fa526be1c882a91346335a312c8550c4a0d04736426184d2049c13048c986120c141ac89c1075e26bc16393cb1c66439487a88c921ad26be4f482ef06b227041df809b002e011404682b5010e27844a380a30e9210b4172802d21be09740f18477029a26ba4f0c2f1060a3dac80389e11f6d27a61ac89c1075e) (q (ReplayFast.packedGroup 6 0x70c1244029844600a417781f300b6026c8ed80131fae0ba41728659032a3344972836728990656a868ccb172d026e02d81f300520bbc1118fd7032a012406e85c103ae0b9c174850b015654349c0826306ce0c141fb405b83e6088c02d802905de0bcc7eb82f5076e0bac04d87f326e90bd61f883f3047e4b7a175d1db00260d9c1db809b172e0cfc9ba82eb048a0c12179c2ef0052016c11181f305e6065402480dd03ae0cfc122823f07e20ed44d842f3802e03c419f81d70d2e037400980490d2653f466641f38446016c01482ef009a474417989f3044600a4177804d23b647442e0805b05e64bac0f9842d03ae049c8a088ad13da400a179c1d70b82005ca3b833f10d20cec17580f106be437c3a44223852e088a178c73b0bc20d52170d4fd2a09088e1798029057a4e042ee8fd723f20ef401482ef05e6453415e863d2702571c1f8823b07e61f0c02d863f013608fc19f823d0f8a0e6c36a85dd05c218c4111830b05e20b94186801b05ea044c1a084271d510bc631f809b067e18c48a6834f05ee10ac038419580b60c1c185819506120c3c17890f485e70bcc9b583bd23f2016c1d9957b15620b2466883f10f8a1f0c3e387ef010e08ec11e823f07360cfc36a842d0c3a3f5c1a0c02905de0b344a3847f04460bdc1a7830d06820d1c6368b7f18b6313453d8c68861b0c341a18a9507422b621a7c2e303c50bde3d4937305c90bce177936b01b107ce02d82f303e60d3c178900705ee43d21c7c1d90d310c365568af3162e2c742338ae085c30b84186834118da0f8c5bf430d955a0f8c58e42f385e60c347dc901905e238121a7ce3305ee380219ac3db0efa078a185ce33061e3722184c2f11d55065e0cb8ea8860f0c341858dd11d8239cc178c9a1068618920f9cfb705ee3f4a0cace6f061e3f4a041c0a3063a0b9202dc02905de016c2fa82b324a20e9c1d88cd1248101be00b87e50f7e1e9202dc06f00b6065404192e71789020e02d920d05e23f5c19a833300520bbc0ca805b03ea01bc1b9837506ce0884183808325ce56cc93e8545074e434c5fa9211103e07cc21c847f061e2de479590f909b62af2183d231075648a2041c30d061637447628e5f01063a72182c7c307b1065e087810b1c59016e178806f00520bbc0ca805b178a274c7eb850b032e006c4bd405b832a0bc4037805b05571a3c285405ba3f20c8c01482ef2a6a016cae3939107e20fcc5fa923104761f0c3f783e321a6088c15583e3061e02dc71990f5060a1cec560848b157d0aae7558ead060e1a9c39d844b17f614145ee405b80520bbc7eb805b17ea1fa41fb823b0fd20dd41b383a724361e9432c82eb0026006c06e85bf0555016e184802905de0dcc1ba8367076e0e9c869881f03e60c3c7958d811b0643e484990d703fe016a0f9ceab1d5a394c7578e911d4e198426d86f104de07ca184c02905de0dcc186830b07c63b0472f8bf50bc601049698375076e0e9c9188ec521a6207c6e884db0e723acc5ce894c85eb0c3c0858e32832b00a415782f100de0bbc0ca8fd7044633441f88ab1047608f43e287c30fde0c241a786d4853b005c3f287a70d81065601482b1055e0bc4037829305de0a7c14d829d1fae088c19982f5242233448fc939115621fbc1c781950052108c1878e3321ca042c89b8b0288473aac75689951d521a9c1fec11316050e3e177830d06163b046e8838f26523ae43588113269234d41d08aea871f1284212913085eb07b417a87a8869f0d3c183830f21ea1cec87c434f861a0c2c64f430986de112c1cc88d6832b00a4184830f1c66042c0ca43099d563ab44ca86a7006e26bc30084251d4d088e111830d06163a92183c9dd1d550bd60f482b885e301bc01482ef05e247442df85c103ae0364aa2920d06ce54341d390df055652ec70142f180520abc906806f0bb90b861a38343153e0f8c57242239d420c3c86141959c6643d486189b70bc627147954083806e23f2037c02905de01bc2fa82b3086255aa037c02900de06549c08263032e020ca7e879c832f0abc1d382a4832b01bc01482ef032a47449c085bf074e0a9a0cac195005101be0cb843305de00a40cb8223002e04a40ca804d01e247442df85c103ae533c94a80db05d601bc03589a2832f00a4177819724520a2e1d39380832f00a40cb8439032a54ea0cbc0f1025e03c4014801705de013414582b124520494ab585c103ae533c4279295032e52ec0f4824885730b840f1428b85de10e430d828b252a0bd428a809a851754641778029009a4db20f1c01705161fea0cac2af270101be15581e3032e0922017c21704220922014c02905de10bcaa28187005300a4017819505720c8c1788def1ec626840378b6f1f2d0bc6014802f032a0ae4191830d1bf23d944d08fb113c201be089803700ae0ff2017c029005e04040ca82b9064601bc6f78f99060e0bc44f543078bd20ae40ca8def0d5a1a9c3e08f951f2e01642138f9080df00bc080819505720c346fc806f061210c418680372b0a3ec473883068613065401491c5005d01be15c830d032a37e421782f31ede00a401780f1020202c4177834f04b6032c09887c900de0c221a7c2b9061a06546fc842f05e63dbc0518029005e03c408080b105de036c0258309238a04a4037c4312b0a3ec43578037084a3e6c8c18059173a) (ReplayFast.packedGroup 6 0x550c613421d880a08744d74711849e2a62381c25704a22a3a082d1950209167e2f494ab23d9068e38187110bb5046e2cf81a302364bd40718bbe947726b406a4a39851a17e251ac16f0de5264e2f48993080d28ce0fa8974931b2ae45f48bed131a2f9c12b932a94632e2405b8afa8dab00a436a4a2f8d0607b2516d2831bd501e601b8078945700dc0208dda945317cc32049b5936a48ca513c79d25391ade01486650d6d288e33d92869443199481f4a1b81e253aa2c2d53917d515363cf8476890713ac2c34347822e15642a641eb849a1612097c483239904961a3903c812307ac2a4406581220194097812526f90246032812f008a286c0484a1d8d4a3c1a50dc7ef22924a8250ccf471dfd1ea622b948c8dd30104937406580ca4e040978065024e0e9c8fc91ef0f8e061c039842d115a512a1a3c6a5207d0c3618686e880cb04bc022809100ca4834950406588660e9c097804501224a8461191f9025e0114048805f00ca01cc8a487c708fa07543d44343868e0d0a50bc80117d128562658f00829b05440a682488447088c22946578ca6195c3a58b9690ff21fc2c34a139ef23a144be906c93f3524c59748698fd221a2111c653044507564fc81d49423568c2999234941b14cc2604a05808200f472749f995f22c0c2428c8893e32f8c5f584871571118623c846108ed27b654b8b5509122d4a349c693128d2786a978f5509ae449a4e7c23f07e1271e5518156913352bc8d748258e52516a097c42d086604bc39089e100e62264024824707e64e041f887c50f8e004c918823f104a11f4a254899864228221e9c3d305b3500c1b242a385b20a8a42bc04313f11a4e9a7867083df3a2c7829081205607f43c8889883ab2c046438487194d04be1db812e835b30a40d68c2682af516c39493da825f10cc09791f9074e2784039815729c607541318a0482af47e4190828d063e4c5c216807310ae1ea2097c9f7002e27840398693138e0c84024837506e60e9c8fc8433139e4bbca7181d504c604bc0f78156939f10cc4f8842d23f20c84146831f10ae4c5a376c7cf0f9a1bb43cf485780be005c4c6934f139e11f4a2d93db25f61e7a427d05109b63be2349c01713c201cc1d391f908662824024837306ce215c1d38a0900920d9c914869301ba1704506469397e2004c4f684f9109e1a4a42bd2ef29c60754131812f2a0a055e2cc815710ae1d92506c013175a0ba43574a0986222eb24c3c5cb130d281e6488afb0912324a502c599289527c64f8904690af4d4c0838b8117222e4c5908b8710ae2e3a501c34517712806a308bfe93ff1e7c23e433f8d2e0cfa427d469109d27e601e8e6493ef00a45d649f597d62ae42448be893e33a1477f81fd13e127cea8e8f7293e3409483788fd1dfd27be2c395a285470a8c2ed49ed802a48aa4f0c43318450ec619983b091fb010447e489989b622624eec0291fe1275e01494c092f700a49db4761802e1d8237ac0170de90d2e014834a8ef31de44bd45058fba1412185c319061507b612891b081370c6404d40f581ea07b24e9c7df247d1cbe243929081130224043872e938b005c2ed42cf80520b3a4e0c7d9241126ee0198b4e8fdb00dc3f6458587de16120f4c1e92b6d0896014822482ef178c0bb47a7802e1e9a4dbc4e1277926d623d953a935300a4506498d931a2fa24d0d2e701a9004e00991e6933305fc95743959922320c2428afa869f0d3c5f442f385e609cc1ca4669a86219a24cac2dd06352096ab0882493274654334497b86c20f5a1a7c34f17dd25565a98b4916b2403459048d7802e1d9241ac83515e10d5646b835525b1242e3d5887f90fe15fa233c46707010b1e9e582c682d3005c0b48751246d1fae2cd87ea91af536c2c148c9833a13f403847eb922215642ad8b948b471f6c51785a28e570d441e6430f861e1f4a316c7eb0c590a9e153872b05490d061a08364917f18d42ed48af818a032c01648698ee61f4a3fdc16f02f600b20bbc03d173d05b60bb816d00591f262f491450cd514e629c857c8d7f1f0c3e686be8e5b1cb430e430d8e5a0c323d6c4df24311ea65f68b2917964d545f4476b9c6a3774a858e1c8033005c00c87a48a9b15345d1475f8b7e17243b580dc8ebb179401a8e708e2f522c38b47578b7e172c38c46dd8dba47b23a4c5f12a6d1d0e32c82e68e5f005c016472b8b7e4f2238bc2e705ca170400980dc8daf00a47f2903f060240c236ace7f207e0c5c81846af92aa00a4ab9920a8d3300a4745831720fd0c56a6a9234862300a41888f731d020c5482746618eca53ca181c029060518960208ec68c3717acac745dd84a62aaa2d8c3a115690bce179839883a310dc0e8459789b651f22a2c5f523a1147e3ee87428a0b1f7c3eb8cd8891f17b42f885e91f69122e0dd842e86831f4c4cc834088cf4eec278445f833a092222cc7e50d8110be4d680da83af006c0eb44238bc648ea1d8c23f07611076094812304910ec6a7585c913510d562c3858309be2d7a1a7cb6b201a2f521a3c4d713690d0e4da84db24790d063bc85da861f165c39685da861b107430e430b809a544a184c4d109b63afa183c14f24310c1673084cf1cb10bde9a7947885e71cbc39585da85d707ac2a342238cae1f4a0f9c5c12975075e01181a6832b4ac47ec409ba5d617048e8405b8376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3a028c3b3024604a41d38bf125de0fdc3e2806b06ce0c64196842500a103362c3891114d61f3a028c319018e04a409180cd093e005c9bd80510a4a161c0ce8509029e1c8c20f8293029a568c48887be80a3048c08084c905b2266424d8af9191e276c65e80511cf5126e821805915510b66240834f177a0c940a6d37b030e2fa45948bed17d606545e5406b818e005c1c085f906360534035872301560b640348995199a1bda10fc65905d105ee12d821f02de05ec46b41a784ca03cc24d813080db01b40d34b1bab46175450b4a2d96363e0230dce1720b6016430d4a17945a4a0ca70406b84e6053418d8a1700d61c8a58dce192b42417258cc5a72b45107e0ce841f1cd12c5e3538e40860f140418349d18f2627448414b13a0f61e4483e4b0f8bce177c84042998c060a62075c4ff01d52c2e2d3887e961313547a24a4fa696293a46bc8d7041d2bfe06782e092db53aca0c896c8c673e9c31941e986be07a2033d45b00cd2be67f79081205641fc78284db0ced2bce3258a8c95ab3be42689048957f32d48c9448b8096122a535ca6b16d929a6534850894c70c64531499993323862554ce0d197a41323bcd1730ef12a362f3866f232a463a03cc079006e500237bc6f70bb5200e2f688028c37385c83f95691efd077630d81dc8ef31de42ed4a178492053405544158d3e10524ead083205a23f4783498d957e4a3c5964711849a1c423dfd04b20fa41ec81486771fd91dbe5ee8bbb068a2ada35fc7bf0d7d0bee3f982fa8e2f1c0ca4342fb8e2e18f417d850d0a36146430f839f22fe263238bc2fb0d850d56ade8703171d0bee28e83b308621c5c2fc851b093a0d5400b82fb09c60da43b7850a85f717e41c087f30d3a005c14e886725ce142c935836101b24de417d89d48237095c08d49d596462d8c5d88bb513aa2edc5d5868305f11c5e1aa9545076610c4ace836706aa142c344868f0e2e1abc5d649999bfa383470d86771c111d1601e8dc086ab0ecc1aa84310c3e146428d850d073e24c4346898c88cf1fcc8bf43558d86125428c851b0a3a14343a2831b0ce20c84979899907020c6cace923725ce142c1d3941f0d1e119c05583548e8b1b0c24083730e8a13c42518b2917ce285c5f6474586ce0a3400b87450a15226644c8a3694c347e42924a5f81b2085c4ec45438a862b524edcfbd27fd150e0148c1d187d114629a8a5e838b11442a14179838a01920bac17902ea161a4c7c98f21e525862ae8b06810f0b2c162808713b51bde3e286f692bb04eca3646958bc61a52464c757277a29823f3c3d30fce2e3a2a7c54f160118763e9861d0eed1f8e0858e56883310644ff4695806e2a322a8c02912b90f4e2a88aa8815702ac1e9433f802e0cfa33bc30112c118b69bd80648b9f03ec97f44218d2a10821d8c24507610eae2e7862c866f195419b43a987520eaa1a6c3a106990cd600888c885730ae419a40198fc600622a9c037135d0d1e5cc83470aa519d633a867711f12bae31885da884f109c038441b88362aaa573c3f3292e0fc2568c3f307e21f1c9cc4acf959e2b442438c2e8b431c0c2d04a8789c62a1a520ca41163d2b969328f7882fb37d426a8dfa82e305f40b8802c95c705142844ae192ce2f6256ccbfd179e0e845964ac582aa48d2381c2550e050cde19b94ea937b1cec4de4a698f8a29a237ac42708fd0d9692089870de90ab60e3806481eb0d9407a82ac957f4a3c3814aa9955232aa55ec4190d2a11da033c81f2ab2019a544c47b2a762a22160c2c115411f463e8847e956700541b24aada3f2161a555c8fb08f92a8ea8e8f7e88df23ec23784789543073c032408d811a022e0458064953f2f24600834515891dee27293bc86730ce43bd833a94a737ac0868e64832f065c5294a9d90be075254dd47327b51cb60858ab888cf119c3d8872c81a709540694a9985260652163c3af058d280e5018bd0952b1f7c39f426b8c0609aa547c3690e512a364dc894c9517135cad34661a9fa1984a8240d1819203440164a83950654ea544c47908ee03ecac54a8789fa130a541c3a927952a0699e84a094ff375c70488fd1c3519860b8817d0cc11f3e7e78e2f200a545487744f986761bd419c87cf0f9a13e40a4918894f713e419e4a77aa3a3df2229d46f05b6114a30ac0970fd9019ea9d82a50c2a019c23f4a758cf6240a47dc0f711f51cb68f083808def1f1c30e442188421cb210ac0e90bda1bda107c215041e09220bbc10d02ed0c363e6830c94e71b8c90e427ba8de44b41eb83d50dce09ea538cb531d6a31c2537c1e70a85154e5d28553174129ae5fb83e117ad29a63e587cf061d0eae1d580649387270c9dd4a67948619aa532d12309b6133c7a74a63802a008ca4080dc94c31ddc2a4430586120c1252fc4ff0fa5297624a91b292bb095c4ae47eb8fd65534655477fa7761dfc89649bb827626ea52dc4490afd295e02080371bb9065e0cb810f02263722362c7e50f4e1b12529ce81208e043470649b3aa4219b2053c0a713650f2e00a83ca94a31c3c362484d909a43543c990ce949f1ca42be4a4da0a2413c3c7904a820b04142044a4ba5063de2524ce4f021a3bfa523c1131565271e05789c6948b2a4c56a8ad101862b22054c0a908a5290e8ca840494832dcc1d08b66947f2ed45d88b2316c62edc4408ba8947b) (ReplayFast.packedGroup 6 0x10dc7ae86dd13520cec7af850b13490cee78486dd135200a41588edd06963bcc19d9524869710dc7ae82b11dba1b7478480291ebe177c3539217121a24244378913233a3d044a3832306951b767848029086e3d742f186dd1e963d7c35389d112da049c18c8ef32846243c8b4915527563b749bd923093a33c2421b8f5d1ebe1a9c2f18029080a299c44e85b727c91b767af84371eba3c2435885e3005228fc730896d021e299c36e864b0c92115c4e84a3f886e3d7478486b10bc600a418c8ef32846243c8b4915527563b74158862c93a33d043388ef28f970114a9f476f80b24f349d84115a28e514c23f87cb02291da61108b768b6305fc06c4531833a29a2196c38f176d06860d0832d01b10e3e52689d116250cb61b9920c844f254c62741a185060c641b9828d06da068411342f389da1da20d0c1a107e2172411e82f2844f0db41b989b106f2263418c80b1241a47e468895c7065a2b9c1f883f304761f0c1c782270a62290456c855d0ede16c45ff8ac3268a2f1a3b7cb25165e4d1454845b1874216c45dc934517a114c65988bd30742300a113d031208240fc113879117c10e3e0588a9f071e14c4117957f28390e3e1c78a4107c21dba1c7ca410ede0e3c5e14a35a1261e3c8474a0394062ad20d0c3f315ce0db43e281a0839700dc0e549b183924e424c6c37319a1213627681808a63213486290c10f1e430a0efc1df0a610b86100924c82f70b84a7e8aed02f5250e078849a923b11dc19b84788f3317b437e4737812a00e409d81fd11964fc235ad0cb1d4642fc8668f1d1cd6431a167c953008e19943ee867b07be1d9c35a8737059d1ad63b387dd274624744a186b50e761e62396c255025d075e0eb80a689a71b4426945cd8b9a06c439648bb83fa2dda1d6c6110bea0eb492045ef89c6487213fc5ef006a09fa396d1ab00fd1866a24940728a24ec445d93f282d742f40b58f89112e40ba27cc0592b89122e0e1848a872f1014060889e855b4e44032416b872e28fc1568e2702d63a7c396902e855b26c41bf82ad072f26c4668902f13624e040b58e9f050613e48a68e2702160acc01490bd13622b4c35680290e42091c1cb9391148913e60b58e9f217a42ec14186a7005228fc569810b1c4e043c21990aa82d728fc02690bd136229ac141828d063240bc7ff909506fe05640b58fcd09f20c9466891f9241a4decae3832d153e1dbc5b2898d0f2a4c920b5d0bd14d60c644d8837f050628d40b58e2715520c8c957801b05520a9430c8399047a0fc20b5c16b24612aa61bf8a351ffe0bbc11590a3127e219445189ea94d703644d8920c947f4e044d8c3731e3642544d88e9f03fa42f418b85e91e3652540068097012a218c4bb90a31ffe15a485b8a2d8a66516a4d8c9b1217628b421890aa945b42f44d890bb057a47547ff864b205e00a44ed8e2706e63c6c0198a178d5a28262f48a66936340bc85e89db1c4e0dcc78d80330395154e665805083971a9c2ef80290aa616dc53341bd842e00bc0de89b08027072c00949db85762a821d4c2bb07520a924eac2b51541030604a9151102e244c90280c107c224d24d3c64b0c92402a4d2c02929b926660c395448e8b10148ec874492db010401e8e6091cb0ac419048dda5e6022246bc28300c920d600b88348cc3005c33048d58d2e2bda441c20f0f551f3e9a884588f7f0ccc18d46f58dea217a3b2d55d2a511c8e8368eff20c20104a7b46f78f8a2692333c7a30f421c2c4d386408cb30af4668461b980e30a41a28acc8bf30c1c12445a591ca101a20ec2c500c905160a2841c88cb025ca4a403b807600d46e2443d827a00cc30087f9118a19d447c9451110610f407384648b33389470e87911c4d16163e3920288bf1a94533442f8da2003400184cf24fe101a17dc50d157d0b660c382fa85a71f6c12a85a511de23549c9893710021c74a84932b12ce52d4a2780770bc2501c09e93ce82574dec95482d8818b005c169937b00ca10bc062816f0ec90316131812b018a083422f442f84c60fdc3f7937b00ca005c16985850eca04ac10c817f085d161613183f70fde47e49bd930a89374dec0328130885f4deca598524883f107c3f0919e883f2fec3ee8bfc836b06240d9c255036606d21d5d37b05b3019409942d38096013c19083b30096013c50442a78c960b4a12dc5e710e621d443889130b7a24a433380ff8c421be200cc6c10d120eacace801881a7061c55c40cb8f2a19ba02fc05f01fd01b63ef80d280a3014417083a700a2031409180cb002e01ac12d848107664dec0c38101229247e493e87d50f860a9c0f290df13460d7ca7a819d00da03340148585145a186a153c05107664dec8a487d524fa47e45f8806b03ea12040c393b3029a0d9c4fb89d503d716145d6414d93ba03365d48bb51646034c5d8406b95fe014697783b300a20e9c0a68bf104c60d9c24f83f70f860334a7e8aed025653d42cc896d0d5e01aa066c2a726f60404a2391d1009a026c2e180db085e502405280a103ae461c3f385830a1a13141a180cd0f7d053624f805107660e041d3937b06a228fc0148101084a175450b8b45163501ae9bd818700d62c8a077c0ef11b901ae5da8bab17522edc5b18ba717662ebc3ee871f0ece07640c481ea80a3120424f8051076647bc3e187e906420c7ca7e82cd29ea)) (q (ReplayFast.packedGroup 6 0x2722154c2bd23a9099636992b8833b1354776410986ea0dcc05e802f0211054e1d991d282131eac19d8791185a0a0c5f7409b809a0dd41b9833b017a1e44052810902a6026c3d5837b2b462c243568caf030e268204dc10902a60674299824905a20d9c1c8837506e60cec05e87910bce0ecc052853321624f0c2e884c5003a4fd48e786530b821724321833b0da6474415480cf096a11c41328edf1da63bec1e286090135099693e857d09322a7a124d1cf014a013494680d50afe0a0c0798265093506761b38391014a43f41eb815305a204241ba8373067602f43c8802f033a192c33b83c5246a09247a186ad18fe48dc63e42498676179c23192790d5a4ee4439419d86761e4477584cf06b6325a0a9c37506e60cec16886d304de0d9c1c88109087602f43c8802f0bce0e7c1a1854b02a619dc37e892910e223141cb8eeb24f232cca1c93a90a4e4a948e791bf11c211a4321887d1dca23e4304838c82a70dcc1ba802f017a04241b3839105a20d0c19d84cf02a60e5c775415386ea0dcc19d84cf014a00bc05e810906ce0e4416883430da609bc02682710c960eb49e185330ba239e49fa84c5033a53340a98248875b0dd41b9833b017a1e4401785e71e021094797843114ca180435391a286870cec3c887ab06f60d0c13d84d51dda0f14610828317c10dee3c88c9685a304241ba8373067602f43c8802f06ce0b441bd83ad0f56325a1d6c37306ea0d9c084802f067602f43c882d106f63bd4a1283911dc2192c13680a521fa0eb41cb8f12875b0d9c1b98375067602f43c8802f0bce09c43689579075a24a434e86a711f23c5c2fd82bd0bea195c3a589870bb50dee19d856909aa0e5c78a42d187223b84052804d0676179c1388935121e245c3fc88a305a215a426a8f15278614cc24685c90ca6473c78688ad1556115c9a780d7003a523414182a91da90b4619d85e70801042626480bd005e0dd41b9833b06ce0e44168837b085e19dc0848eef0d5a10c4774442f86e60d9c1ba833b017a13241c882d106f600bc7708f170c961f2435684311e210b461b38391099202f41ba837306760b441bdc98f1de90b461b3839109920dd41b9833b017a00bc35381091dc2192cae1890f122e45a48aa88a327563b544ea894d1bb1042626487910bce1b4c37e892b122619b205ec02f06ea0dcc19d8367017a276c0848f2105a20dec79443ad8bce19a437e43918632196c41294ba86f73c2c369826f14ae0dec321864b237e3b8c394831929750dee2f3837b08be3c8a1bdc5e71df21a9c2128f1f0c024c6c00f42d1817a0dcc4ed802f057a475477c8ee30c96295c50b81df88623c8a084c37313b6295c05e8ddd0212077c18c8ee3013a3be4324802f13d6282444d869d22d20b441918325075a3b5a0efcef90283072c794413f8d862faa084c64913b60dd41b9833b06ce3c2c369826f005e179c08482af057a3be476b8f290d4e5282084c64914ae28248cc869d0f0207aa081c2bb00c902f64ed83731ca602f477180951bba0dd419d802f0bce3be408587ec817b0dcc7298ddd017a3be41ba837306760d9c785802f0bce042c08186151e41040e08586d30062257c79382cd0bce10ec32d80af03be5354792842f0fd902f61b98e531bba00c41ba833b06ce3c2c3698d191a3600bc2f3895f0e8a226c452887110360d5c006813f017a050496e810302124aaa017c373005200bc77c40ff8dfa498c4a6409b84de16f4423891b026a0dec3cc402f85de0ecc1ba837306761e4418b89fd00520d9c77a8e4f04de1b4c04d804d0a8a474478285bf005e2a846eb402f8646028c01482ef0bce00dc07f885512be3b4c7818333072200bc06d49fd80520dcc32fcef906023b7a07fc5e70cbe537c44d88a111f2246c07f49d19bce389447e8e4a937f14645ed422798f2325c6498227184926967059033207a27f4a6f498f8cee3b7a4b6ca7d030e28f24a1c0d525e6036246ac247277921362d384df0fe32c2c3f485868edb16b43d18586828b012c10c937b109a051c0a2941e860f085c183802e8e23035c52f809f060d0cd600d83348d0b250c8a141df8eda077a217c5ed085d09d613a88d48b8b17a48ce401f8bc6501a008c01f00210ea603183a888df03dc92e415184a21c42055c151015503d600d80f4843b177c10e42c7858e0b2a20dc04508dd0cd600f83348023004420d4453a2e6114a151c2750545126624c868d0fe211dc23e85c501ee1b8c11184df09fe4fd2314c6850c524af2010c25500411b7631b8aea867f03c419f46599c2e043483543ad857a0eb21cbd3c30a66174473c84c5299a053a19dc33b072e10ac7ae43979ebe0cec216896c8677196479a8f5f1e960e5c21b833b1eba3b4435286dc872f263c7af8f4b072e37a478483fd8d5a0ff24c7cf350202263c0468438931f3d7c2f48437137e37a232cc4331bd23d7c21886591eb921be2f1898e8f1700243e044b7896e1e2a1cbcf5f1e1200a41cb8e6110de37a408585e9131f1f0400487ec872f3d7c1cb8f5d10de25b66f4865983963c221cbc96d1da217d4026865901ba3d7c4378de90d3a0e5a4b6cf09112e3d7a437c96d10de3cd24b6c437247121be19d8ed1086e3d7434e86dd9e12010c2f28029131d0e5e2f482ef006e299c3258ef306323b4444b8f08869725b41cb433b9e12) (ReplayFast.packedGroup 6 0x1a9418a435383960d4c64942d1a15a42bc81381cb1c4106de09e95790b12462c3c085270725041626f8a0d00461232073c7910dfe010426d93191142246c3cc85bb020a1f7436686cf113e244c0de8301114a20b496888e7112a080411b89750ace039c35286a11ad250f2073d529161a0f9a05ec4db0da61e643c193a70fae21c4a78871f1306062447e824d2a06076405e832b1c62039c0db83cf105e0b449eb432b91fa260c12688712a060764a7886d3027609bc26d804101ce0f3c32588f9013207bc2fe84dc8133014c04c87f681cf1c7c1f68189027609bc020888f1122223443e893704722464a568dcf01ce17f434f864506561a1a1c8c1d9273a252ca8b89491196014c11c438d89e613f49d8909c800f136c43181350f26001c2b286cb0a4e131c28684c486f70abc4da4365839641bc1ad93031f890d6e352937721010d4e352902486970c041e2809d054d0d0e0149082862b26442cf40bd89b602f2182c82d10360584007807501750bde84981fd1d390b462fe93a285830c5c0de425b83964142112c1ff040201047578ead12e23a420f9c5e9069507be69c893d1b9d07866e383171c4906f63c885e712dd06760f0853f1a8e44f2084c1090b762a3205ec5ed02761b4ca20409b8da600ba02fce3511fa3872017c80301d1000e1db8002800f1784017400386e6276c0018de7006e001c7ad805f1e920dd419d85e11e0e3d1c08988b513c63ccc76d82af074e207a02fc48100be0dcc00180071eb63cac1b38f1906ea0cec1cf809b05de0a0c18c8ef1078a02f479f845317be1ce40ce8bd70a3a14344df8ae1164d067626484cf09aa3d441cb8f56817b3bc41e2833b0bc21b4c22d8601084a3cca04dc37313b6000c6f38037000e0dd419d8f5b0bc202f41578f0701363b6a05ec373000627dc783409b9372101202fc37506e60cec00180071eb617844ed8de71cbe00c4783810b00be014404d85a7084a3ccc02c84f91ce2202c34e87f927c6128204dce5f1e560cec7ab87ab04421e4c557405f80521b0c0998f4715a60a0c560402f8f26135407f4013863207ca003c37300060dd419d85ed086210ac3ad82c10bea187c1b38271000e004c34e81870c5e379c78c8f2b1e663d2472f91d900b20aa444d889d1e0e1de477888711182044c1e2835323be089424894d915e9004e218875b058217d415e92410026379c7a48e5f1db60aa478383651de20c9452340138eb60af42fa924108560b040808de71faa1f02003c2c1067617b40588745114a204c6f38f331e92043427c400386ea0dcc19d85e7005e02f43c8809b007a000c521866c8007000c02f800706e6109450c400380be0dd41b9833b017a1e44009809b0212133c01e8003087600bc2f389db23321014321864b1136229444e87f910261ff40ce8ee51dde375430c886e833b0dd41b980af033a1a9c53294d51ea9067618a95a280bf001c34e837506e60cec05e87910026026c01e8003005e179c15e85f523321014325889b11421fe448d86f90e661904920860f08623ba476c81ef1e59001e1ba83730676026c01e85e7080a1ab434e837506e60cec05e87910026026c01e8007005e179c1b3889b1142227c3fc891b1226030437c866f0e6616dc02f81bd06ea0dcc19d80bd0f22004c04d8109099e132400182bd0bea261c32092410c1e096c0ce8ee51dd6375402c841309e64fd212dcefb1da607be3d48670837b1ab435281ee80bf12041b98003058210b40e7805f11ae1a4a084c5e70dfa498c8ff409b86e60d9c0038e5106ea0cec05e802f01360994726409b86e60d9c0038e510026000c1ba833b017a1e44a2d89c7055e026c18284d50a66396a04dc5270676179c37e8929118a50e472c85330f562fba045d211128e1ca417b405f9dd21a9477740138b7600bc1ba83730676179c05e879106ce001c0094003800e0dd41b9833b017a1e4401785e706ce000c2dd80138da619bc7288917007a4f7a001c373000e0dd419d80bd0f2200bc2f380030dfa24bc49588a3122619bc32491ff1ca9000e1b9800706ea0cec05e8791005e179c26a80130006395479b93d3113e244c33686ad1df9000e1b98375067602f43c8800709aa004c01785e722f2245c451874506ea0dcc19d80bd0f2200bc32485af000e0b041a19199000600f472e401386e6004c2188f3d13b6377c0e58efc80270dd41b9833b017a1e440178649002600f48cc401386ea0dcc19d85e7017a1e4401786490cde243c4538d2d000e0d9c728800308623972003c09b06ea0dcc19d80bd0f2200bc2f38367000e0aa40098f0f1dc23bd48bc890f122e45a4451893f294e0c8c76a83a923b23762009c7910bce09947739179122e228c16091d91ba9001e084854b013601341ba8373067602f43c8802f0bce0d9c00382d104b624d4132890f122e45a445388a329be376415d8f0f127e4f5404580130646115c9e3805f042206f2009c08b0025096e68a8ee100063b9a003c04d06ce0c640a9897f185a170490d94ba80071b4c13787910bce19248bc825b2342243c48a85fd0bfe229c48d86fd0df2133c39c8621043a000c0028007088e4c341f683c72aae1eba1a1c37506e60cec01785e706ce3c3c78b8f110c92117c01b91671bb210b478642658f22179c3258935121e45a4438826485a33c5c79e8eef078a))) (q (q (ReplayFast.packedGroup 6 0x23f40014013800e276c00183750026392c719805f1c0a0f1432e405f93b6004c719800306ce0dd41b989d103ea07f40848dd080270dd44ed80131c6a179c00386d319c6000c1b38373073e017c3b5918f1306036c44d88a511422274126878910e220b448d94f1017a187c4364013800e000c00986d30f22036e02084db005d032e29982488073054c18c80a3061617045f882e88027004c00180070276276c1b3837506e600e4065804d008217a407381f50402391406d81091c0e192c98c91991136227c3c091691226506c71c8533034e4e1a084c04d06324db206dc2ef0602036c0518e0681cf17a4073802914fd039e98c88a5112a0f9201ccdd303fa0c5c0f98e070bd24934a4a8e45012e28b471c40138006001c09d89db06ce0dd41b981911bc6004c0738dd3007207f40b38829114247fa073c003000e04ec065835710f22294a7440cb800e276c1ba83c3078a003c703401386e60dd44ed8de30f22179c1ba89db06ce064400186fd285224ba007c01302a5001e4ed800306ce0dd400382bd001e032c70e859902d6010426d81e1005e15142dd82ef2331032e001836706ea05ac0078007073e039c065842b1abe358426d80330bce101c44d87f90c3e421c02c840f275e1a042dc8607261e50fc01740cb80060d9c1ba816b09b600cc00785e7080e226c46280e7095e227c48988a112361fe400382bd0f221bfc01787330b7616e408493af21320b04749854505de264c8bc80cb0d3a425c84d8b9727850426215800681cf001c215858f09e60d9c1ba816b0006136c019800f0bce101c450891b000e0af41cf80e702121e449ee820103fa1bfc38e81b706ce0dd40b5800309b600bc365800f0bce101c44f8913000e0af421890a71d2a429426f854527ea0bbc8bc909e836f1e4401786cf0bce101c44f89131142246c30f8315037a1aa435082ef287a151467e410981ce07d42c7836706ea05ac00184db0066003c2f384071142246c44d88c50ff2001c30f839f1abe421c02c8109211a04f42c4957909a613d42938781146a1e243c18583287a169c302908b08ba1042084c36706ea05ac00184db0066003c2f38407114a206c0038109044a3a4484784312116194449c9089145a3fda084c00706ce000c019800f057a0422073c4f3000600cc00780070c3e0d9c1ba816b073e06dc1b3837502d6000c26d800f0bce25d40d486e9026a00340198407114a20b48c58007057a0dcc3ad80e70213151415482ef1fee40843258a170862422a073d08d02d6179c20388a510363a44a3d816b01ce042426f9219098214949648986836f179c26d86e9027225d420388a5105a462c44a87910dfe00bc38e937f0b761b3c46988d1111a24cc28f899306020f441f3410996ee04243c88317005e3a5c36587ac8213423426f8b8881cf05ac3d5822116ee039c84783171d31039e3c78b94801f001c15e861f06ce0dd40b589db00060dcc1cf90931c4a35ac6b6803308561d6c84e85ed09b6101c02c889b0ff2039c20984f3001e013417b81090f5642d411087931729039e26d85b90c0e1814987802f0fae1e14a1e400f86ce000c1ba816b000e424c4ed8e25006610ac84e8059057a476c17780e7216a136c2f68407114a204c44d87f90eb617d408481f505ee0aa47fe826d036e003c0ad93f2836f024c04e80d52142061c9f486408213136c01985ed080e2294416918b0dd225d485781350352137c90c8525130e16ac97240e789b617b420388a5112a1e4c10083e8800f0d9c1ba89db0006001c0738109217238940b585e109b6253444d88c5114a20b4450891b036e42bc3fc80330b4e137c1c682d1026a4864365930f005e1ccc3c085250b0e06a451942d18dd248ec0fa81a910fe1d6429241b7806604f42c4918b2af2149c0fa87810b4e160a084c36706ea05ac0db8791000e276c001837305a2136c37f873300a20dec74d831702110dee0b5879106160dec7fd42d186ce0dd40b581b70f22001c4ed800306e60b440f0839300a21ccc37f439382d61e441858dff06f70c04579435389be0e5a0f0c4db0f2207840848dc685a3000c1b3837502d606dc3c880e7000e1bfc39983530b4e0b421a9c00713b60dd41b9805085a306dc1b3837502d6000c26d80330bce101c44e87fd0f2203fc2dc93d90dfe1ccc003836706ea05ac00184db0066101c44d87f9084a408c9d8945109e6115c25082d9076a14920dbc00706ce0dd40b589db0006424470e81b70c02109484341b789b600cc84985e7080e22743fe93d92041039e003836706ea05ac00183730f56039c51a908f09b206da073c00706ea1eac1b3816b00060dcc16890b50f22039c26d8c9685a30d9c1ba816b0f56000c1b984d90f2606de64b80e7890213c4251851b0a3214742868cb119562d644008ca0800f0dd41b3800313b606dc0b58007073e179c16890b301ce4242168c4db0082179c20388a112360b448458a3507250b4626d80410bce101c450891b0f22039c1c990a6800f42e48498e25216a17840198201099a001c85741a7809a473c05281a701a906de1b3837502d6000c26d8c8f0082276c21c918f1136229445088c5105a246c0db82d109be13f4082837b06a642e4712902d0d2a3f2a1a9c6c302d6463c450891b09b6323c0208353215244d4649435382d60d4c2cc8e1f0727) (ReplayFast.packedGroup 6 0x16405e80c7222a025c3ff881725c6420a063c825242102f6762901d14160f1417f8c1880a300e40358375001e0dcc1108003005e3b140fe8013000e04ec13783672256323c37484c909a244940288075145a067480e8a0b2a0a0f1417f8aca80eb3b140199115012e0c1445294de80a30dd40358013001e515c762403980d60dd400783730442000c0178ec503fa004c003813b05de00e48958c8f0dd213448928177223e515c7628051084a28b4883901d00b21cda028cec50c2a445201cc2ef00d60dd400783730442000c0178ec503fa004c0198007027609bc215910700b210c488f810d1396218c05f901d09a2205489287f7145a025c88a400f80d600bc0098003000e04ec137836706ea0e7c01c80bd018e003c028830b203a282c1e280750506420c2188481006644ac64786e917be2adc26484d109ae1094088912526ba44a4883839717b6445437d809d0edd01d61ba806b001e0144185901d018e02f40268003002600cc003813b2a7e035c88a809f00ea0abc15e90831fc244ac02b826a80eb15148e88c8f0b861ba426484d109ae44941839128801f031c05e806b06ea00e4240804d005e000c0098033000e04ec137836707720eec3ad8c8f0dd2132426884d7224a4d748948397149e085c88a800f203a0f1403a91d10b861c44091830680eb027417780cf23fa21944028b2700ea2ada063c0c7076e0142063c02f000e0dd40358109203a0f1405e804d06ce035406c828305b62da2028c03906ea276c1b9843100a102f60358375007212040178013000e000c0fa820102124d74894901d078a1fc409d84c909be449436c835710ee228c4a684312255017e39492470b0500e6026837500d600bc00389db06ce00e40fa8109203a0f1402f83d50476090c12281311475017e1d98bd480730dd4035802f0006001c09d88630072003c02f83c5203900e603583750006134489284c9007209ea02fcb8506ea01ac88f804d0026420c02f8113057a476c0678aee80bf0dd4035911f0026420c08993770766017a035c0c700d600bc0098003000e04ec1ba83730bd20b8483e80cb017a1ba4264923523b2226c8b480ff20ca039c7f9830b1d1e0c5c23240ff945a0e5c7f993b51d1d02f60358375018e00bc0098007000607d40fe8e8f009a0c2c06a8ff3014a02f2065c06b06ea031c0178003002600cc00391ed113645a406581f503fa3a3c026830b01b203547f982ef01260f1415340cb80d60dd4009906f000600cc06590810d860d6c1b282af17d5032e0098003000e04ec0358375006647b41b985e90dd248d444d87f9005e0b8483e826f057a17d4215875b20be01643fb809301964b9c5b540cba0be19045cb85fb29aa45b420840c7876604cc026837501fe323c035802f0026000c0038373018e033c8e885c10b86054a063c13302120134065837501fe323c035802f0006004c01980072102031c7f982ef0c96109422f906e82670dd407f89db06e604ca065c37501fe276c1b9813301960a3c14685c30b820dd407f8c8f00d600bc009800700060dcc0a9c13b05c241f406381f50dd2132491a93c3060e419450d8152818f4a3408480c682a7039c7f940cb86ea03fc4ed8c8f00d600bc0098003000e04ec1b9905f21020b84300907d0266054c8e88ff3106a0f1432580e72ace419483b884d09be032a099c553026503fe0c3806b005e004c00389db06ea0af42fa842b0eb6261c5cb959f08624904456833f02664bac8e180c79fe602f6073906480d7000c009803313b60dd4138802900d60af42fa842b0eb602f40c38987086249045cb959f067e04ccab58901157622b4975804d018e470c41a8e69134e00b48fc91ef25de1f0c25c85470fce285c88c40bd817a01ac15e8ab881a7034c560406b80d60ecc4fb406b81fe0dd405e819113b60dcc1db806a832300a45668283157103fe05e801306ea1b0c07f8b0307fa54c207fc6c313b60dd41d991f9237a03ccacd953117d502f600983750226042c05e8ebb0862072c76140bd817a0404185801302260dd407f8431202103fe05e842b057a01340808013022600bc001800702760dd421891e301ce442c05280d503ea49f437484c909ae134488c91170a664f0c227857d0932195a05ec101061601340098113005e000c003813b06ea0dcc64780bd223a406c0739113014a03540fa86e9099227841cb912281cf27ac430834a817b072c009405f956e061c5ee402f805e0dd402f90f721f2096c009405f86ea00bc8288375005e43e42f480130856436402c843110f6439a017c003000e004c2f6805f005d02660ab867108624d3a02fc13b09b61ba40fa80bc805f017c00980070006250426d8d811b0617b436980330276463c2cb86e9113606bc0d5930f005e21c43eb83912a05017e02f8ead1b02360c00386d30006004c019813b04de17b426d80e721ea03fc4a688fd13064c3c3eb889b03ea06bc0d5873510e20424a81946d2012076404c89270c9a17f412f40e780be3ab46c18013000e000c30f82a92012136c3698033027609bc47e8983231e4c3c01781af11361f5c438809929e2540c0ec81ee80bf000c26d805f03ea001c0098003017b1b4c019895f01ce00bc05e87811af612fc6bc85a7297d039e1be80bd8bce1b4c019802f231e4c3c3c4878311360cac44e405f800e)) (q (ReplayFast.packedGroup 6 0x8960f9802918122b745e08c6304a647e462f848901020eccae3920d018631945be8c470aba0fec14181ab1895088e7218b171c29087e38987050ec1085e0148665292107ce5f8936b178107be12a818b0e3a1f7475b84fb258a23bc4758059126e22e40c5871d04aa13ec40087dd26ae4cac4b392c50da2188c019843d2a5907a60c3898a83c34bb49c4847710d2088a034c20d0ff6084c03441cb8e9e17cc3ab8cd10c81045e1a39367022e33142ae8cc283670d44377815900c506562ae825125aa471c10541338d361b8a086ce1903623c1a012c0291efe0c4c83f401980320ecc0124019821a009400c863b039504360f0810d1352009400c8133032a483c14d81b2826707840148c2b026600a40f0810d166e26a4012801922fa1c843638c13184e120406141ab91da20dc475888b0356082a0f0c1e117e200620f0c019004a05a61d98168839b1c1438985da83974e040ca41b38522006401489a918522cdc6098c2718562a6490741958e42009400c917d021a00a40b48b37035a304c61380c319ee30aa0b4c29722fa2ac416a828305ae0c84957941f0dc104361de8025821a00940b4938113ea00640128ae7059a27dc16a920d2b8e0d3c086c721004b05a4012801917e247e400189f5021a2fa20b4c7f300321a3c36081338fe6006421891a881cb0b545ea40259a222fb200cc1330fe6065401295c701ca2fb40b4801881cb0094099829d004a04cc3d380e4804b06540128bee81cb187c0ca80e5026647e4ae3896317d20e7c24087650dde01ba072c13301ca2ca2012c133004a064c9b84025826603940c3859b032a4b9cab6835519a234440018bed0fb62dac5948bcb004a0be20cac193026700a40ca81b3026629645f581cb195e3444558937b23f20ecc14b8283195a1f543e287c306aa2d546538b9105f223bc341834d18fa20e463941cb826655ec5f5413382662ef40e5957b18ad072e099819515b62ef40d98d1115624dec8fc83b3052e0a0c62a87c5168231441f88b7b05f2122411e88eb00da222c62283fb07321cac6244133832a0d1455c8297154a47e41de8cf716022a5c5828ab12af60ecc3e28b0707e204cc17c823d15d223ac1cc83fb11160d441e68aee83670654014861a832b4dac0ca81cb26f601940e6866116d506560ca936b25de4dec5948bbd17de2fac5f48d1127022fb41d381331795065628c81ca826707b447789370cf623cc475855d0b161f741d088810e3e06240ca8dcf2746455c09981b30c06188c3b186b883bf000c19041cd93ee033c5b541cba6f64bbc665938123f206dc1d383b316522fbc5f68bcb107a2fa20dbc3b317c904ae240812a835f18f49ca41aba5464b2a0d3c311020e1da20cec0970c9255f20bbd3db0fa1050628b84c281e3084c9ed8a9b0666265c379406381e20e02022d34f128e247200fc19d1e5605046ee801f03563ca40bb8f230d4a0114729806305623be408780d280c7018c79540459e560114031c1a71d9101160a08ddd003e018c00b8045033a48c40df81cd135a00b42168f1f0a2e14741588f2b02ee3c8c0d58f2903d2298c771864b1df200a49614177828210cc6ee401f9df205046ee8ed703563ca400f842d1e3d007e79586a7005201740bb801f064a24144848ee30ff2244c8b085c508ae19c479041ab828210dc6ee41419e563be40a081df1e5600dc0d58ef9142e1924790864b1dc6044c2f491d9113a23043569396835700a477c41a7912e3be20cecef9033a3b2444b8f2a833b3cac0ce8f291df202340e58ddc833b332c0468ddd0bea061c0c88ed700ae02346ee8101154e3caa0c8c2b3248105de327801e82a728c4612413387de29d2098c435084d048697993c706410446835860120a903b60768003139d03c6001837e81db0bbc09080f101da061c4ee83371436087c098811102660ecc161413381e20914098823f144e0adc1f8413185de277450d85c901e200a4090812301da08fc12281311ef23e047bf86a5286a04cc342943b076104ce090818713d104c60148133024204c470c83131c1904ce2f585e520fd04c617789dd14361724014812101e2048c11f813302a604c402c805720ba3f0c163868482a700a409081230626411c189803505de286c2e4802901e203b411f824502021a944f1875d286a410c7dd868513ce0b2a099c02920fe0c4c8264131820246b2088c6c9172d04361d383b5179601b4594410b8e760cea082c2e7129e0b9207fc71f1529039e2f19312819704ec0b040bf8dbe4e9205ec4fd280902e639d9448813306c4a3e407591f611e2028ce8d021a41b2017c0511d1a0434017406b8862174a028c431001d00be218906c801f042c0898eb8800f07d40844003801e001c001865d000e003c369802f0006036c1f088fc807313f40824013821602e2007c02f0006004c003813b04de0dd4035800f007201448958ec503fa323c03a86e912ee13242689129224a14cc516857f203a4d7417f817680a300e4001802f06ea01ac0078ec503fa014480e82ff063e2dda028c01306ea01ac215910700b2000c017800f1d8a07f40198007027609bc1b3805105de420c08580991d8a445404b9471017d014603583750072000c017800f1d8a07f41a18b768073000c017837500d6003c76280130066001c09d826f06ce00e4028842b220e) (ReplayFast.packedGroup 6 0x517c5378cab041308245c7425b8b1a162c6518235853616442c784930a1e32120cdc19b01160ddc390419b8b22162c6438c8d04b60a6c045858d0b1611ac2368469033608d4274935b18e908d6646815901161bbc3dd8229046a1ecc2c58c7126b6464c29e853f0482016c1cf8ca92a962d4a0cdc29b08da11ac045819b09d214f429f826a84cb162c654808b0dde08a43d9826484d7056404586ef04521ecc2c5824100b632a4132d54916a5066e14d8469191a056404586ef04521ecc2c5819b0a121c9c65495490a2e2d4a0cdc58b02b2323404586ef04521ecc0cd8b532a921454654425f884a0a6a104c3e10411096e1b8808a849b13bc045422b801236f20f9c1ff0ac6239c4508402802700a4018801282df33cc1028cee82531b640a184b2824f09549384123803233ea045c129024e048c12f829b011607cc26a824d1b6e342c0d08d3b02de21243fc8205052105be1408d7a8253049c01b822b04be049c01b827d024604a40d0816f009636dc1328d972a7e0bbc9d0422b83e617b420388a111ce16342c5827b0ac21e4c6c1412984be049c01b81f3054e04a20b7c1f31a7609ec69f412983e6349c13d8d2a824f097c14d81f3024e13541354127824e048c00b825f025236dc676825b1a4e068469d804304ca365c052822b041a084c0b7874684b7097c14d81f3008210a46c5825b086a36d2094c1f30252010413d8cf1051b10cc14d41298246049c094828d03420a3a146c29b046f10cc66f4129853607cc021827b086633c2093c1f30bda097c0458d0f1a16135411b88e71185048e09181270116023466d4127824e0a6a091c28d04be01cc9bd829b011607cc2c782a9056e1354267824d1a1636ac02581290246005cac4814f1aae083457888af0f5600a46bd879d066a1e4461b42b7806e0a6c0f9827b084a362c10291a501d109ee2f6827a855334ac14d808b1a1e356c01481f31b6e13540258123025201cc9bd858d0b1e0aa46d7958909c6083457885f9186612ec61842a98a2207ca146c25f03e605641468033049a0a9e15b82a705510b06218829a85530aa414d42b7840a46948c742a9884a363a153c1f30bda101c45088e7053608dc148c4251b150a360ac825f053607cc126804104fa049e093801919c109f60f985ed0116343c685827b8b4a08da12fc25f0536051412f829b08660a6c0f9827d097e09ec212828c84f707cc13e84bf0536169c148827b06a6348a13dc4db231e09ec153889a852307cc13e84bf0536169c2f6829109b6463c40c889b09be0a9e3fc820519d50a4666e8d1f08860812146c29b0b4e07cc68e8d891b1e136c13d82651b0909f601b804119b9097e045825f19ea022c02081f309b60a6c2128d0304b610c4686427b8b1a162c26f85331985099669688b30811097e045825f1a12022c68081f3099e575c46289290116343c2f3919084bf022c132825f1a0909960458d0109ce0a6c2c6858b0a6628b48da88e9089a33e413d8cff0dc60f142d68c8084bf022c68786491a5a229c487808b1a1e07cc680829123d103ce07991bc81170a9c0f9852d011615d43c7828c81170a9c296808b12fa1502045c2a703e614b404582b70a52137c2f380b10b1a163c2c5918f09b609f444d88a10a6646d43fc887112363304661856f09fa144ca7893a70a060aa45ae408b84e20a9c0f9852d056e14a426f85e7016216442c685af0296013c1be83170f2245742958533236a28342b784fd04ca1554338808b15564d3c346935118ce167412f8cd5068a2c5215bc03d25810aa61d08229046a1ecc2c782a912a24d949d8933a855316442c783c8854f0aa421282a703e617b46a2803d056e366c6c7825b0992136c26a8d2b1b6e052c29985a7141a39e42be857f0a02220a15bc5ed1a8a00f48f6889b11421fe44738cf31b0a0adc6898d8a856f16342c585330b4e328a154c425007a10c42198d8d1b7633bc8f691a504090a9e0f9803d097e36bc8f6889b0ff20a9c2128d88854f33cc1028dad086a33aa14ec4ed0dc629cc2288820853700642ce4291805233ea13ec52f0a5617b426d827c851f006468b428d8b1a162c2ec84d527c109f613e88b329c909b62f680e9239222742dc890684d710cc676425f85060eaa12dc0e904ab4694679424d89aa136c69342499a5a456c2e24225807a47b2102c5910b1e35ba0f9c0191ab906ae2f9874f0c8105deaac817682332f0467b811903262f020cfd445256d04666308c6303e62b749bd8b4304a647e462f80810232067c1cf83a10b2a2f046238b7d05060fecae38c4b18ca15740d5419fa3f2317c0f98add091208945e083b304910466630937b168647e462f81f315ba02044788921033e23b44968837091208946318c09049a0e8462383fb189604645be927d18ca1adc1ef87670e760ffa08cc253016e07641ee811903620812126cc0918c24dec5a191f918be07cc56e808111e2067c47789370912094c1128c6305fa09345be80b725762f0497a8c65076631643f4890b0dde1c4c38286fb152a1e7c62e871b0e3e105c43482fb188d09366048c6123f2317c0f98add010223c449088ef126e12246318a1f24fa319433286b713ae188c3dc8bc1152a0ecc37886752196226c219894d1c51092681b8431084a1494219903d206613cc33e8e0a844b2f0411283bd1685)))) (q (q (q (ReplayFast.packedGroup 6 0x1e843d187d2825f4bf40cd403f892a119a015cb6b076600ac9b58cd102d22e42015c3b3005600645bb803f154a061caca8b9114422e5201fc3b3007e2e2c0f183bd164200ac0978b910fe623d45c795c7172a256c1698485170d04be1d987210d3a0ecc097402b83c600641cf8239170200ac5c88b6b22fa0fec5bd8b85049a2ddc1678b952b2a0924552867f171d09365b5802b17220e7c9b581688473078c1d08b21077a2daa01fc1e30a1e2e3c3ef8239154a00fc3f98b6b077a2c844ad8b87090a55bc47591cb049a490c5c0424d80320ebc8be8349065e2dea01fc03f0a2e2c8201fcb9116d6078c2878b8f04722a94244952911d6472c477893710621f7c1268b811fb2543c6e7829300e6187c01f424d80320ebc8be834926462dea124c26707660fd211cd36b16d5078e0f18247172504be09795c71729078e11c8b92825f0bbc5c88665020200645c782570912020433f812f250e23c45bd8b870ce6248435b82490c3e00640f18b6a84930ecc5b54239877e2daa0f1c0fd20da4cb419e8a81267e10cc14f865b0596516c0f881e282d32a940b48721050604845bd8b8f0596187c65c42378a3a0192028c0170e1e0d02007c00f00a1044e52481130fc508d63bb854f29922a944b08b00846316c41e5954e845717b4acc4229aa3a3e02104c4ef0a49081600b870e83ff0c8c17e869683e733443334005800a10520d2c0052ab5067e00288428337001441f4173800a08e20b7c005100d04a60028840824f001448c4123800a240a08ac00511fd03ee81b8eff0222384482a88b1275d02fe021862481171a9401b821c808f2a2c50a95a6807f0ecc164403995921ccc2cd8a450e3e2a4c1d0859b2af62b5c01c87f3035900e624083f9033e09745698b770d62157438b40098fc2434414a40058582001400480fb24ca34ca004c4250af2066c07d85410bca00e42ab80090116045429480bf017a16bc09a81b10b9a00fc0808046822b048c2d7816f146e233409440bd89c202f201cc19b01f610942a08579024e16bc09185292506135c2ba80390a560454296412786ee022a07dc19b000a022c09380fb034a13ac0f985030b3a16bc09185290dbe13f49fa852b02e614b20f9c08b09d6001400484251a3a353c0918d89072e36140b98d8e834b066c07d8127000600140d281f3052106962ab837d0aea16bc2f181a483e7066c09385e30006001407d84251a3a35d46b881a58362135c1008974824f0014093419b800a0a3467284250af505ce01486a70491049e6c684250af1048e2688db3129904564f588b31a5903ee1bc808a81af012c0a592af0de6035a023c1f5283d001600280471aaa0a6c6d7843319d608143fc890516e210c46d6404781160a6c02385e319e61fe444d9319022a0de4147404781160a6c02388ab0ff222dc44d94cb01f610c469e83791a5103ee04584e10b2216340209319080616cc26b84410862002407d8d98822b1fe444d94cb23b208da07dc3971b69001600284cb09a2045407d8128822b04540938123040a1fe430089051a564f6468b41238012048c045416f82de022a093c0090116049c091c123028a05ba091c08b06e2359a08ac123022a022c219816f86e215ba091c0090af633740a28cec822b10cc2d74005800a226c3fc8046800b16342c780fb095a12ac00285b5080d03ee46388a9008f33cc023820502de10c42bd4047886610dc2bc4009853600242d38047024600f42c6858b02e604540f9829b01f6109468e411581f60a6c08a819b086234a20cdc123007a16342c581f2808f011c26b817384be362c16081151b69049e1608d28822b178c091803d04aa1012004c58d0b16328c08a80090536022c2c8858f0b16049c52a8c9b190e05cc36f84e50a6a161c3b684ff04d61f4a0b9c58b0b1e326c2c88c87082e145c5a9935b18e2022c37787b309d6145464895531951049e2c58009171d045600481230b1600645c7804703fe355a023c01901f6345a004c0fb044216342c58ca305420a6c24a854b03ea048c04586ef0f7a1edc2c7858b0ae6002464d8019194e32ac20b80471b3627042f18d44808f048c01e85910b1e17a48f686651a8a226ca4a822b1b0900262b9857105420a6c24a854b03ea03ec091803d0b22163c2c584690a66011c2f491ed23ca226c17787f9292a00242078d1d1b7e3622023c0fb01161bbc02387bd0f6e1ecc2c58d2b1b1e1af40938cc719921acc48f879681f7022c08a825b046a066c2c8858b190e29540b980fb2516069436f87130f3d069612285910b16321c04586df274a11fa07dc2350b16096c0cd81730f6231ec1268c9102b2022c37787b7046208a43d98cab041205cc11a858b14aa1644643825b03364a643e681a508fe11bc07d87fa834b022c05f811482e708d42c58a550b22321c126827b0b0e05cc07d80f70ff505ce04581150dbe093490e814b046a16442c58c8714aa096c29b827b0b0e05cc0cd8159041e141c0d2847f18e21e7c386826482e70d640b988fa84f7045411a858b14aa1644643808b0dbe1e8c14e826b8eaa1e7a08ac24d04b608d40cd81590536022c2c8858b191a321c648826b022a1e842a48245084a451c23f411582b2066c11a825b0b160934648826b0b22321c646829b0b0e109408a426b96be162c63d808b0dde1edc11882290f66) (ReplayFast.packedGroup 6 0x68401a4117a6f6098c1b483f721be1f0c0c0814707b100d608b803506ee510a08bc0a3022e4c7a01ac0a3006a4b9c957403585aa0bbc0258035022f0da486f4035a3f20e7c1e1815906d20ecc1da83b7151e0ddc1fd81791fa2045c2c08035140227e450181b5178500d683e90291c2a3df483d90710bce00d442c419f8c5e22fa0cec2dd07ad01d600b807482cb00647054133826613120a7d541029d05563a78a6c8293120436181ac827b1f1c61c4025805200948264111802e1afc0c640fb88ee01d40a486ec81d30064826409b8032014a042c8d7010a07040dc80a702d9026630086a5135d015e3a687a3136d015615d817880a72b94029800306f2015c215805502a9015e029837920de000c81b809b00ae384482a809905663efc198824c8133014c1bc906f00ae3844001903720d6044439d91ea80a704f404c805309be3bfc04d805701d240dc0cf84c309fa41542798e11036200cc0fc880b01f61fe415991af1f7d04f602b8e110132014c26f8eff013603a481b819f098613f482a80590362224c7bc40e995ca026c02b82bd0519014e57280e91dfe026c02b8e112b5a014c83582b3057a3efc81b81b1271d03a6834809b00ae03a409e82cb06ee41bc26a8154827b0a04074c09b0c7a41a431f863715ca06441008fbf0c3e015c70884d501d1026e04c809b04b210ac0de819d20d2135483783790e9e4fbc0b28f7909e604f47df419d80ae026404d84c904b206f40e7906f029610ac82a8e11033a1b9c375902503e61d6c28a86390a461b2481b8a0d2afe0cc410d8fbf11be2a24a8d831e83e7067412c81f3130d067683681bd0136132404c80571c2217bc91788e90a2e149c830957f13d6067474241f383e6086e0de825900ae384404c842b20aa01647bc8a132afe06a444941f3931a06f20e7c6df0e9e17cc1bb81f314d906f612c809b0992026477f95ad09b641bc36f874f0be606f209ec89920a90156837804f04e241ac264809909aa0154834409b80ae384409e8eff006e073c1bc906f06da411c812906d0f22026a0e7cf7904f64ff4837413d80ae384409e81b1039e40da0b2c61104e6138436f8a290be6086c528415580ae0884835413d8132015c7088033027a20a40b2813b204a058c0aa82910985055604c84df02aa41a2148c517165504f6450813c837b1c643628666827b015c708803308050266833813d20de133c525813d20de419c02b80991dfe133c029906b20da0a3c74291ff1136228444f88711236244c14882ef037a411a148c373206e013c8ed836d056640944bc8fbe851f0dcc9c081a0813304f404c828180ae0a3209ed067027a2b941bc8280851b014c835428189a23bfa09ec13d1dfe09ee94183791ef1096602b906b00a62b9209ed067027a015c7088033039e40dc0d88165104e203412c93fb20d5096602b842b03f307e470841cfa506000c7bc405780ae073c03282bb15c9015e81b82591dfe10dc8358281204a015c837873b2a15015e12c8eff0502409409d843715ca012483585f700ae01948ac81a904f6132426895ad20ce1b7c17785230a2e26dc9fa87810e4509ee211906a80af010413d805685032b94140836f20dd0a0612c8eff086e41ac02084db00ad096612c906f06f22b9212cc1c7086e41ac572806504fa0aec7df903705e20932074c0e904030de483740e986e640dc01b80e9113645541008387049b0db48124201a0d626ac215905482ab080482340538442187c21c82710992014c77f804f06f241bc26a84cf20d2419c001805589fa052c2608537141a2a1c812906f0c3e40dc1788fbf08aa23ec02d885f03021c042b6852480a7187c21c8e1109b61344837906706ea02f481b8155204a015402983871f7d0886708803700af088477f85e325063de40019037049a41bc1b79025027648ec9fd81a91c22019413e80571f7d093639d826c8443178c203928311423de448d836d06f2409483786d30006505c81b41fb844200aa04cd06f20ce10dc04c800304b23de204cd06709a204f47088099206d067e1cf8e11006606c40cf82cb1ef228dc4288811085607e69f99054833f015c7df82b300ab41ac70881b1204a04ec0ac85e327f6260c26884c92b5a41bc83386df00a60e1402a905500b2009a02ac45509fa4f2c9fa847a80a7409409d81b1208e00cc6a8805302c2209c44283a280a706c401981fb03f207f4029880f110e0e8a029c07d00fe014c02a819e80af409409d83870502384401981b100ae0934405807c850340941408f79070e28dc146884885030afc835902505020bc483742818c3e0e7c14982c9058a09ec812838713020a0213dc5f704f60ac47df82bb206e0afc2689067051e1cccae3877a851f41ac2f19025070e180c14689050c4d0a368aa89ab050310b482a427b857641a482382012b8e0ac47df82bb206e40941c3827b05020a5c5c14281a08e41a43ca906c84fb0234918427b875e0fcc1f887c5047a0e72135cac500c5020608e808084cb130c1a493ba834f2cec5498b3319722ce207cc3210032069a079c0f32b3501c600b89ad13b200b418d807101f24faa12fccaf091232aa12dc31b01b109563d58019065909368aa887128564d02124c0191ded049e44681268013057c2ad8008847300f401b80431b85078e3f7900e8337420c39d907e82d3)) (q (ReplayFast.packedGroup 6 0xe8c7154061808201f202bc4c9098613cc00184db0a8a006470d905f27da2692011c01909b6008c8414049803618b2011d0511d1e0c5c96e401b808220b40b08139026e04d4005800d02c6134426d80cb10a6206c4048159146e05fc100801b02d609dc01191231d9636c41588049246a3f743018299298a50cc1c28323064e404c055808500ae11d446d81290496018401680a7037e075a042c159246a0ac427980578052134426d805722064f1496e830880af136c0ac912309a23f7430184130ff224149ec80848047136c26484c309e613f401185d51f6607047ce402385763344069401b840205fc020882d02c204e409a800b02c61344264817101962254444880900460aec158836f010e1c2415d82b106de1ca400d80571f8e40848488ff70c0650ca02bc5f700ae022493e828316ee00a4180902c811317dc12389b680af1c247f18ff51ff200a41f48d950a6e0e943c0873301e9006ea0284ff0bee012415886df037202f4384827105064f6c9bc82e50e86187400d805705d5021e8568d65204e3f24842860305325314a19838906524234857802907d20f943c3878d024e0f42011c853146e008c416816309a208040bf8fa900823eac04391ed0d4a227c4d789130b6e25ec7bd408788663e82011c17f10a628dc020882d02c204d400581630992032ca0280bd09e6008c7c3820d1f09008e41681630082058409a820102fe214c51b800b11120dac109957b09920dac16286df042e1dfc011874d04821c340ff808680471b7c3ab80230111085e1c283a284271324a0284f3017a3e3c7c6820d8bc60702100c17f10a628dc020882d02c204d4005816309a21324065881303da0804103c04100fa37dc6f985e3280a02f427981c11be10806409882d02c60104065817102c2002c0bf81ed026a134426482710bee01f41b78e211c461b7ca028709017a015c29a851509fe143c21c87d3277a1e7c102820683fb01f471041ed89b605ac26d84c90082056403e8e491bc6178c26184f309fa38dc0e0c60108261fe444d931882ff214c51b8041105a0584005816309a2136c264817101962254409815900fa10dc0e082b3057a05fc0f6836f1c4107b631f86372af64ef20e0c63f0c6e37ec6fa8df31bda1dec09981c082ff13240b58de31c36099401483c307ca38d20b8c4d702c5053e64e8afd0912326a0a4cc5118a6122456d4083849e07b48e38082828315740b8412dab06385a05bc5a90b561f4c29a80b6821f13ac3a78524819f13ac2f98667019d03b6076812c81f30c6c03540f1800610c42e9836b064204f4498406b800601ac07c92e70032061c06c80f105b22ab40f9406b85de0c444ee810f00d65292087c4310d1224c2078c0f101f310c436240f18be61d441bb800301f21dec18889f32a3a3e047bd8ec71cca17a426880f081a7034c141862c81e34c64452881b03fa29e400686e881a74534001808d086610b404d872103aa052402284610f960c0a042c0f11f6a02340a081a1002e034c8a68085063d034e6be80f11f6a0504841912b011a0684762803d26ee043c98180d305623f820a0c437067601048958433085a447c883860121061ac44d741338a3a0502078c279210600a4247948f10961ff421b912b086610b488f940f220d035e7be8e150e923f02067c74f0eae06aa064c6d30f221e62062d53d184902de0a781328107157451780b7041501c672784db1d1d00d61db8035136205fc530406983aa026a01ac0350766031201ac035041a0da40348083034208644ee837707660952034c0350426012c1fb87c7263900d606781a10636143406781a1002e23640648219041a084c025803507ee03c43e287c3253201a40a584fd01ae13143a385d100e101a600b88d9019201a428441fb83aa014a0fcc3171175010e01b80431bd507ce3d5838f185906f61d995b481e303c490840b98bc202e20cec5bf037906463be819c803b17d40c84011803a00420f3c5e328cd073e2f1845e81830c0406040058d46001207ac5d71191008e01180f4837b172c20c41b9802e1c920c1c0b7160619945834067a502019c99641718aa24b54116895711d903f60ef95c68103020459b91f916a607045ac81bd16aa4e0c54b92bb0056199407e8b4907be1d9c933896523362d342a581e712d103f60dc8b4101022cdc8fc8b5303822d640de8b5527062a5c95d802b133e073c16f80fd0a9615644cd9213169a184c0b840fd81022cdc8fc8b5303822d640de8b5527062a5c95d802b03e61ca41a881b91682097412b89ed0cca00648f88cbb042e23bc3da867910fa56cc1fd85a316962d5c5a380fd0e760e2c0c189a283e7073c0dc8b4101022cdc8fc8b5303822d640de8b5527062a5c12b89ed12ca516c10b86730cf22d2c07e8ce6839f020459b91f916a607045ac81bd16aa4e0c54b92bb0cc600aa0dcc081166e47e45a981c116b206f45aa9383152e27b433280190cf6129c4a98823059a2d24a378964832b0f8c128855d0cca085c3da929e81034e0c17791f916a606f45aa899d152e02048fc81bd13da2d4c0e08b59169206e401589551a8206520dcc1b92419020616a808116810706abd8b28837b33440dcc3b3165106d63f5891082f32ba4638848918e5041e00c810703f5051e81f8e0b206a19240c741178052150a01ac04b022e) (ReplayFast.packedGroup 6 0xc6cab882ed06d61ca2077c187016203b42a587e524d629743618481093a00645f4811b157103b63d5938900421162045c019207a40fc0458e0a81bf3dfc7b08f810d4a4c0a06ec24109d614e206bc1b10b2d034e9068fd0819f0a0c3df821e819b008416540cb8012026a055c037080d01b62bf88690b0d0026977936b1996120405580cb019a033c5f6937b02022fc49c0828b073e000c190831b092e02c416680812a5201b44758b6713be2f345dc91cb117200240f78628819b4dac24f8be881972fc40c380cb093e47949b58019011a3864055810104c603bc9c08003074e034c7c040cba6d60064055808d0202032c066826317e2033c33283f100060e9c7c08e1901de034e2f89577054a3f0a067d36b030e2faa066d36b003202ac240818717e22fac5ba8bc904a207ac51140cba6d62edc065936b030e30a43f0849f09024dec131937d07f60fc400180cc81974dac0558b7709024b54476892d106e23ac445855d04a2061c6148bab018b0f843b38233079a06cc90040aba41a000c062849f09024dec0c383b3074e56cc5f880ab083e032c9d9814c819748340f280c5011a05ec01a831d06d602342188552818b023441a40ab811a05ea053c1811fa22b8c292409582862622044c48b0461021e04a931528d501ae010838280731cbc99b91f0805b000c39081e3003a0fcc9c883f127020bd43e287c3047608f411f802d06da0f6403581a111be0074001839b0d5e00e421881ad00a500e66148adf022e00e424483451666030c602406b85ce251c0358019086207ea016c00307e208fc11e823b07e61f0c0f1801d05ea4e04390801700c602241af83db06c2029c5cb82e3051200b409880870135029e2fa86dd0ebe176a044c06303c6007400183f30f8a0fc411e839b05ea04140f1801d00060fcc3e283f1047a0e6c03180a705124eec3e382f5270248349c88721229a02ac06c86af1852005c30f84310856069c55580888157078c00e800307e61f141f8823d0736018c05393bb047e0bd49c0920d27221c848a685f5002e187c1b183cb0d5e30a4218842b034e27fc044cacf01121ad452281b10225029e2fa898715660372044ce2d1bc238ec0fc8dca810f195432d8a9c80d71a4437a4057936e1494a178530804300849b5806a8043005c035863d010e10ac218847303aa00841da808880431d3c0358057014e11cc31e8087086210ac0ea934f029217cc318861f052e02041f786ef08e64d243a0893b106623cc0ea89b7002e00ac2418355015614340a780210316097c07182f902e6074c0ed84b7194502ae0408023297a14944e9815f0766464c53840a7aaf601aa02bca85073e1c8405380810be61d3c4db801700d618f4043842b08621bbc30f934903aa0e84282934f02f205249ad83ef0a4a043c0a7870703161c7436e89ff0a9a1cf422480df048a24ec4b488f30056015c3f381730b42076c65140a7873e005c035863d010e10ac218852103aa022692f87c708fa004407b816d03a101ae044806b2b2a02ac0538089010e10c408887e9002e10ac21881ab03aa067407b81e08157029c2189308814f01ac055408980d6029c04440ab99a2033a053c519039502260358cd100d6021c9c089f480432bf458080210e3a08d4a444021960e2c042a7802080d70224078806a8113000c1bb8087003210dc21584310e9e17cc92081ab0c16033c2e3810706d602244f881011576240408f80d700564bbc9848263136e0f4c4d681c481134d3c0ce8abd22c6055c0cc825a810f0064218805280d3128403440858e3e0e8454a40618c06039a02bc1510e061772024c32100d5008e5f283b300460bbc5f280192b8e483439081b50b0e0a0c53b4023836e015c02480230e42281a011c04923f21fcc0114057809212046128be501da04ac024cc2500ae324c030802b010a32440ca8c9725de0184024408584ce1fd4aba8be480c30a5c5f24057a5ce061c024c04901b2054c5f28019076639fa024cbe500320e7c02b8c93030e18f421f805300920364745842503ce1804741405780ae0ef45f2405797ca015c67b8c9480af0e7c02b8afb01021a746128be5074231bc8be83fb023231e4113881d2bbe00aa02bc0810d3a2f9400c92ef06ba1c840628c830e5a3242024c1870952054a011c481030e45fc1ca401b847603d2009c049105a058c02080cb0026058400584d1102607f44098853008220b4065817102c613242688161001604d400d801309b605ac01186df280a015c27f8061019e05543b88017033d015e38494050a2a17dc4db85730055008e020807d1c45004e020882d02c2002c0b888531026004c011805706de28dc03e8df480af004c1b7881310a620b40b184c909a201040b0800b026a006c009802300ae018651b820680af033c1b58cd08047004c00d836b0559004e00d862d10a620b40b180130082134426d84c91026008ca478dfb1f5a130c27e93f31f39008e41681630026136c0148f8310a628da009c01b008220b40b0800b001a058c26884db0196206c40981590092008c71f80570612004c91a405789a2136c71f80570a8a07b202bc4db09a24494020815905de0c6491a90130c96285c88b842527e6440a011c049003601044168161001600340b184db0992206c4098889098613f401180570632270c1b3838500c2))) (q (q (ReplayFast.packedGroup 6 0x535c03c80e3049e04ba02fc00f06323f9c3259051051e007c00d82ef046e0244019918f039e226c029805f09be412421289850c02410a02fc00f071e4662023c047003601341b7837509920c6414780d502360294049809f014200648fc862d07e20fcc11e87c50f860e640788e7b0fce160c7819029207638544dd8fc0808f0dd4906401b8032006c01cc0032b8d006e8fc80610072011c02f85810bee000c688801b07e1017e01c8061008e47e42fb82110afa56cc07a404780c2008c14785f7008d00e6030836f004647e42fb8319051e00e4023c04706ea235201cc54b0afa017c2998ad500ea01fc01c83c5009231f201cc07500720f1403fd02709a23bd201cc43b016200e203acfeb09a23b7a01ccc7b01e600e49a28c7725023122036cedf0bd210048ca893480c34dec0118061003201b493e804d051e568c91a857d142201d402480f72b66452429287c7097a053c0af407d8006483203ac049051e014c0a485cf04d60342036d5b100c3008c00c8319009a0a3c03087ab26a21bdc08880d514f601b402492351632367405b4061851e006455695a280ab0ce41578ae6805f0124030802f051e006402985f5009e000c2158021063e078c00e8055241a1c8417a836d2b1205240ab80fa80ab0124027852106da05244e3805480cb48343909391014d0186024802f004200b202ac075029603ea017c019005d00ee8ec817d080100be024802f09da014c28c80210f560e3c046402f804200ec0178089043249947be8f8309aa008a017c2ef0076014c2158021005e003c6f58f831eea038401b91ed00b2466444d889f0b6e19243fc891308223ddc3368487024e1eac7be84d5020100ee0078053085600c411c8deb1cca47b4452881b12723d9c19080531cca003c7ba86510d263dda018c03112fa003a018c0ed0076003c2f58dc526c643ca017c2ef2a39003e085800f005e386401881c704f900c60178e19001e0a3c746803d00aa40fc7e1843720fe01841bc819a805f042c00783790062042c017819b000640fa018c03100fa40b2018c0652106042c017907f29be22743fe8129207e4eb482e800f051e3a3401880e70b7225ac7e188a11236178c9d395970992133c83d90750296109427e8455141a2b4203ec00f06da042a032c10b06f2003a017c61f085600bc82e400f8216000c007405d83ea511c05e400f9e0e017470c903f036200cc08688a510264fcc03e807f20ba002c06b9083004241fc2f18425001e5644009907503ea044405e405d886e04cc0328f0700ba01040868f8120fe229442988e28267023c316405d9e0e10dc83f85e30266420c15d82b1207e3f0c216905d00ba2174451810c80bb01741b7902c8267463c452889d10a61ff40998065139a3e0415d82b1207e26f47e141338352260c8169591026641d2086cf070082463c841802120fe178c202402fa0fe016401b80730042420c2f680270f8210144528853025240fc086827f1f020a3c01741298006042e9328f8080a3145ca0a404999a2064c0288bad00060124188405199a2077c024c05108623344024805081ff0e9c37240e19f023dcc3c88f8280a32664155805119a100d601a804b051e0022059c2bb1545029605280d4814f091c1f987c5014d028e165813e810f15748f888ed125a20dc475888b11ee12243ed83eb202a0f340ec820b0ece4034059879b0da60614051808702dd00fe0a9803f12d9021e070808681f31d4c123408d84be023202fca0b00bd03ae26d897480d33d1c0348f0480a3000c19092f306364e543f9850b2ada1a2c09e8af706d60d7c1b08a3900a1033ea9488ef126e21f43ef83a10312432407f81b3081502a6085824881470fbc07181288093000c31a80a30042012403189310d12081407c83610d1e4faa024c0030091028e01080a319a20dcc16c8049006a0444aa740a383923342037c53311d207dc2e88501015a5354054820f00b60bca034ca1d00a5019e03387150e1647e43984067a4fa000c06c831b01b2055438a87050e26028c13a80670f421e8c0b481350cb647e42bf91f5047603aa033c0a301b20554010818d0f864b643b991f925da028c389870504ea0364037814d00d20a8c067806682ab1c541b587050e260084037921b0eea233c9118191048605540b68a830842164c034414d829a1f4a0b8d27d01b1015e2d380f6801300244a14017802e015a044c009011102de00480b682db005c0e640fb802e03ea0b1c0090305034600b80d0824300240904161802e1b720afc0091501055600b8a6882a700240d64151802e106a0a7c01711f5053600b830c829300240ea4143801227d209ac017061d04c6004830a82570024a894127801208ba08fc009255d046e00492a082330024947411780122de2088c009283d035600480d481b3002406c410f80122ae2083c009158d04160048ada8203002458840f780121282079c00915dd032e0048acc811b0024583406980d200269c083b323f2032c0468009030e03ca078d35f0a8d03be04b93bf03ea192444d889f114e244c22391790a4e526a02ec38700ba0a62076c2790621024600c8e0c80df01bc010809080df01bc048c7cf03d203bc9538459284a1a2c0d7877124fa061c950959d24f61f9493580ed002e068c2bf80f1050e0a1443386df012103c60c3812125e6) (ReplayFast.packedGroup 6 0x89444d87f922c2115c00d400b802201c402480530146004c7bf800b006100960ec87d909121574012402f80220b2a016d2d511da24b441b88eb111615740624025804a056c2524029868a19ec4358925128a1aec149861f00220b22002c0051fb100968f888ed106e095c043815d0465001638f83ed23e223b449688ef126e21f441888eb0fc20e84864950f107602146e786d3027601dc311949910ba216c415891b10ea059c37e8357000a405200fc01102c9005602f831e800f004400340138d620052008c42d086e0044009862d003e0ad415d80010032012c11480b32822243442988572b0a000487980de803f1c843168013003e0076141801c803f18b404780130e42004421b801d11ca107200ec001007d004e219809a802310cc04d842d086e00443908aa113aa00640094011803210b421b801113aa01d4009c2bb000200d4085804b017e037c97080b2802301e421684330026046c2c280108027054490681108003000417780d90052003c01282ef052e01f2000c311004a0074000828f09da0de40098029001e008c022852102e900760148001001e0a3c02e401380020bbc8a680688003000400186d502621b5a000c2ef000200840164001805e00a4007801f0602000400981310052197c6fe8fe90bd20072017c029001e007c180800100260134177843300a604ac014865f1fde3fa40208098803f0004014800f003e410c074802f086618cc0208260805f03a42ef8091003b01640d880268003004c2168029084a10ac00040138052003c00e802f00f601cc2168039036200cc03f8e8b1d02177c21280530d4a476410e88a507c6004a03fc029001e10b418b80e90bbe00a40078039084a065c8ee407b8052003c017801d00f601fc18b86991b8a10cc502809900a501fe03d80291d0203a40488601086618cc134407b8052003c02c81b100fe01ec074407f83620164014800f0d3201ee2ef8026805f00a400f83171c9d00760178029001e0bbc8a6842b140a17a401c8073080a229440993ed003901ce0148e83062e410a00ec01d086210ac0898fbd00f500be07c80250fde00a40079149076e1c841e080290a36008c0228431086e00bc4f74071886e01a6218802e80bb00a4188837900ba3a3c7448e8109aa0db473e80c9125e228ca74405d80520c441bc838f0bd20c5c01e90512096135411588a112360db4ac09020808b0c4402e802905de1abc01c8103085a10cc02280530e4201e201cc0290071017601b8069099e0174264802500e60c441b6804f00522c3c0388e870006034a038c6af05de031c014831700fe411481080e9044a192404b826f0da6229445188451036180405d9043084a065a02ec02900b901a60148e8f00520c5c82840399b8a0c5c0484025804a00e202ec071062e213a01cc039062100961778170801b022408384891815002e005800f00a6000404686a51efe0094a8e400b813a00041654007813a1c82000c09d001e003402e8089000e10e41478053000205946a582491456022ca6f89af113622742ff85fd10e21ff430b87d70016410439f836f1266407c4ae811480171e4481840018bbe0a3c034809529be00dc44d88a5113a26bc10e8871105a1ff42dc85ff0bfa185c3eb873b015206c401395910026000400590770abe069426484fd09860d5c0b540959bae386c020873b09b609b2034c5df001a0224147836f00d202446eb8e0900824c6409d89af043a226c2dc83df2a0d01a62fb86ef0bbe537c01b889b114a227410e88710ffa1e0430b8733136e01a400f91751e020f7c04a40698362564400983e32091001e1478e17207a3c142f491d90362229407483010026001c7f7405d801e0a3c006809d00a6049409680690d4a00cc0d891ed0bd22294013800b00b2165c82d90812b22004c02e9072813b000c02440938f1625ca024d26500a6003c7bf86a5008647b444e87fd043a26bc30b85ff0bfa012437780e080931f5c697800f073e1cfc49981150f0e3dca016c049005902360248bea81130124614407f8092058a00ec049003901f602481ea80f301240a440758092050a036c04918d5019e0248c4c80c70124512405780ae49f4031806701b200841888bad07660b12033c0570642018603395c680af012402b927d00fa018c030816900da172430680ad00f201d203ec04d014901d6357831f00e901e603187a108962a6a03acbad00064b6a036c5f724fa1e8c03086db138a11242d38b9a80c71e8c3d089230e2a05b493e85a70092296c07b4061809211ac226856b01ed012ea8e8f74802b1a9400740098012005402595c70e2a1fa49a880630f4a1dd407f405f801a0c6a023ccb302d5002693e8009001b00e414180190019006e02480f6801b011c006800f0036132418c828f05de017c19d879100d9017e023800d001e006c18c82ef00be018402480410992102444f89131136229c8b485e91fe6192c03a9065013a506c222802b08ae15dc08b814900a501d6026807d014901860078047001a1e441778a8d0b76036a02fc00f00be16ec3258ff31fda01044af405f871e003c26485e90082465c204400d801e006c18c828f05de007c8288fe70c96017c074800d071e2a32006c00320623f9c147801f099210dc2a58d4d016202440d885e70156035c075889b001a002c09b813922d2)) (q (ReplayFast.packedGroup 5 0x34244802d1891004e1f08024801b018c041806680172ef41fd8013001601b495d8c0c801700042cd800d00162cca009c3b305062ac44ca87c326d208ec66683d906be23740b082ca801f0ecc14190e325e6047c09080cd0379002e0678c04800f0064003800b071e0de400b400b802e0a3c008800b0002006c029800f0bc6004c013401b8046005c0278425003e006c018920d2b1100c600b804f0296053c2718379000e00040dd81c300a2016c29f81f102ee00540f9401ba3f2006a00fc023002e0a3c008800b000e01c4000800f0bc600c40198223003e384c6e284cb007a08948cc88a10b76246c89c83791c3500ce0038017001e1094011804f0016000401990592066415c26594df031e22842dd891b2272417c27780648067003c005801700220a3c0118425000e178c018869f0d4601c400080331a9640ec73f9039028e269426594df031e10ec27a889b114a191c32587f9118a206c0918fe528a222f405784570e5e12c2019c059001618042f18017001e0004a6f8037031e47ac553889b114a22749fc86490e761fe443888130ffa18641b68379008d00c600080278cda245c45180348047000c00bc011000254740388017059637ac7b8800b011a004c029842504063dd4a6f860100b2226c8f580270ff21ccc39d81a9275e3e0c27987210411005e005800700e200040ac839f06ee499400781dd1f063df46979273002202746f584251eea010c01d84d5031e180402c889b114a22744d985bb0c8e192432287f910261ff43518215275e1cd465e8619004e045427b82532a4d002e008807100022a8c038828f001e17a401a88a112360db48158071000e003c2f4907906f20e3c84084d52b01001e038800b0b4e001a005c001001e002c008828f002e014c01180130bbe00d444e889f0ffa244c8b7866a8047002c147801700a60044038800f1d1619641478e8b0022385c00085e90125005e276800b051e004400780710002005c74585e9006a00c4831806f004641cc26783792101005e276800b051e013c2128033003614ec037846d00b6006c23584570046178c008800f006a226c44f87f9002e383c7098601081a133c2798e1b0a4a015c06e4017803611ac22b80230bc6003c01b94512086415c74180c1099e3fa482f80af0bee015c06e80168067178c276800b051e00440078035113a00cc3fe905300720de483240398172000c81a4035844a47646e24033801e19241b6828f0022000444d87f90062371473e8e8304de18049d888f909e61b2c36986d906f218ac75f4031914a206c01e80ee8017003c03880110016051421280311eea3dfc6f58e6500b2) (q (ReplayFast.packedGroup 4 0x1aac00c40058002001c0078003241a0114264801109120012008c0010021001600080070aba00140218035002500860078003048d006e0008021201a00ca007c00f003600a2015c0c3001a007c01f40258002001c01b80390056009401d40078002001a016c02d0066033c0214007800e0222022c00716ed010e0038c108083001c61e403f800e305a01ec007188500ee0038b3c8073001c60f4037800e283a01ac00713f500ce0038b348063001c59f402f800e3052016c007183500ae0038c3a8043001c59c4019800e30d200ac0070195004661380078022008400381bd003100460088015001e006405a90e28033003c00c4029805e0022005c0550015009e17a800a80470ae4005401fa2fa002a00ec29f0015003e1d9800e8037001c0354019a7220022007c3b50013003c00483a724190026004802a801f003c00495b30055003e9b8808117da47e403a80cf179500260048bef010247e408c808d00ea2fa408789e525aa05045d6802d01ca00645ea4009a4fa003c8fc87e901fa0024030890a80330474005401780220074000951d0032294a007c0011759003624489590051002e8fc8bbd19ee31445de83b3001648340078bbc801700340058001181d0036abd8bbc8017041400582971779002e015800b077a2ef2005c2570016) (ReplayFast.packedGroup 2 0x23f2000400a937b0012001c0008021001e000cae38005008200c401e87e1091200aa002c0010042003c001920d008a0fc411d800d003e002c01382cd0212007400b802300360044002802d201a004a008c001004a0f8401c400d800e003c00187d9001a0042009c001005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30726 : (runProg 6 (evenMask 217) (s30726,get4 s30726 0) p30726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h88 h90 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s30726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R Z7423 u94 94),(R u1 Z3 1)⟩,⟨Z690,(R (R Z4278 u38 38) u102 102),Z690,Z690⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5311 u20 20),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z6782 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3579,(R Z7565 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z889 u26 26),Z4708,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2030,Z5698,Z2030,Z2030⟩,⟨(R u63 Z2823 63),(R (R Z6948 u88 88) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z353,Z3773,Z7783,Z353⟩,⟨Z1085,(R (R Z4872 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u108 Z2219 108),(R Z6059 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2992,(R Z7089 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z507,(R (R Z4016 u38 38) u102 102),Z507,Z507⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5118 u38 38) u102 102),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2397,(R (R Z6525 u94 94) u118 118),Z2397,Z2397⟩,⟨Z3177,(R (R Z7213 u88 88) u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,(R (R Z7490 u88 88) u94 94),(R u65 Z27 65)⟩,⟨(R Z722 u94 94),Z4348,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1808,Z5362,Z1808,Z1808⟩,⟨Z2652,Z6812,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R Z7610 u118 118),(R u65 Z225 65)⟩,⟨Z951,Z4755,Z951,Z951⟩,⟨(R Z2080 u102 102),(R (R Z5806 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2862,(R Z6971 u94 94),Z2862,Z2862⟩⟩,⟨⟨Z380,Z3829,Z7839,Z380⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z4912 u38 38) u102 102),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6143,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3031 63),(R Z7120 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4088 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,Z5183,Z1404,Z1404⟩,⟨(R Z2477 u44 44),Z6639,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3209,Z7272,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3463,(R Z7511 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z746 79),Z4492,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5416,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2695,Z6878,Z2695,Z2695⟩⟩,⟨⟨(R Z272 u38 38),Z3690,(R Z7639 u94 94),(R Z272 u38 38)⟩,⟨Z1016,(R Z4781 u20 20),Z1016,Z1016⟩,⟨Z2131,Z5838,Z2131,Z2131⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7034 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z423 1),Z3868,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1185,(R (R Z4957 u38 38) u102 102),Z1185,Z1185⟩,⟨Z2342,Z6231,Z2342,Z2342⟩,⟨(R Z3095 u44 44),Z7151,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z602,(R (R Z4154 u38 38) u102 102),Z602,Z602⟩,⟨(R u96 Z1439 96),(R Z5215 u20 20),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2526 113),Z6713,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),(R Z7316 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R Z7539 u88 88),(R u65 Z116 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4628,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1989,Z5491,Z1989,Z1989⟩,⟨Z2762,Z6900,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z305 15),Z3737,(R Z7714 u94 94),(R u15 Z305 15)⟩,⟨Z1064,Z4810,Z1064,Z1064⟩,⟨(R u108 Z2165 108),(R Z5975 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2947 113),Z7069,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z3938 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1268 90),Z5047,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2369 u38 38),(R Z6407 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3125 63),(R Z7174 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4204 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5257 u20 20),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6741,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R Z7397 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R (R Z7442 u94 94) u118 118),(R u1 Z8 1)⟩,⟨Z694,Z4296,Z694,Z694⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5320,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6793 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3587,(R Z7580 u94 94),(R u100 Z183 100)⟩,⟨(R u90 Z904 90),Z4724,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2050,(R (R Z5793 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u127 Z2834 127),(R Z6955 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z364,Z3795,Z7800,Z364⟩,⟨Z1089,Z4880,Z1089,Z1089⟩,⟨Z2241,Z6079,Z2241,Z2241⟩,⟨Z3002,(R Z7094 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),Z4044,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1350,(R (R Z5158 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2401,Z6579,Z2401,Z2401⟩,⟨Z3188,Z7226,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7497 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z730 15),Z4362,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1851 100),(R (R Z5387 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6827 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,Z7615,(R u65 Z233 65)⟩,⟨Z966,Z4762,Z966,Z966⟩,⟨Z2096,(R (R Z5812 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2873,(R Z6985 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z394,Z3842,(R Z7851 u118 118),Z394⟩,⟨Z1136,(R (R (R Z4928 u20 20) u38 38) u102 102),Z1136,Z1136⟩,⟨Z2300,Z6159,Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R Z7125 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,⟨(R u90 Z1422 90),(R Z5195 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u108 Z2492 108),Z6649,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7280,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R (R Z7516 u88 88) u94 94),(R u65 Z64 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4508,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1911,(R (R Z5445 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6882,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z281,Z3701,Z7670,Z281⟩,⟨(R Z1021 u88 88),Z4786,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7042 u94 94),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4993 u38 38) u102 102),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2347,Z6347,Z2347,Z2347⟩,⟨(R u108 Z3105 108),(R Z7156 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4168,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1464,(R Z5221 u20 20),Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R Z6720 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),Z7326,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R Z7548 u88 88),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4640,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2004,Z5503,Z2004,Z2004⟩,⟨Z2775,Z6914,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z318 15),Z3756,(R Z7719 u94 94),(R u15 Z318 15)⟩,⟨Z1072,(R (R Z4829 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2172,Z6003,Z2172,Z2172⟩,⟨(R u113 Z2956 113),Z7075,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3978,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1317 90),(R Z5061 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2375,Z6437,Z2375,Z2375⟩,⟨(R u63 Z3137 63),(R Z7191 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4220 u20 20) u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R (R Z5281 u20 20) u38 38) u102 102),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6747,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7402 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7473,(R u65 Z19 65)⟩,⟨Z706,Z4312,Z706,Z706⟩,⟨(R (R Z1788 u33 33) u36 36),Z5340,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2624 113),(R Z6799 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z188,Z3595,(R Z7585 u94 94),Z188⟩,⟨Z913,(R Z4734 u20 20),Z913,Z913⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5798 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z6960 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z370,Z3811,Z7814,Z370⟩,⟨Z1093,Z4888,Z1093,Z1093⟩,⟨(R u108 Z2274 108),Z6099,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3008,Z7100,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z530 15),(R Z4056 u20 20),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1375,(R (R Z5162 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6599,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R Z7239 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R (R Z7501 u88 88) u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z734 15),(R (R Z4436 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5397,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 Z2683 100),(R Z6836 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z247,Z3651,Z7622,Z247⟩,⟨Z999,(R Z4768 u20 20),Z999,Z999⟩,⟨(R Z2108 u33 33),(R (R Z5816 u38 38) u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2878,Z7006,Z2878,Z2878⟩⟩,⟨⟨(R Z404 u88 88),Z3854,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1155,(R Z4936 u20 20),Z1155,Z1155⟩,⟨Z2319,(R Z6179 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z7141,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,⟨(R u96 Z1427 96),(R Z5204 u20 20),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2509 49),Z6669,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),(R Z7290 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R (R Z7521 u88 88) u94 94),Z88⟩,⟨(R u15 Z762 15),(R (R Z4600 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R (R Z5477 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z6888,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z290,Z3716,Z7684,Z290⟩,⟨Z1046,Z4795,Z1046,Z1046⟩,⟨(R u34 Z2145 34),Z5864,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u49 Z2920 49),Z7052,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1235,(R (R Z5024 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2352,(R Z6373 u88 88),Z2352,Z2352⟩,⟨Z3112,(R Z7161 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z612,Z4184,Z612,Z612⟩,⟨Z1473,(R Z5244 u20 20),Z1473,Z1473⟩,⟨(R u113 Z2534 113),(R Z6729 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R Z7350 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R Z7553 u88 88),Z139⟩,⟨(R u113 (R u65 Z847 65) 113),Z4664,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,(R (R Z5621 u38 38) u102 102),Z2016,Z2016⟩,⟨(R Z2779 u38 38),Z6929,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3761,(R (R Z7728 u94 94) u118 118),(R u79 Z334 79)⟩,⟨Z1077,Z4841,Z1077,Z1077⟩,⟨(R Z2187 u98 98),(R Z6023 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2966,(R Z7080 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z492,(R Z3984 u20 20),Z492,Z492⟩,⟨(R u90 Z1324 90),(R Z5070 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2381,Z6459,Z2381,Z2381⟩,⟨(R u127 Z3152 127),(R Z7203 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4240 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5288 u20 20),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6755,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3298 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R Z7486 u118 118),(R u65 Z23 65)⟩,⟨Z715,Z4324,Z715,Z715⟩,⟨(R u100 Z1797 100),(R (R Z5354 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2635 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z7599,(R u1 Z206 1)⟩,⟨(R Z941 u20 20),Z4747,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2064,(R (R Z5802 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u127 Z2852 127),Z6967,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z376,Z3820,Z7829,Z376⟩,⟨Z1108,Z4899,Z1108,Z1108⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6125 u94 94),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3012,(R Z7105 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z544 79),Z4072,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1390 u95 95),Z5173,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,(R (R Z7246 u94 94) u118 118),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z7506 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z741 15),Z4464,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5412,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u100 Z2690 100),Z6862,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z268,Z3680,(R Z7630 u118 118),Z268⟩,⟨Z1006,(R (R (R Z4775 u20 20) u38 38) u102 102),Z1006,Z1006⟩,⟨Z2116,Z5826,Z2116,Z2116⟩,⟨Z2883,(R Z7020 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4948,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2329,Z6211,Z2329,Z2329⟩,⟨Z3082,Z7146,Z3082,Z3082⟩⟩,⟨⟨Z593,Z4132,Z593,Z593⟩,⟨(R u90 Z1435 90),(R Z5209 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2515 49),Z6697,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7305 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R Z7535 u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z785 79),(R (R Z4609 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1978,Z5481,Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6895,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3722,(R Z7704 u94 94),(R Z297 u102 102)⟩,⟨Z1053,Z4800,Z1053,Z1053⟩,⟨Z2155,Z5870,Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z7061,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3902,Z459,Z459⟩,⟨(R u90 Z1262 90),(R (R Z5028 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2360,(R Z6391 u88 88),Z2360,Z2360⟩,⟨(R u108 Z3116 108),Z7169,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4192 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5252 u20 20),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2539 113),Z6735,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),(R Z7381 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3561,(R Z7561 u88 88),(R Z163 u36 36)⟩,⟨Z864,Z4694,Z864,Z864⟩,⟨Z2025,(R (R Z5673 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u63 Z2814 63),Z6943,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,(R (R Z7732 u94 94) u118 118),(R u79 Z343 79)⟩,⟨Z1081,(R (R Z4868 u38 38) u102 102),Z1081,Z1081⟩,⟨(R Z2212 u44 44),Z6043,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2987 u26 26),(R (R Z7084 u88 88) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),Z4000,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1334 90),Z5085,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2390,(R Z6511 u94 94),Z2390,Z2390⟩,⟨(R u127 Z3163 127),(R Z7208 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z677,Z4254,Z677,Z677⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5303 u20 20),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6762 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3318,Z7419,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R Z7437 u94 94),(R u1 Z4 1)⟩,⟨Z691,(R (R Z4280 u38 38) u102 102),Z691,Z691⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5312 u20 20),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6790,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3581,(R (R Z7566 u88 88) u118 118),(R u100 Z174 100)⟩,⟨(R u90 Z901 90),Z4712,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2038,(R (R Z5789 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u63 Z2824 63),(R Z6950 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3774,Z7786,Z354⟩,⟨Z1086,(R (R Z4873 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u108 Z2223 108),Z6067,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2997,(R Z7091 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,⟨(R (R u90 Z1340 90) u94 94),Z5126,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R Z2398 u102 102),(R (R Z6527 u94 94) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3182,(R Z7214 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,(R Z7492 u88 88),(R u65 Z28 65)⟩,⟨(R Z723 u94 94),Z4352,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1817,(R (R Z5382 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2658,Z6814,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z226 65),Z3639,Z7611,(R u65 Z226 65)⟩,⟨Z961,Z4756,Z961,Z961⟩,⟨Z2083,(R (R Z5807 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2870,Z6975,Z2870,Z2870⟩⟩,⟨⟨Z383,Z3830,Z7841,Z383⟩,⟨Z1129,(R Z4921 u20 20),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6147,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3036 63),(R Z7121 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4092,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z5186,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨Z2478,Z6643,Z2478,Z2478⟩,⟨Z3215,Z7275,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3464,(R (R Z7513 u88 88) u94 94),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z747 79),Z4496,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5417,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2700,(R Z6879 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R Z273 u38 38),Z3691,(R (R Z7641 u94 94) u118 118),(R Z273 u38 38)⟩,⟨(R Z1017 u88 88),(R Z4782 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨(R (R Z2908 u88 88) u118 118),Z7035,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1186,Z4959,Z1186,Z1186⟩,⟨Z2343,Z6323,Z2343,Z2343⟩,⟨(R Z3096 u44 44),Z7152,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4156 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1447,(R Z5218 u20 20),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6714,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7543 u88 88),(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4632,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1990,Z5492,Z1990,Z1990⟩,⟨Z2764,Z6902,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3739,(R Z7715 u94 94),(R u15 Z308 15)⟩,⟨Z1069,Z4811,Z1069,Z1069⟩,⟨(R u108 Z2166 108),(R Z5987 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2952 113),(R Z7071 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3950,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1271 90),(R Z5057 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2370 u38 38),Z6423,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3126 63),(R Z7177 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4208 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6742,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3291 127),(R Z7398 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7467,(R u1 Z9 1)⟩,⟨Z695,Z4298,Z695,Z695⟩,⟨Z1783,Z5323,Z1783,Z1783⟩,⟨(R u113 Z2621 113),(R Z6794 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3589,(R Z7581 u94 94),(R u100 Z185 100)⟩,⟨(R u90 Z905 90),Z4728,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5794 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R Z6956 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z365,Z3799,Z7802,Z365⟩,⟨Z1090,Z4881,Z1090,Z1090⟩,⟨(R u108 Z2269 108),Z6087,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u90 Z3004 90),(R Z7096 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4046,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z5159 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6587,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3190,(R Z7227 u94 94),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R Z7498 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z731 15),Z4364,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5388 u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6828,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3645,Z7617,(R u65 Z237 65)⟩,⟨Z967,Z4764,Z967,Z967⟩,⟨(R Z2104 u33 33),(R (R Z5813 u38 38) u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2874,(R Z6989 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R Z400 u88 88),Z3845,(R Z7852 u118 118),(R Z400 u88 88)⟩,⟨Z1148,(R Z4930 u20 20),Z1148,Z1148⟩,⟨Z2302,(R Z6163 u118 118),Z2302,Z2302⟩,⟨(R u127 Z3057 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z4108,Z567,Z567⟩,⟨(R u90 Z1423 90),(R Z5196 u20 20),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2493 108),Z6659,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7281 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R (R Z7518 u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z758,Z4512,Z758,Z758⟩,⟨Z1912,Z5447,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z6883 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3703,(R Z7671 u118 118),Z284⟩,⟨(R Z1022 u88 88),Z4787,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u34 Z2141 34),Z5853,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2912,Z7047,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5021 u38 38) u102 102),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2348,(R Z6353 u88 88),Z2348,Z2348⟩,⟨Z3106,Z7157,Z3106,Z3106⟩⟩,⟨⟨Z608,Z4172,Z608,Z608⟩,⟨Z1465,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6724,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7330 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R Z7549 u88 88),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4648,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,Z5506,Z2006,Z2006⟩,⟨(R Z2776 u38 38),(R Z6915 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3758,(R (R Z7721 u94 94) u118 118),(R u15 Z320 15)⟩,⟨Z1074,Z4835,Z1074,Z1074⟩,⟨(R u108 Z2174 108),Z6007,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2958 113),Z7076,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,Z3980,Z486,Z486⟩,⟨(R u90 Z1318 90),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2377,(R Z6441 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3139 63),Z7195,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4224 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6750 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z7405 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7478,(R u65 Z20 65)⟩,⟨Z708,Z4318,Z708,Z708⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5343 u38 38) u102 102),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),(R Z6800 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3596,(R (R Z7586 u94 94) u118 118),Z194⟩,⟨Z917,Z4735,Z917,Z917⟩,⟨(R u100 Z2061 100),(R (R Z5799 u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2847 127),Z6962,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,Z3813,Z7816,Z372⟩,⟨Z1094,Z4891,Z1094,Z1094⟩,⟨(R u108 Z2275 108),Z6103,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u90 Z3009 90),Z7101,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4060,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,(R (R Z5163 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6603,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,(R Z7240 u94 94),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R Z7503 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z736 15),Z4440,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5398,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2684,(R (R Z6837 u94 94) u118 118),Z2684,Z2684⟩⟩,⟨⟨Z249,Z3661,Z7627,Z249⟩,⟨Z1000,(R Z4769 u20 20),Z1000,Z1000⟩,⟨(R Z2109 u33 33),Z5817,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2880,(R Z7007 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R Z405 u88 88),Z3858,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1167,Z4937,Z1167,Z1167⟩,⟨Z2326,Z6199,Z2326,Z2326⟩,⟨Z3071,(R Z7143 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),(R Z4122 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5205 u20 20),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R u49 Z2510 49),Z6671,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z7291,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7531 u88 88),(R u1 Z89 1)⟩,⟨(R u15 Z763 15),(R (R Z4604 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),(R (R Z5478 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6890 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z294,Z3718,(R Z7685 u118 118),Z294⟩,⟨Z1048,Z4796,Z1048,Z1048⟩,⟨Z2146,Z5865,Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R Z7054 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1257 u26 26),(R (R Z5025 u38 38) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2354,(R Z6375 u88 88),Z2354,Z2354⟩,⟨(R u108 Z3113 108),Z7162,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨Z1490,(R Z5246 u20 20),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6730,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7351 u94 94) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R Z7554 u88 88),Z141⟩,⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,(R (R Z5622 u38 38) u102 102),Z2019,Z2019⟩,⟨Z2806,(R Z6930 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3762,(R Z7729 u94 94),(R u79 Z335 79)⟩,⟨Z1078,Z4846,Z1078,Z1078⟩,⟨Z2189,Z6027,Z2189,Z2189⟩,⟨Z2976,Z7081,Z2976,Z2976⟩⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,⟨(R u90 Z1328 90),(R Z5071 u20 20),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2384,Z6467,Z2384,Z2384⟩,⟨(R u127 Z3153 127),(R (R Z7204 u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4244 u20 20),Z669,Z669⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5289 u20 20),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2569 113),Z6758,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7410 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7487,(R u65 Z24 65)⟩,⟨(R Z718 u94 94),(R (R Z4336 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1798 100),Z5359,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2636 113),(R Z6805 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3632,Z7601,(R u1 Z212 1)⟩,⟨Z948,Z4748,Z948,Z948⟩,⟨Z2065,(R (R Z5803 u38 38) u102 102),Z2065,Z2065⟩,⟨Z2855,Z6968,Z2855,Z2855⟩⟩,⟨⟨Z377,Z3823,(R Z7830 u118 118),Z377⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4901,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6127 u94 94),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3018,Z7106,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z545 79),Z4076,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1392 u95 95),Z5174,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,(R Z6623 u118 118),Z2454,Z2454⟩,⟨Z3200,(R Z7263 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z7508 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z742 79),Z4468,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z5413,Z1871,Z1871⟩,⟨Z2691,(R Z6867 u118 118),Z2691,Z2691⟩⟩,⟨⟨(R Z269 u38 38),Z3684,Z7631,(R Z269 u38 38)⟩,⟨Z1010,(R Z4776 u20 20),Z1010,Z1010⟩,⟨Z2121,Z5828,Z2121,Z2121⟩,⟨Z2884,Z7021,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4949,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2330,Z6219,Z2330,Z2330⟩,⟨Z3086,Z7148,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z595 108),Z4140,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1436 90),(R Z5210 u20 20),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2518 49),(R Z6703 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R Z7536 u88 88),(R u1 Z101 1)⟩,⟨(R u79 Z786 79),(R (R Z4612 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1980,Z5485,Z1980,Z1980⟩,⟨(R u113 Z2745 113),Z6897,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3724,(R Z7708 u94 94),(R Z298 u102 102)⟩,⟨Z1057,(R (R Z4804 u38 38) u102 102),Z1057,Z1057⟩,⟨(R u34 Z2156 34),Z5955,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u113 Z2940 113),(R Z7066 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z460,(R Z3906 u20 20),Z460,Z460⟩,⟨(R u90 Z1264 90),Z5030,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2361,(R (R Z6395 u88 88) u118 118),Z2361,Z2361⟩,⟨(R u108 Z3117 108),(R Z7170 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4194 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5254 u20 20),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),Z6736,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z7382,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3572,(R (R Z7562 u88 88) u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z886 u20 20) u26 26),Z4696,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2027,(R (R Z5676 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u63 Z2815 63),(R Z6944 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3767,Z7779,(R u79 Z344 79)⟩,⟨Z1082,(R (R Z4869 u38 38) u102 102),Z1082,Z1082⟩,⟨(R Z2214 u44 44),(R Z6047 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2989 u26 26),(R Z7086 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4001,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u90 Z1335 90) u94 94),(R (R Z5093 u38 38) u102 102),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2393,(R Z6519 u94 94),Z2393,Z2393⟩,⟨(R u127 Z3164 127),(R Z7209 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z683,Z4261,Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5307 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6763,Z2594,Z2594⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R Z7440 u94 94),(R u1 Z5 1)⟩,⟨Z692,Z4284,Z692,Z692⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5314,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2606 49),(R Z6791 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3582,Z7572,(R u100 Z176 100)⟩,⟨Z902,Z4716,Z902,Z902⟩,⟨Z2039,(R (R Z5790 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u63 Z2826 63),(R Z6952 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z356,Z3793,Z7793,Z356⟩,⟨Z1087,(R (R Z4874 u38 38) u102 102),Z1087,Z1087⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u90 Z2998 90),(R Z7092 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z513 15),Z4028,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1341,(R (R Z5129 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2399 u102 102),Z6571,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3184,Z7218,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7494 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z727 15),Z4357,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5383 u38 38) u102 102),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6816 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,Z7612,(R u65 Z227 65)⟩,⟨Z964,(R (R Z4759 u38 38) u102 102),Z964,Z964⟩,⟨Z2084,(R (R Z5810 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2871,(R Z6980 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z390,Z3831,(R Z7842 u118 118),Z390⟩,⟨Z1130,(R Z4922 u20 20),Z1130,Z1130⟩,⟨(R u108 Z2291 108),Z6153,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3037 63),(R Z7122 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4098,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),Z5189,(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨(R Z2479 u44 44),(R Z6645 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7276 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R Z7514 u88 88) u94 94),(R u65 Z62 65)⟩,⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z5434 u38 38) u102 102),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2701 49),Z6880,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z275,Z3697,(R Z7642 u94 94),Z275⟩,⟨(R Z1018 u88 88),(R Z4783 u20 20),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2134,Z5846,Z2134,Z2134⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7036 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z4963,Z1192,Z1192⟩,⟨Z2344,Z6339,Z2344,Z2344⟩,⟨(R Z3097 u44 44),Z7154,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z605,Z4160,Z605,Z605⟩,⟨Z1452,(R Z5219 u20 20),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z6717 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R Z7319 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R Z7545 u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4636,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,Z5493,Z2001,Z2001⟩,⟨Z2768,(R Z6903 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3745,(R (R Z7716 u94 94) u118 118),(R u15 Z309 15)⟩,⟨Z1070,Z4812,Z1070,Z1070⟩,⟨Z2168,Z5995,Z2168,Z2168⟩,⟨(R u113 Z2953 113),Z7073,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3966,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1287,(R Z5058 u20 20),Z1287,Z1287⟩,⟨(R Z2373 u38 38),Z6425,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3127 63),(R Z7186 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4217 u20 20) u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R (R Z5278 u20 20) u38 38) u102 102),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u49 Z2545 49),Z6744,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7399 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z7471,(R u1 Z12 1)⟩,⟨Z702,Z4300,Z702,Z702⟩,⟨(R (R Z1786 u33 33) u36 36),Z5325,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3591,(R Z7582 u94 94),(R u100 Z186 100)⟩,⟨(R u90 Z908 90),Z4732,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5795 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6957 u88 88) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,Z3800,Z7804,Z366⟩,⟨Z1091,Z4882,Z1091,Z1091⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6091,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u90 Z3006 90),Z7098,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4048,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1366,(R (R Z5160 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6591,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3192,Z7229,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R (R Z7499 u88 88) u118 118),(R u65 Z34 65)⟩,⟨(R u15 Z732 15),Z4366,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5389 u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2678,(R Z6832 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3647,Z7620,(R u65 Z238 65)⟩,⟨Z969,Z4765,Z969,Z969⟩,⟨(R Z2105 u33 33),(R (R Z5814 u38 38) u102 102),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2875,(R (R Z6990 u94 94) u118 118),Z2875,Z2875⟩⟩,⟨⟨Z401,Z3847,Z401,Z401⟩,⟨Z1153,(R Z4933 u20 20),Z1153,Z1153⟩,⟨Z2313,Z6167,Z2313,Z2313⟩,⟨(R u127 Z3061 127),Z7138,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z568,Z4112,Z568,Z568⟩,⟨(R u90 Z1424 90),(R (R (R Z5199 u20 20) u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2494,Z6663,Z2494,Z2494⟩,⟨(R (R Z3229 u94 94) u118 118),Z7282,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R (R Z7519 u88 88) u94 94),(R u65 Z67 65)⟩,⟨(R u15 Z759 15),(R (R Z4592 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z5451,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2713 49),Z6886,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z285,Z3704,Z7672,Z285⟩,⟨Z1023,(R (R Z4790 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2143,Z5855,Z2143,Z2143⟩,⟨(R u49 Z2914 49),Z7049,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1205 u20 20),(R (R Z5022 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2349,(R (R Z6357 u88 88) u94 94),Z2349,Z2349⟩,⟨(R u108 Z3109 108),Z7159,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4176,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1470,(R Z5239 u20 20),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6727,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z7331,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R (R Z7550 u88 88) u118 118),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4658,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2007,Z5507,Z2007,Z2007⟩,⟨(R Z2777 u38 38),Z6916,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3759,(R Z7722 u94 94),(R u79 Z328 79)⟩,⟨Z1075,Z4837,Z1075,Z1075⟩,⟨(R u108 Z2175 108),Z6015,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2961,Z7078,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z488 90),(R Z3981 u20 20),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1322 90),(R Z5066 u20 20),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2378,(R Z6443 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3140 63),Z7198,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4232 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6751,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3296 127),(R Z7407 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z7484 u118 118),(R u65 Z21 65)⟩,⟨Z710,Z4320,Z710,Z710⟩,⟨(R Z1791 u33 33),Z5348,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2633 113),(R Z6802 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3604,(R Z7587 u94 94),(R u1 Z200 1)⟩,⟨Z935,Z4736,Z935,Z935⟩,⟨(R u100 Z2062 100),(R (R Z5800 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z2849 127),Z6964,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z374,Z3814,(R Z7817 u118 118),Z374⟩,⟨Z1095,Z4897,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6111,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u90 Z3010 90),Z7103,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4062,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1388 u95 95),(R (R Z5164 u38 38) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,(R Z7241 u94 94),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z7504 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z737 15),Z4448,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1863 100),Z5399,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2685 100),(R Z6838 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z258,Z3663,(R Z7628 u118 118),Z258⟩,⟨Z1004,(R Z4771 u20 20),Z1004,Z1004⟩,⟨Z2110,Z5819,Z2110,Z2110⟩,⟨Z2881,Z7013,Z2881,Z2881⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1168,Z4940,Z1168,Z1168⟩,⟨Z2327,Z6203,Z2327,Z2327⟩,⟨Z3073,Z7144,Z3073,Z3073⟩⟩,⟨⟨(R Z588 u44 44),(R Z4124 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5206 u20 20),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u49 Z2511 49),Z6691,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R Z7292 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R Z7532 u88 88),(R u1 Z90 1)⟩,⟨(R u15 Z765 15),(R (R Z4606 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R Z5479 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6893,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R Z7687 u118 118),(R Z295 u102 102)⟩,⟨Z1051,Z4797,Z1051,Z1051⟩,⟨(R u34 Z2153 34),Z5867,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u49 Z2926 49),Z7055,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1259 u26 26),(R (R Z5026 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2355,(R Z6379 u88 88),Z2355,Z2355⟩,⟨(R u108 Z3114 108),Z7167,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4189 u20 20),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z5249 u20 20) u38 38) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z6733,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z7368 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3559,(R (R Z7555 u88 88) u118 118),Z146⟩,⟨(R u113 (R u65 Z856 65) 113),Z4684,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,Z5643,Z2022,Z2022⟩,⟨(R u63 Z2808 63),(R Z6932 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R (R Z7730 u94 94) u118 118),(R u79 Z340 79)⟩,⟨Z1079,Z4847,Z1079,Z1079⟩,⟨Z2203,Z6031,Z2203,Z2203⟩,⟨Z2977,(R Z7082 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z497 90),Z3990,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1329 90),(R Z5072 u20 20),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2386,(R Z6499 u94 94),Z2386,Z2386⟩,⟨(R u127 Z3154 127),(R Z7206 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R Z4248 u20 20),Z671,Z671⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5295 u20 20),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2571 113),Z6760,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7411,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R Z7488 u118 118),(R u65 Z25 65)⟩,⟨(R Z720 u94 94),Z4340,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1799 100),Z5360,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2645,(R Z6807 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R Z7603 u118 118),(R u1 Z213 1)⟩,⟨Z949,(R Z4751 u20 20),Z949,Z949⟩,⟨(R u100 Z2073 100),(R (R Z5804 u38 38) u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2859,(R Z6969 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z378,Z3826,Z7831,Z378⟩,⟨(R (R Z1125 u88 88) u118 118),Z4902,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6135,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3024 63),Z7111,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4085 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1393 u95 95),Z5177,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2475 u44 44),Z6627,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3201,Z7264,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3460,(R Z7509 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z743 79),(R (R Z4480 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,Z5414,Z1885,Z1885⟩,⟨(R u100 Z2692 100),Z6870,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3686,(R Z7632 u118 118),(R Z270 u38 38)⟩,⟨Z1011,(R Z4777 u20 20),Z1011,Z1011⟩,⟨Z2122,Z5833,Z2122,Z2122⟩,⟨Z2885,Z7023,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4950,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2338,Z6223,Z2338,Z2338⟩,⟨(R Z3092 u44 44),Z7149,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,⟨(R u96 Z1437 96),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6707,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3244 63),(R Z7311 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R (R Z7537 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4616 u38 38) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1983,Z5488,Z1983,Z1983⟩,⟨Z2755,Z6898,Z2755,Z2755⟩⟩,⟨⟨(R Z299 u102 102),Z3733,(R (R Z7710 u94 94) u118 118),(R Z299 u102 102)⟩,⟨Z1058,Z4806,Z1058,Z1058⟩,⟨(R Z2159 u44 44),Z5959,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2943 113),Z7067,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z470,Z3914,Z470,Z470⟩,⟨(R u90 Z1265 90),Z5037,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2364,(R Z6399 u88 88),Z2364,Z2364⟩,⟨Z3119,Z7171,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z632 15),(R Z4196 u20 20),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1508,(R Z5255 u20 20),Z1508,Z1508⟩,⟨Z2541,(R Z6737 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z7387,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3575,(R Z7563 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z887 u20 20),Z4700,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2028,(R (R Z5677 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u63 Z2820 63),(R Z6946 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3769,(R Z7780 u118 118),(R u79 Z346 79)⟩,⟨Z1083,(R (R Z4870 u38 38) u102 102),Z1083,Z1083⟩,⟨(R u108 Z2217 108),Z6049,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2990 u26 26),(R Z7087 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,⟨(R (R u90 Z1336 90) u94 94),Z5095,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R Z2395 u102 102),(R Z6521 u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),(R Z7211 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4264,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5308 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6779 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,(R Z7421 u118 118),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R Z7441 u94 94),(R u1 Z6 1)⟩,⟨Z693,Z4292,Z693,Z693⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5318 u38 38) u102 102),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u49 Z2608 49),Z6792,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3585,(R Z7579 u94 94),(R u100 Z177 100)⟩,⟨Z903,Z4720,Z903,Z903⟩,⟨Z2040,(R (R Z5792 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2829,(R Z6953 u88 88),Z2829,Z2829⟩⟩,⟨⟨Z357,Z3794,(R Z7796 u118 118),Z357⟩,⟨Z1088,(R (R Z4875 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2230,Z6075,Z2230,Z2230⟩,⟨(R u90 Z3001 90),(R (R Z7093 u88 88) u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4040,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1343,(R (R Z5157 u38 38) u102 102),Z1343,Z1343⟩,⟨(R Z2400 u102 102),Z6575,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3186,Z7224,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R Z7495 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z728 15),Z4360,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1850 100),(R (R Z5386 u38 38) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6817,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z7614,(R u65 Z232 65)⟩,⟨Z965,Z4761,Z965,Z965⟩,⟨Z2095,(R (R Z5811 u38 38) u102 102),Z2095,Z2095⟩,⟨Z2872,(R Z6983 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z392,Z3832,Z7850,Z392⟩,⟨Z1135,(R Z4925 u20 20),Z1135,Z1135⟩,⟨Z2295,Z6155,Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R Z7124 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z562,Z4100,Z562,Z562⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5193 u20 20),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u108 Z2491 108),(R Z6647 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R Z3226 u94 94),Z7277,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R (R Z7515 u88 88) u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z751 79),Z4504,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z5436,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2705 49),(R Z6881 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z276,Z3699,Z7667,Z276⟩,⟨(R Z1019 u88 88),Z4784,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,Z5847,Z2135,Z2135⟩,⟨(R Z2910 u88 88),(R Z7039 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1198,(R (R Z4982 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2345,(R Z6343 u118 118),Z2345,Z2345⟩,⟨(R u108 Z3100 108),Z7155,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4164,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1454,(R Z5220 u20 20),Z1454,Z1454⟩,⟨(R u113 Z2529 113),Z6718,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R Z7321 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R Z7546 u88 88),(R u65 Z126 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4637,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2002,Z5502,Z2002,Z2002⟩,⟨(R Z2774 u38 38),(R Z6906 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3746,(R Z7717 u94 94),(R u15 Z315 15)⟩,⟨Z1071,Z4826,Z1071,Z1071⟩,⟨Z2169,Z5999,Z2169,Z2169⟩,⟨(R u113 Z2955 113),Z7074,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3976,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1316 90),(R Z5060 u20 20),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2374 u38 38),Z6435,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3128 63),(R Z7188 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4218 u20 20) u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1523 u26 26) u32 32),(R (R (R Z5279 u20 20) u38 38) u102 102),(R (R Z1523 u26 26) u32 32),(R (R Z1523 u26 26) u32 32)⟩,⟨(R u49 Z2546 49),(R Z6746 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3355,(R Z7472 u118 118),(R (R u1 Z18 1) u33 33)⟩,⟨Z704,Z4305,Z704,Z704⟩,⟨(R (R Z1787 u33 33) u36 36),Z5326,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2623 113),(R Z6797 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3593,(R Z7584 u94 94),(R u100 Z187 100)⟩,⟨(R u90 Z910 90),Z4733,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5796 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R Z6958 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z369,Z3810,Z7807,Z369⟩,⟨Z1092,Z4886,Z1092,Z1092⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6095 u118 118),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u90 Z3007 90),Z7099,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z525 15),Z4052,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1369,(R (R Z5161 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,Z7235,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R Z7500 u88 88),Z35⟩,⟨(R u15 Z733 15),Z4424,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1854 100),Z5393,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2679 100),(R Z6835 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R Z7621 u118 118),(R u65 Z239 65)⟩,⟨Z998,Z4767,Z998,Z998⟩,⟨(R Z2107 u33 33),(R (R Z5815 u38 38) u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2877,(R Z6991 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R Z403 u88 88),Z3848,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1154,(R Z4934 u20 20),Z1154,Z1154⟩,⟨Z2318,(R Z6177 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z7139,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,Z4116,Z576,Z576⟩,⟨(R u96 Z1425 96),(R Z5200 u20 20),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2504,(R Z6667 u118 118),Z2504,Z2504⟩,⟨(R u63 Z3233 63),(R Z7288 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R (R (R Z7520 u88 88) u94 94) u118 118),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),(R (R Z4596 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R (R Z5474 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2718 49),(R Z6887 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z287,Z3710,(R Z7683 u118 118),Z287⟩,⟨Z1025,Z4791,Z1025,Z1025⟩,⟨(R u34 Z2144 34),Z5856,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u49 Z2917 49),(R Z7051 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5023 u38 38) u102 102),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2351,(R Z6367 u88 88),Z2351,Z2351⟩,⟨(R u108 Z3111 108),Z7160,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4180,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1471,(R Z5243 u20 20),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6728,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z7349 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R Z7551 u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4660,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R (R Z5618 u38 38) u102 102),Z2015,Z2015⟩,⟨(R Z2778 u38 38),(R Z6921 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3760,(R Z7727 u94 94),(R u79 Z331 79)⟩,⟨Z1076,(R (R Z4840 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u108 Z2178 108),Z6019,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2965,Z7079,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z491 90),(R Z3982 u20 20),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1323 90),(R Z5069 u20 20),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2380,Z6447,Z2380,Z2380⟩,⟨(R u127 Z3151 127),(R Z7200 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4236 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6753 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7408 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7485,(R u65 Z22 65)⟩,⟨Z712,Z4322,Z712,Z712⟩,⟨(R u100 Z1796 100),Z5351,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2634 113),(R Z6803 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,Z7597,(R u1 Z201 1)⟩,⟨(R Z940 u20 20),(R (R Z4742 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2063 100),(R (R Z5801 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z2850 127),Z6965,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z375,Z3816,Z7822,Z375⟩,⟨Z1096,Z4898,Z1096,Z1096⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6115 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u90 Z3011 90),Z7104,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4064,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1389 u95 95),Z5166,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6615,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R Z7245 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3452,(R Z7505 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z739 15),Z4456,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5407,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2689 100),Z6855,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z261,Z3665,Z7629,Z261⟩,⟨Z1005,(R Z4772 u20 20),Z1005,Z1005⟩,⟨Z2115,Z5823,Z2115,Z2115⟩,⟨Z2882,Z7019,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1171,(R (R Z4943 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2328,Z6207,Z2328,Z2328⟩,⟨Z3080,Z7145,Z3080,Z3080⟩⟩,⟨⟨(R Z590 u44 44),Z4130,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5207 u20 20),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u49 Z2514 49),(R Z6695 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),(R Z7296 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R Z7533 u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R (R Z4608 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R (R Z5480 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6894,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3721,(R (R Z7703 u94 94) u118 118),(R Z296 u102 102)⟩,⟨Z1052,Z4798,Z1052,Z1052⟩,⟨(R u34 Z2154 34),Z5869,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u49 Z2930 49),(R Z7057 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨(R Z1260 u26 26),(R (R Z5027 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2358,(R Z6387 u88 88),Z2358,Z2358⟩,⟨Z3115,(R Z7168 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z620 15),(R Z4190 u20 20),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5251 u20 20),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),(R Z6734 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z7380,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z152,Z3560,(R Z7556 u88 88),Z152⟩,⟨(R u113 (R u65 Z857 65) 113),Z4692,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2024,(R (R Z5672 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u63 Z2811 63),(R Z6935 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3764,(R Z7731 u94 94),(R u79 Z341 79)⟩,⟨Z1080,Z4848,Z1080,Z1080⟩,⟨Z2204,Z6035,Z2204,Z2204⟩,⟨Z2986,(R Z7083 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z499 90),Z3992,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1330 90),(R (R Z5079 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2387,(R Z6507 u94 94),Z2387,Z2387⟩,⟨(R u127 Z3162 127),(R Z7207 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R Z4252 u20 20),Z676,Z676⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5297 u20 20),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2576 113),Z6761,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3317,(R Z7412 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R Z7489 u88 88),(R u65 Z26 65)⟩,⟨(R Z721 u94 94),Z4341,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1800 100),Z5361,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2647,Z6811,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7605,(R u65 Z221 65)⟩,⟨Z950,Z4753,Z950,Z950⟩,⟨(R u100 Z2074 100),(R (R Z5805 u38 38) u102 102),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2860,Z6970,Z2860,Z2860⟩⟩,⟨⟨Z379,Z3827,(R Z7832 u118 118),Z379⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4904 u20 20),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6139,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3025 63),(R Z7119 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4086 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R Z2476 u44 44),Z6631,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3203,(R Z7270 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R (R Z7510 u88 88) u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1891,Z5415,Z1891,Z1891⟩,⟨(R u100 Z2693 100),Z6873,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z271 u38 38),Z3689,(R Z7636 u94 94),(R Z271 u38 38)⟩,⟨Z1012,(R Z4780 u20 20),Z1012,Z1012⟩,⟨Z2130,Z5835,Z2130,Z2130⟩,⟨(R Z2906 u118 118),Z7026,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z420 1),Z3866,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4951,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2339,(R Z6227 u118 118),Z2339,Z2339⟩,⟨(R Z3094 u44 44),(R Z7150 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),Z4144,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1438 96),(R Z5214 u20 20),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2525 113),(R Z6711 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3245 63),(R Z7313 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7538 u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z788 79),(R (R Z4620 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1984,Z5490,Z1984,Z1984⟩,⟨Z2757,(R Z6899 u118 118),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3735,(R Z7711 u94 94),Z300⟩,⟨Z1063,Z4809,Z1063,Z1063⟩,⟨(R u108 Z2163 108),Z5963,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2946 113),(R Z7068 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,⟨(R u90 Z1267 90),Z5042,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2367,(R Z6405 u94 94),Z2367,Z2367⟩,⟨Z3124,(R Z7172 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R Z4201 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R Z5256 u20 20),Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6740,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z7394,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3578,(R (R Z7564 u88 88) u118 118),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z888 u20 20) u26 26),Z4704,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2029,(R (R Z5679 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2821 63),(R Z6947 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z349,Z3771,Z7781,Z349⟩,⟨Z1084,(R (R Z4871 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u108 Z2218 108),Z6051,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2991 u26 26),(R Z7088 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),Z4004,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5099,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2396 u102 102),(R Z6523 u94 94),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3166 127),(R Z7212 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4268,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5310 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6780,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,Z7422,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30726 ok30726)
