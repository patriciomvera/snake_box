import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 7748479264659274694668) (lf 57349)) (node (lf 15100813465) (lf 1135024766928781398) (lf 9002920943954426413126) (lf 15100813465)) (node (lf 6241738821) (lf 1008923970718318636) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 107764957872164) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 734170311808974864) (lf 8117414150532183326740) (lf 13624254603)) (node (lf 1581201) (lf 8264979093723850162192) (lf 1581201) (lf 1581201)) (node (lf 14832787605) (lf 8265042165009354391606) (lf 14832787605) (lf 14832787605)) (node (lf 66528305946681) (lf 882808887433527356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 129749620555812) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 1080947480969248792) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 9150548944137946316878) (lf 6241869853) (lf 6241869853)) (node (lf 1007679) (lf 765688905285599240) (lf 1007679) (lf 1007679))) (node (node (lf 85835946946058649289785356) (lf 900819991971561526) (lf 9003074055346641010738) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 8264979100320919928860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941733) (lf 105012755988492) (lf 1941733) (lf 1941733)) (node (lf 3408153) (lf 111056580591624) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3359067) (lf 909804096448970764) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1135039060579942512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 8855337970971087274030) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 12818251814) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 963877532305375248) (lf 3758407716) (lf 702640716170477700)) (node (lf 1089973376620322978) (lf 8043708236831480463376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254355) (lf 8265105217603160948794) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 990899676537126980) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 105564055535660) (lf 129749620555814) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 8265006119719660945432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 9150666042126304673878) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 1098959680723648520) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 963877535123947578) (lf 990900775847247928) (lf 121508719730837)) (node (lf 13490495621) (lf 8265105201110486532124) (lf 13490495621) (lf 13490495621)) (node (lf 16711999689) (lf 945832893937762316) (lf 16711999689) (lf 16711999689)) (node (lf 3227941) (lf 666609716570521612) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 891794094777729044) (lf 13221666949)) (node (lf 1053944579064422562) (lf 702640710196887568) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510207049) (lf 1116994970222805044) (lf 6510207049) (lf 6510207049)) (node (lf 68727597867061) (lf 990896932791222314) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 107212584681496) (lf 945853783786012708) (lf 13892706439)) (node (lf 64325524332597) (lf 9298167898639304491024) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769431) (lf 9150512907644345892928) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 122609103208522) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 900815593925050414) (lf 882798991359115306) (lf 84628054252200188107210760)) (node (lf 68723839311925) (lf 8265105198911463276568) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 81368088477704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 882798990016725000) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 1080969474624847936) (lf 8707746011679214305340) (lf 1319067)) (node (lf 7896134315035445444742) (lf 123151745187884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 105013293023252) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 846753699786440716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 7305712375291212873748) (lf 9739988966106397196292)) (node (lf 11068532865973856059404) (lf 1134986279256424464) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12396716473472877395984) (lf 1080981565829988404) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8121147495) (lf 107764957872184) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1116999920173121560) (lf 990895278289027108) (lf 12013707411)) (node (lf 65424633159703) (lf 963853888912719896) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 8265105225299742343240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 122610311200856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550643867) (lf 109964249595956) (lf 1098976173398360114) (lf 12550643867)) (node (lf 138551150198940) (lf 963856087935975452) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 122609103093768) (lf 1990887) (lf 1990887)) (node (lf 3408135) (lf 129749620293640) (lf 3408135) (lf 3408135))) (node (node (lf 2214830105) (lf 1117002671837872200) (lf 891820484265033796) (lf 2214830105)) (node (lf 13490503876) (lf 927847081589604396) (lf 13490503876) (lf 13490503876)) (node (lf 110016824881924623630630956) (lf 1062954525352886292) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473723) (lf 7231925394598193938444) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 9002857861673805905932) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 1117012567442522202) (lf 1098987168514900038) (lf 8265006124671490523280)) (node (lf 6241738765) (lf 1080983764853276716) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 115461539381284) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 7748515297854340235284) (lf 13624500363)) (node (lf 131954281660560) (lf 8043645186436697161744) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482309) (lf 8265105215404137693238) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710259286072) (lf 1098983325056270396) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537345173) (lf 1080953531236483100) (lf 1099008059235991588) (lf 10537345173)) (node (lf 33539064487979) (lf 7379517368183718068248) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 9298140911126400680014) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 76971719622664) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 1008906383028650038) (lf 990895278289027128) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 8855301932278463594524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676933) (lf 765688908842614796) (lf 15906676933) (lf 15906676933)) (node (lf 3244315) (lf 120952453791752) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3539291) (lf 8707809035685718540300) (lf 872488965)) (node (lf 10847144912193109418018) (lf 684626311687372816) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405532717255) (lf 9150593962542034059310) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 122608700391462) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571798148) (lf 1080953530431176720) (lf 93462246801444) (lf 85771571798148)) (node (lf 33538930286643) (lf 9298086833846011674640) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 9150666026733141884986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 1098986074036666436) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 117660831105068) (lf 8707664936990316838954) (lf 14429642887)) (node (lf 35738222026805) (lf 7600959361861928157208) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 9298167939321234718810) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 3758391304) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 1080966176089964602) (lf 1062960569982206008) (lf 8117414157133615939732)) (node (lf 56630687883271) (lf 8855446047466539712540) (lf 56630687883271) (lf 56630687883271)) (node (lf 16711983305) (lf 1062954524816015372) (lf 16711983305) (lf 16711983305)) (node (lf 3162407) (lf 765688905285795852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 1098959680723779604) (lf 2617319431)) (node (lf 33538124898341) (lf 9297861653864642740240) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510206993) (lf 1080969471201902644) (lf 6510206993) (lf 6510206993)) (node (lf 13724918087124272316468) (lf 122607492333618) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140957193) (lf 878304192119652376) (lf 1098976173398310948) (lf 1140957193)) (node (lf 33538661720085) (lf 702645107706527768) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 8265123235300205346880) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245805) (lf 1062972121162809418) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268885140) (lf 963877534318641198) (lf 1062942977796276266) (lf 10268885140)) (node (lf 33538661785629) (lf 8855446045267516456984) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 12818087944) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 1062942977795899400) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 1135012670153392192) (lf 891816086218522684) (lf 1826977)) (node (lf 1646665) (lf 864791188308672556) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 882810540257738772) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 765688906225369100) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205143287027277830) (lf 3416479) (lf 846758097833099284) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 864770297587728400) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 1080987063388209204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 111063492804664) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 89620667007004) (lf 909834881834975268) (lf 12013756563)) (node (lf 135801968418967) (lf 1116976278525018136) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733373595) (lf 8855419050058031251528) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345131196) (lf 134148203995224) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 119859854393396) (lf 9002857882564526833714) (lf 12550627467)) (node (lf 516155) (lf 1134992876326191132) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 5906096136) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 909830483788398600) (lf 3260681) (lf 3260681))) (node (node (lf 2214797329) (lf 1008919577168183374) (lf 909834882774548548) (lf 2214797329)) (node (lf 129207314800843) (lf 1116998268757737516) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 1098959680724262932) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375425) (lf 846753699786588172) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 882782498684698636) (lf 1335429)) (node (lf 352291) (lf 1080987068958376032) (lf 990902974870650954) (lf 352291)) (node (lf 565261) (lf 1117024657037197356) (lf 565261) (lf 565261)) (node (lf 16175194349) (lf 14965997604) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957921293) (lf 878301992559493136) (lf 9002902902068126203924) (lf 24740957921293)) (node (lf 32439284424723) (lf 9298023783451228373008) (lf 32439284424723) (lf 32439284424723)) (node (lf 134155184259268) (lf 9150666024534118629430) (lf 134155184259268) (lf 134155184259268)) (node (lf 140754200477940) (lf 1004413780731969604) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1098976173398310950) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8264961083723387158552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 9150666037728258162766) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 801722100888010760) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 1116992774085738550) (lf 909834881834975288) (lf 103914386186381)) (node (lf 680003) (lf 8265042150715703230492) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 860290892316508172) (lf 1958119) (lf 1958119)) (node (lf 3490077) (lf 1099008059235991560) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1098955282677694476) (lf 1409392645)) (node (lf 32438747504683) (lf 7600743184681767469072) (lf 32438747504683) (lf 32438747504683)) (node (lf 999912930287337614) (lf 900819985864507444) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 134153237332006) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 1134996725959720976) (lf 990885382684229668) (lf 5301723143)) (node (lf 33538661834789) (lf 9150548910053085855760) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164759) (lf 8265042170506912530496) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 945864779774967878) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 131952334995500) (lf 990885382684344362) (lf 48929945346069)) (node (lf 33539064504365) (lf 8855337958876459368472) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 9298276037806919712880) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 111055640756232) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 1135014320964337722) (lf 134148203937848) (lf 270363)) (node (lf 118211393167559) (lf 95661001654316) (lf 118211393167559) (lf 118211393167559)) (node (lf 2040049) (lf 1098955282677751820) (lf 2040049) (lf 2040049)) (node (lf 3309867) (lf 882782497342259212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 765693304271880212) (lf 4765048839)) (node (lf 59927477723179) (lf 864770297587662864) (lf 59927477723179) (lf 59927477723179)) (node (lf 598033) (lf 1008916274136809524) (lf 598033) (lf 598033)) (node (lf 16712114419) (lf 105015306551346) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170764) (lf 927848735823216664) (lf 5906038820) (lf 87970662170764)) (node (lf 93089501971846011145191444) (lf 8264843990133075312664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526426767385) (lf 9150666030031676768320) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067180221) (lf 990907373118521426) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946378259) (lf 1080971124630487086) (lf 846774590507515954) (lf 1946378259)) (node (lf 106115557187741) (lf 9298239960631389061144) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 122607492284424) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 97862440861704) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 981894683016511560) (lf 990895278289256508) (lf 1826971)) (node (lf 5973286983) (lf 1080963973643681836) (lf 5973286983) (lf 5973286983)) (node (lf 15772246187) (lf 909832138022010900) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033271307) (lf 3359103) (lf 945837291111645204) (lf 5033271307)) (node (lf 16040452239) (lf 1116971880478572560) (lf 16040452239) (lf 16040452239)) (node (lf 16309215443) (lf 1135043453861691444) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 6376063032) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 89620667072540) (lf 1062957271447273508) (lf 1220629)) (node (lf 135252682399894) (lf 8264925054926368129048) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872510601273245884) (lf 1062972122370768988) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 136350381572148) (lf 7453376416366379712562) (lf 1286173)) (node (lf 1564859) (lf 900805692213329948) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 122610311200776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 1062952873400696840) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 1135020368882270286) (lf 9002956971651933814852) (lf 6509830161)) (node (lf 1053962173398212802) (lf 981894675969933356) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 105014769303588) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 945832893065134092) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 7748524300655548481548) (lf 1335431)) (node (lf 10773132750418740527108) (lf 1135030264486920288) (lf 1062964968028831826) (lf 10773132750418740527108)) (node (lf 7315628101) (lf 981880382318608430) (lf 7315628101) (lf 7315628101)) (node (lf 2105585) (lf 134153237332004) (lf 2105585) (lf 2105585))) (node (node (lf 80999653353768227677749252) (lf 900809545336029200) (lf 990873288056700948) (lf 80999653353768227677749252)) (node (lf 92487031319405306755432466) (lf 8855337954478412857360) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269451923604) (lf 8265042167208377647162) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615675) (lf 1004418178778546244) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 4496719916) (lf 134148203675686) (lf 5838921751)) (node (lf 138001394393259) (lf 7379562404179991855128) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 9298140915524447191126) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 891794094777597960) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 864793393975787578) (lf 1062957271447273528) (lf 103914654638221)) (node (lf 1728707) (lf 8043708243428550230044) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 891817738975625228) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 666609714423037964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 801722100888141844) (lf 4630683653)) (node (lf 102816082649227) (lf 8855121781696298680336) (lf 102816082649227) (lf 102816082649227)) (node (lf 647241) (lf 1135007169977434164) (lf 647241) (lf 647241)) (node (lf 16309182643) (lf 846770194809847850) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 846774590507466788) (lf 13892722831)) (node (lf 64324987412517) (lf 9150566924451595370512) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 7896134310629814681664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 1098987168514957382) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846101) (lf 95668450787374) (lf 8117414162626811232298) (lf 48932092846101)) (node (lf 68723570860077) (lf 8043708241229526974488) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838169) (lf 105015977697340) (lf 8657838169) (lf 8657838169)) (node (lf 8657838145) (lf 134148203511816) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 981890282822516800) (lf 7305793462074738245692) (lf 221199)) (node (lf 118210990497927) (lf 105557411659820) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 122605478920212) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 76971719819276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 108861718642823) (lf 3449251) (lf 9002776801278559600660) (lf 108861718642823)) (node (lf 59926403915789) (lf 981863889644126224) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096329) (lf 1008919572671742004) (lf 7584096329) (lf 7584096329)) (node (lf 16712114405) (lf 1098983324385181746) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 1008895936929988632) (lf 882808885621522468) (lf 5570256915)) (node (lf 31339772796951) (lf 819738698689380376) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 8265069196502723313736) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1098993770618060882) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107389979) (lf 100066497314868) (lf 945853783786061874) (lf 6107389979)) (node (lf 105565801365660) (lf 837755296490553372) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990885) (lf 107758515421192) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 107756703383560) (lf 3260675) (lf 3260675))) (node (node (lf 1564815) (lf 1080973872671359048) (lf 9003002003250161090620) (lf 1564815)) (node (lf 4899512329) (lf 981886979388424236) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930605) (lf 105013293285396) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 8707628891700623392780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3473791) (lf 1098959680723943444) (lf 5033517067)) (node (lf 1433745) (lf 8264961079325340647440) (lf 1433745) (lf 1433745)) (node (lf 133605361377491) (lf 8043645207327418089526) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 129757338239032) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 864780749122306076) (lf 1062958370958917668) (lf 29139004465157)) (node (lf 35737953558553) (lf 900803493190074392) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321755) (lf 9298276015816687157320) (lf 6510321755) (lf 6510321755)) (node (lf 1056863) (lf 1099008059235991647) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 138551552344116) (lf 9002920932959310135346) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 8855256896282189807644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 134153237331976) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 1062957271447273480) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 1080981569252753494) (lf 8707854102468317904964) (lf 12953329821)) (node (lf 614469) (lf 1135017065582231596) (lf 614469) (lf 614469)) (node (lf 7449731119) (lf 12818251812) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 1098955282677432332) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 846753701665669132) (lf 90117)) (node (lf 12953329809) (lf 1008926174237950042) (lf 945864779305205830) (lf 12953329809)) (node (lf 7315480645) (lf 1080981565829988396) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 107758515421220) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 734172510832263184) (lf 8707709960891962720276) (lf 11476787339)) (node (lf 1974465) (lf 9297996761853464100880) (lf 1974465) (lf 1974465)) (node (lf 16443400389) (lf 9150485880549023481910) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259515448) (lf 945859282216828988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182836931263069331460) (lf 981891931620196380) (lf 134148203937828) (lf 10182836931263069331460)) (node (lf 66524279119897) (lf 1116976278525083672) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 8265123242996786741326) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 76969572139016) (lf 974943) (lf 974943))) (node (node (lf 85837127537679366701088780) (lf 900827140072210486) (lf 882808885621522488) (lf 85837127537679366701088780)) (node (lf 12953559201) (lf 9297996768450533867548) (lf 12953559201) (lf 12953559201)) (node (lf 2007269) (lf 122604942032908) (lf 2007269) (lf 2007269)) (node (lf 3424537) (lf 1062960569982205960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3391835) (lf 8117477196528920117260) (lf 1597587)) (node (lf 30239724199943) (lf 1135043456478969976) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302214727) (lf 8265105211006091182126) (lf 5302214727) (lf 5302214727)) (node (lf 8255332435) (lf 14965735462) (lf 8255332435) (lf 8255332435))) (node (node (lf 79174300680324) (lf 981874338628845584) (lf 103358119854116) (lf 79174300680324)) (node (lf 1089971177395601554) (lf 8265069165716397735952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587159) (lf 8855446063959214129210) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 109962102112300) (lf 801734195918815274) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8855301930079440338968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 9298239994716249522262) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 2550431752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 981886984287633466) (lf 945866977925742648) (lf 121508719730829)) (node (lf 15369543813) (lf 8855401011470265925660) (lf 15369543813) (lf 15369543813)) (node (lf 2040039) (lf 105012756414476) (lf 2040039) (lf 2040039)) (node (lf 3260709) (lf 8707529812508821061644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 107762072780933) (lf 3457393) (lf 945837291111481364) (lf 107762072780933)) (node (lf 1053937981793255562) (lf 7379400270195359711248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583948873) (lf 1135009369000722484) (lf 7583948873) (lf 7583948873)) (node (lf 66528306044981) (lf 1098983323848310826) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892968591) (lf 819744752580083736) (lf 97862440861732) (lf 13892968591)) (node (lf 31339638464533) (lf 9150666003643397701648) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 8043744292016778559552) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 990902975072010314) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87971199107220) (lf 900827139535339566) (lf 8707746001783609655338) (lf 87971199107220)) (node (lf 35738221912093) (lf 8855401009271242670104) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 105013292728328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 891806189405683720) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 1080971125838446656) (lf 9002893916859104002108) (lf 1319063)) (node (lf 8486430125394151096454) (lf 131948911951916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 122605479067668) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 76971719835660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 7748434233061047418900) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117010363385823284) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 122608700391480) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1134996726496591896) (lf 1062952873400696868) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 981868287690637336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 8855401035659521736776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 129755190755416) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 113262784528436) (lf 7453331380370105925682) (lf 14698127515)) (node (lf 138551351550108) (lf 1008892084880769052) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892547) (lf 115461539381256) (lf 1892547) (lf 1892547)) (node (lf 3457287) (lf 134148203675656) (lf 3457287) (lf 3457287))) (node (node (lf 2214830097) (lf 1135017068199903304) (lf 8707755023276515573828) (lf 2214830097)) (node (lf 1663051) (lf 981890277923356716) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1062930883168428052) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506491) (lf 7305712370893166362636) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 7305793435686459179020) (lf 1106053)) (node (lf 1335331) (lf 1135026963804553306) (lf 8707854103567829532742) (lf 1335331)) (node (lf 7315480589) (lf 1080987063388209196) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 115455096930340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 89619861766160) (lf 882786896731209748) (lf 7453250302387237781643)) (node (lf 1466419) (lf 8265006115321614434320) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 8855446061760190873654) (lf 14832672917) (lf 14832672917)) (node (lf 13872528070710125068344) (lf 1099000917242314812) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10268876933) (lf 1080971123422527516) (lf 93462246801446) (lf 10268876933)) (node (lf 67623924949035) (lf 7600878297068635340824) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 8855446074954330406990) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 1062926485121237000) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 1008913531129298998) (lf 1062952873400696888) (lf 85837127663781805736230924)) (node (lf 565315) (lf 9150449837458353291292) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 860285394758287372) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 129749620555784) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 9002956940865608237068) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 9150666020136072118318) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 12818513958) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 846770192460890148) (lf 1171471)) (node (lf 31339638579237) (lf 8043744265628499492880) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 9298276008120105762874) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 1098986069003329604) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 119857706909740) (lf 9002812842170206535722) (lf 14429905047)) (node (lf 35738222026797) (lf 7896107267041817853976) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 9150666044325327929434) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 103358119837704) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 1116994973108994106) (lf 990907372917112888) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 9150593952646429409308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 1062926485121916940) (lf 2040037) (lf 2040037)) (node (lf 3211559) (lf 801717702841630732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 846758097832951828) (lf 4764803079)) (node (lf 24741897609229) (lf 79168327221264) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583948817) (lf 1116998268757737524) (lf 7583948817) (lf 7583948817)) (node (lf 13724936101522781798452) (lf 860290894866645042) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035172900632860393480) (lf 864780748853870616) (lf 103358120001572) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 702645108243398680) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769417) (lf 8855419045659984740416) (lf 66526963769417) (lf 66526963769417)) (node (lf 139105067245789) (lf 1098989367538212938) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10738671766) (lf 1008901984982138926) (lf 8707854088174666743850) (lf 10738671766)) (node (lf 68723570810925) (lf 9150593950447406153752) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 14965571592) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 1098971775351734280) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269911) (lf 1135014321366990912) (lf 7748542341442337062972) (lf 1269911)) (node (lf 4899528773) (lf 900819985864507436) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 882786897200971796) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 6936741460621285212172) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205143287027277828) (lf 3441021) (lf 882786895388934164) (lf 9740205143287027277828)) (node (lf 11142328850567594819598) (lf 900799095143563280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 1117015860944044084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 115461539381304) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 85766403620892) (lf 945863679390810148) (lf 14161240211)) (node (lf 104465887019158) (lf 1134990677302935576) (lf 104465887019158) (lf 104465887019158)) (node (lf 138003407855819) (lf 9150566955237920948296) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 134155384815704) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 123156241842228) (lf 7305793456577180106802) (lf 14698111115)) (node (lf 516151) (lf 819740897712701468) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 12818513928) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 945859281344233480) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 1008919579315667022) (lf 8117477227315245695044) (lf 4362346521)) (node (lf 120410416439435) (lf 1135012667535654956) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 1099000914557960212) (lf 138554573168874) (lf 138554573168874)) (node (lf 3408193) (lf 882782497342423052) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 8117450174931155845132) (lf 1597573)) (node (lf 417827) (lf 1117015863829921888) (lf 1062960569982320714) (lf 417827)) (node (lf 893021) (lf 1135039055815114796) (lf 893021) (lf 893021)) (node (lf 1974511) (lf 120959097602084) (lf 1974511) (lf 1974511))) (node (node (lf 1946296333) (lf 837759150552727568) (lf 7748542319452104507412) (lf 1946296333)) (node (lf 63225878470707) (lf 7600959357463881646096) (lf 63225878470707) (lf 63225878470707)) (node (lf 120960373522580) (lf 9298239977124063477814) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056315) (lf 945863679390810175) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 103358120001574) (lf 3691192343)) (node (lf 103916399648939) (lf 8855256894083166552088) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 81367618715656) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 1116999922186387510) (lf 945863679390810168) (lf 121506572230797)) (node (lf 1614019) (lf 8855337961075482624028) (lf 1614019) (lf 1614019)) (node (lf 2023655) (lf 846753702135431180) (lf 2023655) (lf 2023655)) (node (lf 3522845) (lf 666609713080860684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8707854071681992327180) (lf 2483134469)) (node (lf 58827831894059) (lf 7895891089861657165840) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 1008906378532012084) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 134155384815654) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 1134986279256612880) (lf 1062942977795899428) (lf 5301985295)) (node (lf 33538661834773) (lf 9298122862643030704144) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 8855337980866691924032) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084797) (lf 108858027212870) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31338296188949) (lf 136350381572140) (lf 1062942977796014122) (lf 31338296188949)) (node (lf 33539064504349) (lf 9150485864056349065240) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 14965792776) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 5905874952) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 900825489529700416) (lf 1062970465587003448) (lf 270351)) (node (lf 127007486189767) (lf 819750793317302316) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974473) (lf 105013292859412) (lf 1974473) (lf 1974473)) (node (lf 3375405) (lf 891789696731217932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79187223900077411688054791) (lf 3375481) (lf 6936741465019331723284) (lf 79187223900077411688054791)) (node (lf 59926403964941) (lf 900799095143497744) (lf 59926403964941) (lf 59926403964941)) (node (lf 925793) (lf 1080973869248479284) (lf 925793) (lf 925793)) (node (lf 16980549875) (lf 990896933328093234) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 963859940656201752) (lf 120952453529636) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9150287705672744402968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449987498056) (lf 9298276011418640646208) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141304224719085) (lf 1004423677276291154) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378251) (lf 1116988376039227438) (lf 882803388063350834) (lf 1946378251)) (node (lf 139101174472891) (lf 9298275989428408090648) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 12818251784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 1062947375842476040) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1008916278633300040) (lf 1062952873400926268) (lf 1237135)) (node (lf 4899528713) (lf 1116992771199516716) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 1004413777510744084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408183) (lf 7748398199865981878284) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2885804043) (lf 3383707) (lf 81369766494228) (lf 2885804043)) (node (lf 131403384971407) (lf 1134986279256490000) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 7084387493895012302902) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 14965997624) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 107212853116956) (lf 1098986069003108388) (lf 29139004465171)) (node (lf 35737953558581) (lf 9150368770466037219352) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 9298167929425630068808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 1098999268176199772) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 136352529055796) (lf 7748524321546269409330) (lf 15944730714125)) (node (lf 1564855) (lf 1116978477548339228) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 129755190755336) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 1098981670956531720) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 981902379597906006) (lf 990899676335767620) (lf 6510092321)) (node (lf 981897982089117834) (lf 1008916274136809516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 122606955348004) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 76971719983116) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 8707754992490189996044) (lf 1204363)) (node (lf 10773348927599370608674) (lf 1117024659922944112) (lf 1062970465587003480) (lf 10773348927599370608674)) (node (lf 6241689613) (lf 1008901980485484590) (lf 6241689613) (lf 6241689613)) (node (lf 1990771) (lf 134148203995172) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 900827137522073616) (lf 1062930883168370708) (lf 86321394720907)) (node (lf 102816619585683) (lf 9150485859658302554128) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184144532) (lf 8855337977568157040698) (lf 134155184144532) (lf 134155184144532)) (node (lf 8255332411) (lf 107758515585092) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893331) (lf 13086654508) (lf 990895278289027110) (lf 10268893331)) (node (lf 102816351084699) (lf 7600923333064909127704) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 8855446079352376918102) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 909808493555515400) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 900822190994817082) (lf 1098986069003108408) (lf 121506840682637)) (node (lf 1613893) (lf 8265069172313467502620) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 909832137485139980) (lf 16712081639) (lf 16712081639)) (node (lf 3522847) (lf 6936642381429482881036) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 81367618846740) (lf 4630814725)) (node (lf 129205167055019) (lf 9150269686876188377104) (lf 129205167055019) (lf 129205167055019)) (node (lf 794703) (lf 864793387331960884) (lf 794703) (lf 794703)) (node (lf 9224480056519836713138) (lf 882810541734133802) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 89620398571544) (lf 882803388063301668) (lf 11745222795)) (node (lf 64324987412501) (lf 9298140877041540218896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 8043708263219759530048) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 1099000917913403462) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48930482233353) (lf 819750800632234030) (lf 8707709972986590625834) (lf 48930482233353)) (node (lf 68723570860061) (lf 8265069170114444247064) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 107764958093380) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050873) (lf 801734195516096520) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 981891934036115520) (lf 7453367414664683094076) (lf 778267)) (node (lf 127008023109831) (lf 109955995041836) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 860280997248581652) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 990868890009763852) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 801722101290909716) (lf 13745036271623)) (node (lf 59927477723149) (lf 1008885487811002384) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510157841) (lf 1080977167783411764) (lf 6510157841) (lf 6510157841)) (node (lf 16980549861) (lf 1099000916571226162) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 1008913529116033048) (lf 891816085010481188) (lf 5570453523)) (node (lf 65424767508519) (lf 864774695634173976) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 8855365006862502707272) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 1098993765584724050) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85232590957988797898440714) (lf 102265520603188) (lf 97862440910898) (lf 85232590957988797898440714)) (node (lf 138551351550138) (lf 864776894657429532) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876163) (lf 122608700391432) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 111055640920072) (lf 3285391) (lf 3285391))) (node (node (lf 1826959) (lf 1080973869248479299) (lf 9003074060844199149628) (lf 1826959)) (node (lf 48933166948361) (lf 1008908577555300396) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194605) (lf 122605479329812) (lf 7584194605) (lf 7584194605)) (node (lf 3359035) (lf 9002776796880513089548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3506559) (lf 7231970434992514236436) (lf 9597722763)) (node (lf 1974447) (lf 8855256889685120040976) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 8265006136212335362102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 134153237332024) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 878307490923020316) (lf 945866977925742628) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 963853888912785432) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 8043744299713359953998) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 1099008066416705644) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 9002956961756329164850) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 9150404801462079504412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 134148203995144) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 909835981346619400) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 1080981571400237142) (lf 9003074065242245660740) (lf 15100813469)) (node (lf 761931) (lf 1008919572671741996) (lf 761931) (lf 761931)) (node (lf 16175194347) (lf 14965735460) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 7231970430594467725324) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8117414146134136815628) (lf 155653)) (node (lf 15100813457) (lf 1008926176385433690) (lf 9002956972751445442630) (lf 15100813457)) (node (lf 5033730061) (lf 1117010363385823276) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 122608700391460) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 89619861700624) (lf 9002857866071852417044) (lf 11476885643)) (node (lf 1974417) (lf 7379562399781945344016) (lf 1974417) (lf 1974417)) (node (lf 14161584277) (lf 8265069186607118663734) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950812216) (lf 105015977639996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876947) (lf 1008895937198424092) (lf 1062970465587003428) (lf 10268876947)) (node (lf 66524816023577) (lf 1134990677303001112) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 8855419053356566134862) (lf 8389402717) (lf 8389402717)) (node (lf 909407) (lf 846753699786227720) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 963877534855512118) (lf 909830483788398648) (lf 85837127663781805736280084)) (node (lf 17248559293) (lf 7379562406379015110684) (lf 17248559293) (lf 17248559293)) (node (lf 1876165) (lf 105012756004876) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 1098989367538040840) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8707773006888699510796) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 5756068777307456864272) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 9150548926545760272430) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 105015977410598) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771571798154) (lf 981891930814890000) (lf 129749620146212) (lf 85771571798154)) (node (lf 1089973376418857106) (lf 8855364976076177129488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426915254343) (lf 9150593969139103825978) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980598971) (lf 1062957277017636932) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 109964249595948) (lf 6936777505910978658346) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 9150449835259330035736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 8855446081551400173658) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 93461307228168) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 1008908582051905594) (lf 111056580591672) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 8265123215508996046876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892553) (lf 990896930777956364) (lf 1892553) (lf 1892553)) (node (lf 3309861) (lf 9002677717688710758412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3482023) (lf 81369766330388) (lf 1105927)) (node (lf 1053944578863022218) (lf 7895909104260166680592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302198289) (lf 900825483422728244) (lf 5302198289) (lf 5302198289)) (node (lf 68727329300533) (lf 1099000916034355242) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 990889780730806308) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 9298239956233342550032) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882121) (lf 8265105220901695832128) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852565098911132447113276) (lf 1004423676739420234) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87971199107220) (lf 927837191689322542) (lf 8707755008982864412714) (lf 87971199107220)) (node (lf 68723839311917) (lf 9150548914451132366872) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668512) (lf 81370235961352) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018081) (lf 909820588183601160) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 1116998271643877440) (lf 7453376421863937851452) (lf 1319055)) (node (lf 8486466154191170060422) (lf 136347495333932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 860290892853379092) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 1062926485121449996) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 8707664924895688933396) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 8855220860888101011472) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 1008926169741606964) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 108858027065400) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1135014318682636312) (lf 1098981670956531748) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1008889885857513496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 9150548940839411433544) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 129749620613208) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627475) (lf 117660831105076) (lf 8117414167024857743410) (lf 12550627475)) (node (lf 1564735) (lf 1080949679992438812) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 115455096930312) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 882808885621522440) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 1135017070347386952) (lf 9002902928456405270596) (lf 4362346525)) (node (lf 6107553867) (lf 1008911876090232876) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399416036) (lf 1062972117538930708) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 8707664920497642422284) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 7453367388276404027404) (lf 1138821)) (node (lf 303139) (lf 1135026965952036954) (lf 8707809069770579001418) (lf 303139)) (node (lf 761925) (lf 1117015860944044076) (lf 761925) (lf 761925)) (node (lf 1974385) (lf 122609640030244) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 107212047810576) (lf 9002893894868871446548) (lf 1155085)) (node (lf 32439284441139) (lf 8855301925681393827856) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482261) (lf 9150593966940080570422) (lf 16443482261) (lf 16443482261)) (node (lf 16712130805) (lf 909834889686761540) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312389) (lf 1116982328255512604) (lf 846770192460890150) (lf 10537312389)) (node (lf 67623924883483) (lf 7896026202248525037592) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101305051) (lf 9150593980134220103758) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 81366276538376) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 1080963977066709046) (lf 1098981670956531768) (lf 86322065875085)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 105012756152332) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 134148203937800) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 990868890010189836) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 7084234350616960499728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 837769590141796404) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 120959097602086) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1116999919636250640) (lf 882798990016725028) (lf 3154255887)) (node (lf 31339638579221) (lf 8265105194513416765456) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 7896107289032050409536) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 1099000917779185732) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 123156241842220) (lf 846770192461004842) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 8043681219631762702360) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 9150666047623862812768) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 107756703219720) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 1116999922454822970) (lf 120952453791800) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 9298167905236374257692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 1062972117002059788) (lf 1876169) (lf 1876169)) (node (lf 3162411) (lf 76969572335628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 1098959680723795988) (lf 2617368583)) (node (lf 59926403964965) (lf 819734300642869264) (lf 59926403964965) (lf 59926403964965)) (node (lf 794697) (lf 1135012667535654964) (lf 794697) (lf 794697)) (node (lf 13724936103172250566708) (lf 882810542271004722) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956877) (lf 878307490654584856) (lf 107756703383588) (lf 9731956877)) (node (lf 64325524299797) (lf 7084252369413516525592) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287234073) (lf 8855446067257749012544) (lf 53332287234073) (lf 53332287234073)) (node (lf 139105067245757) (lf 115461539430482) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10738671764) (lf 1008913530592428078) (lf 9003001993354556440618) (lf 10738671764)) (node (lf 68723570810909) (lf 9298167903037351002136) (lf 68723570810909) (lf 68723570810909)) (node (lf 827459) (lf 12818104328) (lf 827459) (lf 827459)) (node (lf 17248821441) (lf 97860293378056) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 927851487487967304) (lf 8117477222917199183932) (lf 1269903)) (node (lf 48933166964805) (lf 963870381587218476) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 1004410478975811604) (lf 16846250187) (lf 16846250187)) (node (lf 3391797) (lf 7231889365801174908940) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3506557) (lf 891794094777892884) (lf 1138699)) (node (lf 11745452175) (lf 1008885487811067920) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 1117024657037197364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 122609640030264) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 107212853051420) (lf 107758045659172) (lf 14161436819)) (node (lf 135252682399922) (lf 7379481339386699038744) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956933029675210) (lf 9298140907827865796680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 1062970471157170268) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698373275) (lf 123158389325876) (lf 7748515314347014651954) (lf 14698373275)) (node (lf 516143) (lf 837755296490618908) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 6376062984) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 103359999082504) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 1080977171206242382) (lf 8707773037675025088580) (lf 6509830169)) (node (lf 129206509461643) (lf 927851479636181036) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 12818104356) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440961) (lf 891789696731381772) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 8707745985290935238668) (lf 1138823)) (node (lf 1400995) (lf 1117015865977405536) (lf 8707854105766852788298) (lf 1400995)) (node (lf 761869) (lf 1135043453861691436) (lf 761869) (lf 761869)) (node (lf 17248952557) (lf 129755190755364) (lf 17248952557) (lf 17248952557))) (node (node (lf 3020038157) (lf 864780748316999696) (lf 9002920916466635718676) (lf 3020038157)) (node (lf 92484965266054652776169490) (lf 8043681215233716191248) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134155184259220) (lf 7379562422871689527354) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615723) (lf 945863686705791044) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 95668450738220) (lf 5906038822) (lf 5838675991)) (node (lf 103916399648923) (lf 9150404799263056248856) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 8855419057754612645974) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 846758097832804360) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 1135007172595253302) (lf 107758045659192) (lf 88521223348365)) (node (lf 1630403) (lf 9150485866255372320796) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 882810539720867852) (lf 1892551) (lf 1892551)) (node (lf 3359007) (lf 6272559594774731063308) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 9003074034455920082956) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8043465042451602014224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 1080963973643681844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 860285396771553322) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 1098971775351734308) (lf 9731956875)) (node (lf 64325524299827) (lf 8265123208911926280208) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 9150485886046581620800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926889558125) (lf 122608834773062) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759285257) (lf 136352529055788) (lf 1098971775351849002) (lf 31337759285257)) (node (lf 68723570860085) (lf 9298059816646293913624) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 105012756471820) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 120952453365768) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 927847087293972544) (lf 1098999263142838328) (lf 778273)) (node (lf 113812943986823) (lf 100059182432300) (lf 113812943986823) (lf 113812943986823)) (node (lf 2040009) (lf 122605478903828) (lf 2040009) (lf 2040009)) (node (lf 3391789) (lf 909804095509135372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 765693306419363860) (lf 13355835527)) (node (lf 33538124849165) (lf 927820693310373904) (lf 33538124849165) (lf 33538124849165)) (node (lf 794641) (lf 1117002666804314164) (lf 794641) (lf 794641)) (node (lf 139104933028069) (lf 990889780932476978) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 963877532842246168) (lf 129749620293668) (lf 3422724115)) (node (lf 1499191) (lf 9297861658262689251352) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 7896134315027861192776) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224719069) (lf 1062964973599031378) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 891810587452309554) (lf 3959660571)) (node (lf 139100906021021) (lf 783712100156801052) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 14965735432) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1098976173398310920) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 1008916280780783688) (lf 1098981670956761148) (lf 1564823)) (node (lf 48933166964745) (lf 864793387331960876) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 945837291984273428) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 765688908372852748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033287691) (lf 3408255) (lf 990873288056438804) (lf 5033287691)) (node (lf 1071961176664260750) (lf 7084369458605781860368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309248211) (lf 7379562420672666271798) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 120959097602104) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496389) (lf 819744752848519196) (lf 909835981346619428) (lf 15944596496389)) (node (lf 31339772813337) (lf 819738698689445912) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 9150666034429723279432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 1098999263142862940) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025421) (lf 138549404860468) (lf 9002902918560800620594) (lf 33537051025421)) (node (lf 1564847) (lf 1134992876326256668) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 129749620613128) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 891820483057057800) (lf 3178773) (lf 3178773))) (node (node (lf 10805813401) (lf 1008923975214694486) (lf 1062957271447437380) (lf 10805813401)) (node (lf 1053955576127045770) (lf 1080973869248479276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 105015306240036) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 990868890009927692) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3211609) (lf 9002902897670079692812) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1117024662070427760) (lf 1099008059235991640) (lf 10773348923200854310916)) (node (lf 7315431437) (lf 1135002771930906670) (lf 7315431437) (lf 7315431437)) (node (lf 8255348851) (lf 134155384815652) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 1098959680724205588) (lf 86321394720901)) (node (lf 133603213631667) (lf 9298059812248247402512) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 8265069188806141919290) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 122608700555332) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 100066497314860) (lf 1062952873400696870) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 7896071238244798824472) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 81369766199304) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 900827140340645946) (lf 909835981346619448) (lf 103914386137229)) (node (lf 11953940559313576148996) (lf 8855364982673246896156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128777) (lf 1004413776973873164) (lf 16175128777) (lf 16175128777)) (node (lf 3178789) (lf 7305577262904345001996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 846758097832935444) (lf 10000375941)) (node (lf 129204361715851) (lf 9297843639466133225488) (lf 129204361715851) (lf 129204361715851)) (node (lf 925775) (lf 963872580610506804) (lf 925775) (lf 925775)) (node (lf 2007157) (lf 945849386612178986) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 783715955561054232) (lf 891810587452260388) (lf 13892706443)) (node (lf 33538930286629) (lf 8855446040869469945872) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 8265069192104676802624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 1004418179181199434) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846089) (lf 837765199141748782) (lf 7305793452179133595690) (lf 48932092846089)) (node (lf 35738221977645) (lf 8855364980474223640600) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668572) (lf 129755190755423) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050865) (lf 93462246801416) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 1008911880586788928) (lf 7748515319844572790844) (lf 778263)) (node (lf 118211393151111) (lf 117653515960364) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 860285395295158292) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 1062926485121433612) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 6936777493816350752788) (lf 13745036271621)) (node (lf 11068316684945203691532) (lf 1080943082922672144) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7583899665) (lf 1117005965339246644) (lf 7583899665) (lf 7583899665)) (node (lf 1135043461982863588) (lf 105015977410616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 1080953530968047640) (lf 945859281344233508) (lf 10134659219)) (node (lf 30239992635415) (lf 900803493190008856) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 9150512912042392404040) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224522429) (lf 1099000918718709842) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361555) (lf 107214866432052) (lf 990889780730855474) (lf 10537361555)) (node (lf 1135012671898730652) (lf 900805692213264412) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 108858027065352) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 5906038792) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627507527822) (lf 1080973874818842696) (lf 7453376426261984362564) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 1135009369000722476) (lf 5973286921) (lf 5973286921)) (node (lf 68726792429613) (lf 990896931314827284) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 801717703244398604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10403029131) (lf 3539327) (lf 7453331363877431509012) (lf 10403029131)) (node (lf 12953444497) (lf 9150404794865009737744) (lf 12953444497) (lf 12953444497)) (node (lf 14832787653) (lf 8855301946572114755638) (lf 14832787653) (lf 14832787653)) (node (lf 9150697582724241866934) (lf 134155384815672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931263069331474) (lf 900827138327379996) (lf 990902974870536228) (lf 10182836931263069331474)) (node (lf 66524279136281) (lf 981868287690702872) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 8265105228598277226574) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 666609712007053320) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 864791194952532022) (lf 1098976173398622258) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 7084387479601361141788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 134155384815624) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 108857557303304) (lf 3326229) (lf 3326229))) (node (node (lf 10805780625) (lf 1117010366271782998) (lf 909835982286176326) (lf 10805780625)) (node (lf 893003) (lf 1080977167783411756) (lf 893003) (lf 893003)) (node (lf 16175194343) (lf 105015977410596) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 7305757406889440149516) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 8707709956493916209164) (lf 155655)) (node (lf 15101075617) (lf 1080983768276009050) (lf 990900775847395398) (lf 15101075617)) (node (lf 7315628107) (lf 1008926169741606956) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 122608834625572) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 783715955024183312) (lf 7305793440084505690132) (lf 13624369291)) (node (lf 16174817425) (lf 7600923328666862616592) (lf 16174817425) (lf 16174817425)) (node (lf 16443400341) (lf 9150512902146787754038) (lf 16443400341) (lf 16443400341)) (node (lf 13872496543863466033208) (lf 990895278490615868) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10537312403) (lf 1008913529384468508) (lf 1098999263142838308) (lf 10537312403)) (node (lf 1531963) (lf 7084369463003828371480) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 9150566958536455831630) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 882782497342062600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 981884785264377910) (lf 103359999082552) (lf 85837127663781805736280076)) (node (lf 17248559265) (lf 8265006121918684200988) (lf 17248559265) (lf 17248559265)) (node (lf 16443613413) (lf 860280996711710732) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 115454627168264) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3490139) (lf 945832893468000268) (lf 1089541)) (node (lf 56628003266567) (lf 684626311150501904) (lf 56628003266567) (lf 56628003266567)) (node (lf 43435743043599) (lf 8855446057362144362542) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 107764957872166) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 1008895936393117712) (lf 801734195516096548) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 9150512881256066826256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 9298167921729048674362) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315739) (lf 1062957271447494724) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 117658683621420) (lf 8117369126630537445418) (lf 12282159239)) (node (lf 1548349) (lf 9298023787849274884120) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 9150593986731289870426) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 97859890610184) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 1008913531397734458) (lf 990902974870536248) (lf 8117288054694580748428)) (node (lf 1630279) (lf 9298140883638609985564) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 1004423672578670604) (lf 1974501) (lf 1974501)) (node (lf 3326245) (lf 76968364376076) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1062930883167944724) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 8264843985735028801552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096335) (lf 1008911876090232884) (lf 7584096335) (lf 7584096335)) (node (lf 13724936103172250681444) (lf 105015306289202) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 837759151089598488) (lf 1062947375842476068) (lf 1187857)) (node (lf 64325255864341) (lf 9298275985030361579536) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106505241) (lf 9150548936441364922432) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792886373586534460) (lf 1062960569982378058) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87971199107220) (lf 963865988708352046) (lf 8707809052178392956970) (lf 87971199107220)) (node (lf 68723839311901) (lf 8265123213309972791320) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 122605478772744) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 93464394285064) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 1116999922857476160) (lf 7748524327043827548220) (lf 1564833)) (node (lf 8486466157489704943750) (lf 138546787024940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1004406080929234964) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 6567806579146423091212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9002812830075578630164) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 819734300642934800) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 1117012562409111604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798679) (lf 122608834625592) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 85764860043292) (lf 891820483057057828) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1080947480969183256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 8265123239698251857992) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 134153237332056) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 119857706909748) (lf 8707709977384637136946) (lf 14698111123)) (node (lf 532543) (lf 1116978477548273692) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 122609640030216) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 891816085010481160) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 7748542345840383574084) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1080969471201902636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 1098983322371915796) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 9002812825677532119052) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 7748515293456293724172) (lf 1204357)) (node (lf 319523) (lf 1080987066810892384) (lf 9002956974950468698186) (lf 319523)) (node (lf 892997) (lf 1135030259721961516) (lf 892997) (lf 892997)) (node (lf 1657395039200723052) (lf 12818513956) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946263563) (lf 819744752043212816) (lf 7453376399873705295892) (lf 1946263563)) (node (lf 32439150206995) (lf 9150449830861283524624) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443285653) (lf 9298167919530025418806) (lf 16443285653) (lf 16443285653)) (node (lf 17249018101) (lf 909834883244310596) (lf 17249018101) (lf 17249018101))) (node (node (lf 702645114753925252) (lf 1116999920441557020) (lf 97860293378086) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 8043600154838469885976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 9298167932724164952142) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 765693303332175880) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186389) (lf 1080971125167358006) (lf 891820483057057848) (lf 103914386186389)) (node (lf 614467) (lf 8043681221830785957916) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 122604942196748) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 1098999263142838280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 1062926485121859596) (lf 4630585349)) (node (lf 1400875) (lf 7379382255796850196496) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 864791188308672564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 129755190755366) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 1134986279256350736) (lf 93464394285092) (lf 3154239495)) (node (lf 64325255864371) (lf 8855401004873196158992) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 8043681241621995257920) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 1004413780866187334) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 123158389325868) (lf 93464394399786) (lf 1253401)) (node (lf 68723839311931) (lf 8265042148516679974936) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 108856349065224) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615890572) (lf 1135009371618508858) (lf 129749620555832) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 9150666010240467468316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081609) (lf 1098983321835044876) (lf 16712081609) (lf 16712081609)) (node (lf 3244331) (lf 846753699786424332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3342709) (lf 6567806583544469602324) (lf 4764852231)) (node (lf 33538124898317) (lf 837748699420786704) (lf 33538124898317) (lf 33538124898317)) (node (lf 925769) (lf 963880277192015924) (lf 925769) (lf 925769)) (node (lf 139104933028083) (lf 945860937054306354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715085) (lf 900827138058944536) (lf 108856349229092) (lf 10805715085)) (node (lf 64324987297813) (lf 7379400274593406222360) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769369) (lf 9150593972437638709312) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067180253) (lf 115455096979538) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 1080959579020197934) (lf 9003074050948594499626) (lf 1269787)) (node (lf 68723570745373) (lf 9150666008041444212760) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 105015306240008) (lf 942183) (lf 942183)) (node (lf 9482761497348356702400) (lf 846774590507466760) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564827) (lf 963880284506996808) (lf 9002920938456868274236) (lf 1564827)) (node (lf 40136939708425) (lf 1008906378532012076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 1004411578487455764) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 7305676342096147333132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 909808493555810324) (lf 2885787659)) (node (lf 16040452267) (lf 1080943082922737680) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 1135039055815114804) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 12818513976) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 990899676335603748) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 7895990173451506008088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 8855446071655795523656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9335178535360133824700) (lf 1062970465587028060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8043618171440365453450) (lf 131952334995508) (lf 9002893911361545863218) (lf 8043618171440365453450)) (node (lf 1581247) (lf 864776894657495068) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 14965997576) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 990895278289027080) (lf 3293453) (lf 3293453))) (node (node (lf 4362346513) (lf 1117005970372755534) (lf 8707809066472044118084) (lf 4362346513)) (node (lf 129207314768011) (lf 963880277192015916) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554573168868) (lf 14965588004) (lf 138554573168868) (lf 138554573168868)) (node (lf 3473729) (lf 909804095509299212) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 7453376395475658784780) (lf 1204359)) (node (lf 1466531) (lf 1135030262339436640) (lf 9003074068540780544074) (lf 1466531)) (node (lf 892941) (lf 864786790262145070) (lf 892941) (lf 892941)) (node (lf 1974509) (lf 129757338239012) (lf 1974509) (lf 1974509))) (node (node (lf 3020136461) (lf 878307490117713936) (lf 9002956945263654748180) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 8265042144118633463824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154513055892) (lf 9298023806540972556346) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 945863680263340100) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659591) (lf 10939170860) (lf 129749620293670) (lf 5838659591)) (node (lf 138001394393267) (lf 7379535382582227583000) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 9150566962934502342742) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 882786895388639240) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638229) (lf 1135014320695902262) (lf 990899676335603768) (lf 103914654638229)) (node (lf 1663171) (lf 9298059818845317169180) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 882782499154460684) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 6567707499954620760076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 765693303332306964) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 8264825971336519286800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1116992771199516724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 105014769418282) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 734172511369134104) (lf 97860293378084) (lf 9731956871)) (node (lf 29140480991253) (lf 8855419019271705673744) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 9298059838636526469184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 1004423676470984774) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 138549404860460) (lf 846770194340085802) (lf 48929945329673)) (node (lf 33539064438813) (lf 7896134288639582126104) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321753) (lf 12818571320) (lf 6510321753) (lf 6510321753)) (node (lf 8657969217) (lf 129749620129800) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 927848738507571264) (lf 1099008059235991608) (lf 221207)) (node (lf 127008023060679) (lf 102258474123308) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664420122824) (lf 105013292875796) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3457325) (lf 945832893064970252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 8707628896098669903892) (lf 13355901063)) (node (lf 59927477723173) (lf 963849490866208784) (lf 59927477723173) (lf 59927477723173)) (node (lf 925713) (lf 1135017065582231604) (lf 925713) (lf 925713)) (node (lf 16980582645) (lf 1062954527366152242) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 981891931351760920) (lf 134148203675684) (lf 5570207763)) (node (lf 31339772796967) (lf 83566373732376) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900403601495359512) (lf 8043708267617806041160) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719037) (lf 1062964968028889170) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 909824986230226994) (lf 6107144219)) (node (lf 139101174472861) (lf 85765396987932) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 107764957872136) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 103358120001544) (lf 3227907) (lf 3227907))) (node (node (lf 1826967) (lf 1080973869248479267) (lf 8707854098070271393852) (lf 1826967)) (node (lf 5973286981) (lf 900822184887795756) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 1004418175557320724) (lf 8389533805) (lf 8389533805)) (node (lf 3506487) (lf 8117333081340843999244) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885902347) (lf 3441023) (lf 1062930883168108564) (lf 2885902347)) (node (lf 1581231) (lf 7896026197850478526480) (lf 1581231) (lf 1581231)) (node (lf 14698569875) (lf 7600923349557583544374) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 129749620613176) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 945864778902454308) (lf 29139004497941)) (node (lf 66524279136309) (lf 864774695634239512) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 1099008064269221996) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 138546787147828) (lf 909824987169898546) (lf 18143888187405)) (node (lf 1581121) (lf 7084369465202851627036) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 134148203733000) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 107758045659144) (lf 3195157) (lf 3195157))) (node (node (lf 10805813393) (lf 1008923977362178134) (lf 1098986069003272260) (lf 10805813393)) (node (lf 1053962173196812426) (lf 1117002666804314156) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 122607492284452) (lf 7449927727) (lf 7449927727)) (node (lf 3178821) (lf 1062926485121597452) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3277145) (lf 7748542315054057996300) (lf 1597579)) (node (lf 10773348927598900822020) (lf 1135039058432458864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7315628045) (lf 8265042160611307880494) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 105015306240038) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 963859940119330832) (lf 9003074038853966594068) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 7896134284241535614992) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 8855364999165921312826) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 990899682979577924) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 102265520603180) (lf 1098981670956531750) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 8043645190834743672856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 1062930883167813640) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 963872585778118714) (lf 108857557303352) (lf 121506572181645)) (node (lf 15369576645) (lf 8043744272225569259548) (lf 15369576645) (lf 15369576645)) (node (lf 1974503) (lf 945860934504169484) (lf 1974503) (lf 1974503)) (node (lf 3195173) (lf 7748299120674179547148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 882786895388770324) (lf 13221601413)) (node (lf 837765199679471754) (lf 702640709660016656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647185) (lf 1008908577555300404) (lf 647185) (lf 647185)) (node (lf 68727329415221) (lf 105014769680426) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 909824986230177828) (lf 11745222791)) (node (lf 33538930286613) (lf 9150593946049359642640) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348809) (lf 8855365002464456196160) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658419772) (lf 111063492919370) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 864786796906020910) (lf 7748515309948968140842) (lf 84628054252200188107210772)) (node (lf 35738221977629) (lf 9150512885654113337368) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095008) (lf 105012755791880) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050849) (lf 846770192460890120) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 1008913531800387648) (lf 8117450201319434911804) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 119852807651372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 1004400583371014164) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 1098955282677268492) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 7231925398996240449556) (lf 40133852274697)) (node (lf 11068532865973856059428) (lf 1116971880478507024) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7584096273) (lf 1008923970718318644) (lf 7584096273) (lf 7584096273)) (node (lf 2023543) (lf 122608163455032) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1116982327987077144) (lf 103359999082532) (lf 10403094675)) (node (lf 65424633258023) (lf 927825091356885016) (lf 65424633258023) (lf 65424633258023)) (node (lf 104575551798932480008470554) (lf 8043744296414825070664) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664527069) (lf 120959097602136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361547) (lf 105564055535668) (lf 1062947375842525234) (lf 10537361547)) (node (lf 1135012671898730652) (lf 927827290380140572) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 122608834625544) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 120952453529608) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1117002669690388552) (lf 7748524331441874059332) (lf 1318945)) (node (lf 13490512069) (lf 900825483422728236) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 1004423673115541524) (lf 8389500973) (lf 8389500973)) (node (lf 3440955) (lf 6936777489418304241676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476770955) (lf 10939293740) (lf 846758099712180244) (lf 11476770955)) (node (lf 16174669969) (lf 9297978747454954586128) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 9150449851752004452406) (lf 16443482323) (lf 16443482323)) (node (lf 2039929) (lf 882810542942093372) (lf 2039929) (lf 2039929))) (node (node (lf 10182836929063844724740) (lf 963877533110681628) (lf 1062960569982205988) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 1008889885857579032) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369947) (lf 8855401038958056620110) (lf 8389369947) (lf 8389369947)) (node (lf 1007711) (lf 76968229961736) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 878307492667850806) (lf 9003001997752602951730) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 7379535384781250838556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 860268902083624972) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 1062958370958917640) (lf 3375385) (lf 3375385))) (node (node (lf 12953329817) (lf 1117010368419266646) (lf 8707773038774536716358) (lf 12953329817)) (node (lf 614413) (lf 1117005965339246636) (lf 614413) (lf 614413)) (node (lf 16175194319) (lf 122608163455012) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 7453331359479384997900) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p31329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce494440798b7e01e2953c397254d4aa61cb92a8a55718e49555293872e4a4a933c57924cd49fe0fd927ea5070da49415297872e4a5a93ac38d24e949ee1c9927aa4930e4c92452918a5e4a4291ec517247909d61ba8274886f14cc21b423f842a08fa121c2150485090610a8240874b0e4c1d244ed8a5e13b21f9c39707e50fc61cb83f098ff085c63f44318a6610c2217c533085d10d6299843485db0dcc17642f186e60bc2192c37106490c7e1b8831e863b0dc418e4245842a091214fc217053d0a8e10b82a288f70e6423d43c5872a0f1225ec531097912ee29884ba897314c425c42eb86e60baa177c37305dd0a9e10b82a68543085c15042a5842e0a92123c215048d0f1e1ca83c687870e541e143bf872a0efa1e0c39507810fd61cb83f487ef0e5c1fb44b58a6212d225bc531096d0e261b7838889eb14bc27a44f18a5e13c2277c52f09dd13ce29784f2a46b0e5c91a453f8a5a14fa29ec52d0a79150e2968542a5d7085497552518a6249420d7c217035d49661b99258a633160c32e5317827e20bc3c1c8590f051e5e3cb81be98c7130c631531581ae4bfa989c5610cb91f5642c87d4a62319241ce87fd10994c3e06a92fea61b02fc05d8024873b0e2c1ce530b86e619c408f82eea613149439c853a8a8314642a0530783ca0cb4982c15503091e4e3fa8792a5f307cc97c45fd8d4a0c7a2fdc5fd0bf615c2981c373023e0baa42bc85910ad4c0638587130dcd4bfe1c5803901fe4b1c1ce52fd87320e4c24b52fb8a6219dc1db84baa5f3149439c853b25160dfa97bc3970ba215c297ac03d24710c861b88320a4c7498c0fa81cb03510a5e1098296a5e71a9419052f18e820e223b5c82b0ed54bbe056826a86470dc419152ed86e21a9419152eb8ba2022412252e98e4e190436052e78c0e180c2b844d7893e135a972c21100de08da2a2c7490a894b8e2688ce0a5c3132426184c719e14b7e96f813d026e3e6296fcff3026a3e8296ed2dd25be404c2019032a5bf4b7496f840120294b7e20392dda04a408c20c900c986f105420883ff23d52bde79e9051026e44ba57acb0715ea2bdc6178305186d2bde17c82fd18952bd65838b0315ea0bec57b52db8e521b0296cc12109714b5e204840523f14b560e081cb028901e61088079046d4b4e31684928ffb20ac3fe52d18382072c0a552cf81ae00dc1679253259b493407f477b90561dea965c6190c261c8a964c5870dc21972963c7ff0efb1f9c3be47178e2a1c5c1d8842ea58b0dbc3a6820707114b0e3a68542a5831d0437652bf8bea0db40568268a57b1cb41be52bb8af216f4108806f24ce08d495cc7ad0f394ade94c873b0e454ac63a692b0a56b04f409b906a8f8721843e152b38bb6175c60752b18a5a081c2a252af83fa4ab605c80d0829b05342be857923f50536878857521e505260a481c302994aae076847a85cb0dac17247f98ece1fe2944c36725114aa604083f2a54f058c0af83f2a54b14c42f7802502ba0772951c7e90f7321cc3dc52a1838e0764068529f905a1e36434878ca53b07fc94dc12102954a66350869f0ae102a62e4860a814b029400680a8a52f02041fa529582ae138a219c533018610ca949c08107ed4a46353847509e14a3e2e68570a51b16042e285e8a5171fc4418c83310614a260f98380a50f00f406e8024a50b047c0ff814aa5071a740ac830ea5030dc435685fb0e4549fe296851b0a8149f629783710d5e1c8a93dc041074949e632b86ea835f18e407682a2835b06b40e081aea4ef0aec06a8100a4eb163c02883aea4e70874938c06524df1e7c3b3c8630ecd49b620791aea4d7104c8d65269882e46ba933c20d006609641105265841a0b2c1248220a4c707d40a3483d90a220f2930c2cb24bf1ae4325525d83fa052a92dc40f23291d6e3ad884b0c95496633d812b05dd495e30a86110e45495606b8100a4a715f41678220a4a319ec09584b8a49f0404926c7a30ef320fc3bc524b8d1a1a3c3915249807e0e92923c1150cc6050434487858f0a20cc42e52458d4613c291cc07f013d1bc6296854481bf0e5c2e8808907e9037606f80dd03b910ce30484328ddf1bbc38486f09023085c91c48098a6610ca400c86110111d4e3a988008f5b21843d64803824207723e4c75b10211f163ad87c88eab1d5440147ab8f56218c3e247a990c21ea23e3c7c70f5f21443d74771908a1dc2921c1f7013a069a2f7c125025200922f5c5ef0aae17aa920c1270246009291fc11d0236009291ec6a302c613c291dc7db10e621921bfc36706fd31fe07082a2962b02440654b07962a31fc18182f7160d31fe58a8c7f05ea2c9258ac30105e60bfc58a523981c218bc15152378386072c0d551a7a46e465c20291a6a46f102420d9190a46b057c0b183f6a46748cc8d4841d232148ce2058405233148be0e281cd035548b68da82cb21a50876106821ca45748b4917922aa4633f7c7d782b9201148be91790e5055645a2916d22d05820aa415e90c8a45f0abc16290b8a45748ac916d22d056a0b2c85b522da1ae0ac48b0522ba196454415c918ca45333bc22a8a98a44f11342288439154548962278453087a3362911c11f029100c60189223005200b47c9522380623c340198efc806300ac01880371dfd4886910902f0836486a910c41d083240b290fc1f306f9) (ReplayFast.packedGroup 6 0x29c40fb84530a7e31aa625c1fb0a7d2f16581936514e24dd45e2934318952f165818bc51897147c6384bc5a6ea4d945388bc5050e312c58184f70e5a177c9b18c6b03e64d5434b851518cd4dd65818c6d08a6146c635536588aa31ac9b1c51b16054d0e1438c4b068a2f125b9c37126e92c0e9cb8b0316e631ac620c2050a7d2dce9cb845327212c0e9b2939b2686312c5b99363160602349a18c4b0e724e74636936509ee2dcc0f292bb270e4e940a7815525da31029d3c343270d2c0e27b934318962dcc2268c5526c62c0a9ced36508a64e6a9cac7830fda0e029b2c4f716e64d0c62581e5257631c41a3872d265e1fc43c8939518da4e74046938726ca053c0ab8c4118ce1abc19193a50a1a31aa9d2c07f272e10ec62e827f019a17fc12193a38ba220229cecb732686312c1a3939c98c708142a24b03a72e10ec62e8c6316054e7695d8bc50bbe025c30b9006a72b2dcc9a18c4b03ca31c4396834709ee114c2eb8c6b26aa1a5c9ca539794e24e5c9ce845708aa31b463593a18e7a14f29cfc73f0a794e769cb8a7108aa4e6e28c8c6aa72f29c49a18c4b16e64aec6388347272e024c28580a520094e663a4853ca72f11546358b732686312c0f2932f0fe21e441a384f70126061c0ab93958a1a319a9c9c7e702ae1a5c0df84a309c14e461428c6ca71f047c0a3538d840a4d9a9c5c2850bd54e261da8434a70f0dfc9c2c18727071e443f85349a6920e72419c69d10654a96319867c8f8b027495247598f8a1d629aec15526b94e060ae815f00494d7619d935ca6ff0584976537d804a4dee0ae810703514de638587130dd94dde3398722a6eb1aa419093738c661c8a9b8c5f904d14dbe3108794a6db1ab4191536b89e21c4c25c53698d46143c37653678e7e15029b2c155065a061a997c347265d4d8e1a18bc4a6c308bc95f535f82aa4d7634c8310a6b71d242a1534d8b8e090295dd34d050a4aea401c53110054aee9a692bb269631ac9acc74924fd4d5e396935586fe4d4e361935190961faa9a7c23106214d3695d8c6d269a07ec22b843d14e2317495681a30a7d147639f851ca69b31b42298c6aa68b04240a452bba57631b41428a7108a216cc62a52bba68a4d34635873f08ae4aec538534d88a631b4142934b88aa29c29a4c7a70ffd4d1e92082f0a68b0d8c9a1c281050629c422b8c6ca6831abc27a415182a2061299fc03d01414c962eb87290a16055c34b83e50d864c94271533d8f1a1e5a3c9c79310dd4cee0ac869d06213f567ea825922914bbe3dc87db25de09a299cc6530dcd4cde0ac84e2a66b07140e98144a667047c1785331876615c2997c72d06fd4cb60b184f2a6570734068532982ae140c34b84e2a64f07ec28d853ea64b1f9c4364b03a55e2c0a991c6e109354c860b686af09e54c7e1d88430a63b0ec421a871b09754c6e0f293118e6e0dfa984c2050de14bbe37e831084bf17c4134425d83e61ce41bf87eb0f6a097420b825ea5af14c4237923c8a3b147494a52cf8e720dfa94fd29f030d4b0e04080a698c710ec2298c5d18da02e42ff8287086a312c1d88c6325f1211e3f98846a57b08142a147818f1a1e0295dc2050a814a560fd8542a4f308042a152778f921fea939c69709c149960e9814aa4c3212c416525384021bc241bc1bf106d491e2ff8434a43f15ec9884b15876212ea43ec72b10f7142429d487981da18e415248778f6a097a43ac02d24e521ce264924690e315f4930486983c62c522a0c52d0a81219e20592d690c70db497748618a5a4b0a42cc3672579214610692ce908b096495d48338a4e4a52415c03724a5209e2be926487cf00e493b43af8e7649e214ac21305290866106821887030d9c1c0426986da09a211bc211046d08d61088234871f0e3c1f3438d871a0eba173c36b05cd08b6107822c8453083c114422b841e08aa135c36d04d50b8e1b582e2843f083410f421b841a086a110c20d04410a6610982988feb0d9c90f437d86ce0df21bdc36706f50de61b3837888d70e4423543ab871a0eaa1d6c38d0759119e1c8846688d30e4423444df8a4e137a271c52709c51d8e3fa87628fe71fd43f947e58fea1f923ecc7f50fb11f063fa87c08f0f1fd43c341bf906606fa3c8c8330f211f9e41988268ee720cc3b940098fce00223d3c7e70f4d1db63f3876c8ebb20ac3ae476f90561dba409c82b10251d7e422875e9087211442147bd908a1ef23dbc8450f6d1f3e42c87ce9033216440c484b90d2219a411c86910451f7643487dc8f9b21a43e647b590d21ed23cdc8730f351d864398760904321cc410481790e6205a3edc8730fb51f4643987d0907f20fc425481f907e207a0adc85102b52076431881c9017218c405479590c21e523a8c8610ea12036430880c8e0f21e4383483b90fa1c1a41cc8750e0d20de43d8706906b21dc383479b90e21c1a2a9c8390aa51e6641b85528f2b20d42a947899076154a0dfc799037d1d8e3cd81be8ec31e540df415b8f12056a029c76100a51d7e3b1805280131d7c004475d8eba00223acc75900111d5e3ab80088ea31d44004430f86d20c3a188c3690621138629384e0895314a425444ab8a5212aa236c39108d914ee292853aa5ef07cc98445fd86e217f2922c52f248915162968544a5e30dbc97852d98a624b62979c21525ed4a261b892f28b7f)) (q (ReplayFast.packedGroup 6 0x17b2a34c55f0bc9519e2aa855f0bd11e163c2813ea8cb1aec32554638b8a4a5aa30c04b00cd517e01b813527e951762b3865ca8b71b84a105459a81a37f2a2bc03b2692087a6a4c1351a9151561b883731d523534726545380fe091aa28c7890f4e0872a27d349043951361b88375289717440448246a8931dec0805447899e344a1c6c38d0a9e11aaa22c7c91009510e2be94418572087aa1fc4c9099e2ab2558cab11476130c55f526fa4de0872a1ec52b016606faa1dca2b05f628b2a1cc79d0f4a1d443bd808f020150de3ae87a4a77f4efc9138cd9087e2a5aa1ac5c5252550ce3d3821ea86300f40cf92c2a85f4e0c0c2542d827a019aa15d349044150a62729292a8371b940d1835ea8171b849a6c6170bd538c60d1837106de1b8c1af475b82e21d6a715c37106e6389e0768639054d1f1e2e285e48eb71ac41af4237843e1d6c3d140038006001411b87c70531389666882fd18f9387e1b88375283d37b65f482f917a536de1b88375269936160ce83589a9b18bc1504afd9bda3614a058e1f15fa0ae471882b71b6e35340168e2b0f4a08742bf848f1c4d3616a058e1f15fa0ae471882b11c4a0adc6db837106de0d641ad819d0dc23612715cd4d005a38ac3fe941b1c4e15fca13541ba816387c57e82b71b6e0ae4a0d542787b60e72a12c1a502f2508e5b78b6d065e2dd2a10c37106de0d6aa0fc07f047d507601b80ff249a087aa0dc48f1c612bf67108afca83316541e254158c4e036c2354e2183aa071c0a54afd9c420dcc1b78af5282a16d4a0c8e2b15fa389c1ed8d4c9c5b04e407f4afd9c560dcc1b78af50e321c440e381cf091e195c24484831b6e38b42a184f102722bfc57e84fb160950661b9836f282f30c457c82f9188950561b9836f1c422bd4a09c7110e3e1a42a05c37106e60dbc150829f273a18bc0698db71c620b3c01b857d043e1e943d1877b107e03fca05812f0cfe2bd4710541184421924717c83f0f45361671782591b09503e3108648a81b1b841ad540b86e20dcc150861b0c5e192471844a9899212a2a04c34110b1501e1b486990f355016a02940719b2112c54b540788be111c54954059532336c2248ceea6e718dc9b954038d321b0aa00c09303c6061a9ffc6530cb64b9a9fec70b09754fee0e584f4a7f304840a253f7805a15f416293f580ce49bc10f53f382da1abc27853f18e76195c34852618e5649829f7c7450d214fb605a80b700494fae28d92958e8a4a520a9c08f02a6061a430c1550d320c3a103c20710c14fa63a286f085cf19a408c82e6a7cf0d3c118935e8953045433184a8a7cb1f7441c53e38f4e1e229f0c57f07394a1e03f8215250d4f7e33282fd0d054b8e7b0813720ed4ace97192b318154a7e0f3815709fa4a7c29d53db8fb64d7a9ecc2fd0226199417352e3a566177c69752e1a5c22d2c59784c516814b8697092e31a392d166068bf309a22b92595cb4516554f0e0be817f1f412d162668b4499cb04ac25e4b2ba78633942678b2aa78713042618b32968b132c25f8b44a3d7198c34240eba5ba219c8f5841d2429039e07580e703b930562ed85d718292e9e282850709f22e9a9c4c46f0969488691091f2a59f07ac1a0872d05fe0df2898c72d0d2e13fc9aa4e4186e205840ee4ca9818217fc9c44ca582c20c8a615c51d27864ef49e1851d03ee329450d8a1d1a5a30449ec8533017209e41408c2b26963344046809d013607cc9d1937f195208c419593cd259e34ac3f5851702c61ed413084131c82077491f924115ea44c2652c27908a6147460693db01724f0c9a5808d0136176c1408ca526fe4e8e121860127454f6e28e93db27bb10f468653db88a64f6628e93c327af34b421d8d10a7ab4f546968ac3089234429ead3d508be112c68653d5957e111c55353d38c12030c21a533b865608c499d53d1a73a48aa9e5c31127960dfa9e7c1f3279b08c4195869d02b24b3c18893cb8fba1faa9e4c07f0f6d32966678d2d181a30a43d98ca48f6f171c12147b38bea0cac11882610f661edc3dc87ef04d206cc98853c3850a4f0a951d2a304d14dfe1aa937ea78b07cc96753c3a7864f142d9844d15354f1e0ac87db06214cde34e9336a78b11549e1c51d157e11442d98cf0a78308c419582610f661edc3dc87ef04d21bdc1bf53bf887611542268a92a77b4ef455f845315854a260b09288a77b115422b8d2ca7770bcc53e53b983de4afc39b87b90fd20e029dbc105021600929dac46f09714eb69d68167053d4ece02f8140a75b06bc9d682a0a76303dc0f08184a75f1a5c3614c5d98ba06129d6c63709e14eae09182ea82bb057408381a6a7530a3494153a5851a0c3a9cec0e1053d4e6e09584baa4c314ec93086c0a72f11bc38984f0a7230e641cb84eea6fb08c495f537582960524085923ea6cb005c08747818f0206029b1c1190cd220da9adc79103094d0e384870d257713cc636c1cd101131ae3c9818698bb1e443f14c558fba1eea5e2c1cd09e52c0e3bd87b094e311bc9284151846e01243ae87b081e703cc0a849738dfa1b0a4b8cb03178a29c46338c6b257625cc4b88c6d03ee4d0c62e80b90bfe10d42268c55076a4d2c04d809d26f94d2e0fb92aca6872c0c5e28a7118ce10ec6354c71a45e0342636cb03178a29c4633934b18d5319e0fd935a94e331b45e28b0308ae) (ReplayFast.packedGroup 6 0x91c61d8347188614642268c3e848f05c42a78309048e390a14acafd06e20dcc14a8dc51c3e36ec1848c2d05ae370214ac6210afe00ec57e80d5052a087c3ce87c3052e0b5c72e429581aa18842bf803b052a087a30ece570afe00ec6c58d7f1b22361c6d780d50442188414ac79d0f4a1e8c3e1877b107e0a641f3833b0c9504ce2a3836500ea04cc14a8d8b1afe1d6c6d742958266395c01d837106de0a543d2877b0c3a2dac38c83710e220dbc3d586e706ba05c470c81008c3b395c14a87a3107e1e943bd857f00760dc41b9836f1c120d641ad81710d62040408180d5025e39647238af50cfe1932099c57f00760dc41b7861d026638c4a068c16826704cc7188ddd0f5610046f88dd0826700ec14a87a50ef6387c1b8836f0266391c039940b820604e472842958afe00ec10f413381aa15fc01d8afd0f3a1e943e1877b0ffa040407f839d292e0b5c14b862701aa2bf438881c706e604cc14a949108fe150ca0584cd1865502e0e387110a860dcc76f8e3f0a0e08c45e7461d9b1635fc6c680d5056e18723adc621056e03543ad4ea99af21a1274fc37106de506a704ce0907f2374272bd4491b7a0b3c72c4c17982e378415b8e56982f1eac15b8c169c33035460b8e568f57377420c8de08a8f0d9403a8afd1c9a36546e4854705ae39822a3c0d5056e00dc2a38ea90f5639fc74f8e1904313a7e06a879d0f4a1f0c3bd82970202189c0be8e9508fe3a7a3d5c037056e03542a38ea915fa04cc1b98e1f1c761eac10f879d0f860a541188bb48f5715e4a058ea48a8f15f4310821f052e08a63e1879c826704cc3ce821f0a96151c14b87ab045104ce3d487c302651d6e01b857d0eb6087aa41c7610fd14e1e0f293868eb70dc41b787a50f461dec41f81010eb6192aa2cc617251938262e285810bda1b94704544985720adc6f34df18dc237c2149c0db05253b662bf803b0439305e20c8e528527189c236406d95fa083c1b8837500d9091e57e820f06e20dd41b78293065a305c036c22504461e243a885b900da091a71ac37106de2edc5dc832d16ad361e12482571b0e36dc6d44e198492387c71d4e138492387c71a4e09881a37726f8c5870b8a17b26d9c32f177135e63f9885e86cb01d470083651bf13526399868510be1fcc1c04d358e660e02039c17106b101361078073009a00225b5c1a306b1153e1b8837306de30b4617832d16d50d966fa8afd05ae36041b285770af6385470c854f055a35e46d9454fa8a637c41b8836f0a9e0c24a2c454f86e20dcc61643659bea0d946c08db31af22bf416b8d351c32153c6a48e088a9f188457e82d701b6153a6bcc37106de0aa46c28dfc9a93386438881c706e61c7c2408e130a86383c34886810a6e32322a7c2970f8621242a74d35891a1034709454f8c921a0470743659bea03541568d4925fe0f5c70741338452153c14b407580ea04cc1b28d8089330124a3843659c560dc41b9829f273a0a8400780d3003618bc1b2837106de0d640d1849886cb38647048e011b6600e430d8dfd059a34d41b294831c2934d6358864b109a029c3bd817124a90d9601c837106de0b3435c925f18863134426832d289104ce03a81330af63802099c07506e20dcc6a68e1880eb0a2c03a857f0afa515203ad48706ca04cc6bc8075291a36ba30ec21f0f4a1dec07f81351a7d01d61b29487026635e46bf8e2b1b3e035c69a803b06e20dcc1b782cf0c3e087c03a87a50f461dec41f80ff0202192432581e10c3935e676c8d78a92b003c00d80a29db300ec7158ed9059e087c3d2877b014a05c492a8103292339ac09a8d629db300ec76c9491043e1e943bd810102e20292a49c01b014152461b8837305860a843178e7a9af3522c2078de082670d94a43949515fa524c06383650076521c161821f0f4a1e8c3bd876b107e5244a4c813315fa00ec06382c3043e1e943b594910ef635e276cc0d31db135e6161803b1c560dc41b98d631af2035c3178101054e05c4639c00f0036029a099ce2b06e20dcc1b78d6301ae187c92a80ff0c92192c099861d85fa0c1430e833b18e5526e37285ec8c3b18f4715828b06e20dcc1b782fd060a31cc0aa849909ee061c3c587db061e218430e864aa9332bf401d80c70586087c3d2876b292234faa49c365290e00ec715949529260b3c10f87a50ffa0e74a4c83d91ac55266167821f0f3a203406b80750c3e14a42355493a91a031c57e94931af1525e1eb8e6e80eb0b3c03a5495818e2bf46a1949380920f64a38548d86e20dcc6a64365a90e0a2c6e4948f291901d610f861f01ae0e4457e820f06ca1e743d287a3101a1dec41f846b08da495407f86490c96132433181150d2e140c0ab81e10e4e1a24439885d00921f9c0df875100ea138aa48c049026a0182a47c2cf28a9523601b8afd1aae012410f8e610f4a04d4a2f876b08a20182a45c37506de522630b8288a4bf187c92f548786e20dcc9ce5485a866213aa41c5590ace17b2a40c3d91af151fe0248066a8a70dc41ba85c728a551f612c821ca8f70dd41b78288a89b36541258e3a80070c240014d9b9b0e51346cd547981ae03faa3bc13d27ed51d60ce80a6a8e731d417e8cb49db3035c1b883731c560a9c3178ed89d1b01bc0388e3b289a3a32a38c02f073a1fe4032546f8ea61fdc1ce546d85fa0c145e4546b8abe))) (q (q (ReplayFast.packedGroup 6 0x404004808f05963c5423181310dca1252098c3a30bd9023e30f857d004e003402080d701b63c4402982210f4620fc1d1857d0c961ac42f684171e3d014e12a824b1e2a36f4787400982020104004805301ae0ffc78d4053820200242b3861f07420104013800f0016014c7868f1b041a15f403881310f3a023c6e282cb054a3c541898f0f04960872098c55f0b720e4440687950ea211ac24e83a91bb9023e93382211e3e092c2e38f0e80a70404004805307fe3cc2029c10100a60aec10985b90c3e009c1c8857d19ca023c9338de70a9e1e743d181770f8620343ca883f05320a5c236846b0c96192434e811905fa149c35a84c90282199c9ed877e811f04042be80530576084c30f8027011e20ac428879d0f4a1e8c3e1880d0ef620fc14b846b24aa192c32482fd02ee1c9c439408f804e04042be8ce500a60aec30f83a3001a092c0478c2f1ee23e2ca4282bb0c921a04113408f820200242e383ff1e89014e11a81310afa0b3c029808f0b72187c0138391102a213c3c4846b0c9217dc1d49439043d17de1d0800b0abe12741e28f7f0b8e3d0c1258f7d0992214211ac027026215f41679432844f3d7c79e8d8b1ec104c62af861f004e045c40a877d1e663ca41638e2c822f0e84005846b0f5e3cca047c20d04223cdc2e38f2480a70024029820d08163cc2029c5750b72187c1c88053011e1e52029c053004e15d43d58567001e1e7408b8f251e4e305c795411784b220aa047c0270012157c30f83a100160e44406846b093a0f1404781170ea1023e0388f31059e023c6f341178752102c7bd4053804e15d43d585b90c3e0e441088253022e014c3ca411784a601bc10880270aea159c2dc861f0742003c005879d1056045c793405380de08443d692e500a608d2004c5670b72187c1d08041004e003c00585c50ba200240988f0d1e6e3c9406b857504a6084403781178f3230f2029c391101a1d44236846b022e02bc11383a925061f74029413180120a2c0078027008204c42e885c50b72187c1c8820d0afa1c1c3d880d701b21e743d18d451a823c7c78787ad0f2a20fc12c8871108a4b9432586490bee1a64393866110721f7418740098082002438380db01ae3c42383c57d0016003c0138041074204c430f85c50ba21ec43d1883f0c92192c393820d0b720e443ce8795101a157c236846b0a4e127434b83c51066199c7a1849f1e8d199e333820d00de21143a8836d0bee045c057822707521d7c38348339e923dfc03783a90ea11ec693382210aa7092c7a440098016009c02083a10ba217142af85b90c3e0e447868f371e4a035c2ba8253042201bc3cc82351e661ebc23588150f9200242a982271e451ebe24e849f10651e662af85b907221ec43d788130eba1e64235849d075220ca098c1311b8b371415c82bb1e19371678882cf1e4d04c62b382a5060e04c47868d77858e3ca2419c3c51e5d04c62e885c5059e15f478f8f0f04b21d6c3d686228203009c79c81011f2209642bc81310c471e7410e4131804e010479080d71e7204047c8857919ca3dcc1ff8f85001e00343d6880d02620adc7aa862307ee1364236861b1c11188e2b385d1054a3d2c183875a826320343d6802700823c8406b8f3902023e442bc8ce507fe3e141068d771af60e8400683911bce153c0bb817302f63e3c7c681311b8a0fdc2e88f4b00de1d6c4228751015e06fc3b187e31052188c419846c9b8b13642868469098e130c628410187fe3e1479c80411e42035c1d18027001e003423185c507ee136408087ad101a11b414985510a96186c7aa8ce51ee6371470c8f4b187b4b9418382a482033ce40208f2101ae0e8c013810105863d8a080c79d0eea04040bd8f8f187a0862311c6230c4e0c3a704c2a5060e0c4c7044e1984b2092c7c88f4b0b8e36f2709c595078538263ad8f4a99cb09546724df186264baa6f3d24f24cd37761e28f189ba30b2c12a82209b8b171c6c593f3048936f618982449b171b946c54dbb859a05e492a4d918d4613b26c5c5c70bd9361e2e385e8987b092c61e85c71e9533961648179249e088261fc5c507e930f612a85ed0dca3dca617c2cf041a187c06b817b24aa1dd43bc880d0f4611b441584d909b6092c7c18f49185b17441fb4c1786260a925b5c2a5060e0c4c3ad8f0e8f570b3492f8179109a1dec92a475b8b7a094c972461d8d4a1ba22a7d2cd24cd151e33d8ce4852b00ec1104247806600b4783422981b60ac414c8229044104ce1b280750a8e04cc123854f052a0ac415b8dc4852b15fc01d8295043e1e943fe839d07ae3a1214ac54f0afe00ec57e821f0f4a1ff41ce829505ae525a2a7c57f007636f472582c9043e1e943bd87fd073a07541b8871f06de153c0be8e5308fe393c25c8e5101ae187461e84c701fd187619d832d189a146432b8c47099625c22a7d40b1c8d0a561b881c7039e0dcc1b7854e848f15fc01d8371038e073c1b9836f1cae18741238e4b1c26396410f87a50f461dec3fe883f073a0a542a7c54f185a30bc0d4851f065e30e214ac75b1c9636f41b7829502fa0cec1968e530c9a313428c8e510996311a14acdbd038e073c1b78103052a2dbc0d4851b188e1334728475b86e22eda14ac2f91c8d091e2bf803b07160dc41b782951bce3a2406a821f0f3a1e943d3877b0ffa04041ce817d1de6) (ReplayFast.packedGroup 6 0x2a96552843b1579517e65f8449199947ae0f5817382e60df23abc64123d5056e0ad8756a8930c541525447899a133c67a543f8f061f5442b8f7b027e0aec342543d899e302aa02d40517a60bcc5f4543995ca13045705433899e1324600542795d230342618c04a74f00f49d3541b80fa0644053541597ee0c145ef540d85f62b62a05c02b1e59501617b830117914fd62658adca7b7175c5e353d9827e06dc0c052f783460292945d2f725161fd29d3c19d2926043a9cdc0e708f54dc63328688a6bf11245fe4bdda6be0d041948bdca6bf2f5419a8beaa6ab4d54874840b1f614d5620e84031f694cbe20784171f61485e03f80a2a3f747ec90b840520694cae07282a2994b0c8c6528169014d4c5e31080d505314b36042824280c300b403042298c4e08a2963c5c907ed497e166925ea5570b0ca2f4f3b8b223cea716c4fd1c594a8e019947c9ad300dc6b44c3d8b0e30f294fc36d28794a0e09382f0848f00ec123486186762182933c1e5265d20ae106882a8feb1ce43fa52478172491a91ec52f2479493e197834711ed481e10b821524070d6c8fec36323c305841924f91807e4b0a7c7c57b284d3e1627283f698e307dc6384f838cf64e6a7bfc5910b261c8a7bec58524913d3e28a8f4e9ef719941724f538a22319a7a7c46f1e95110622094049e97058c2784f45a40e480c26d91fc9e870b0c1638f38888b158c2ad85b687970f2c1ec83d323c10f2e7be83cb1eed110e0e581c3034d11062208443088a1174685444388822a8c2218abc9e7717042c085708883116c22c844115493cd602a81dc9e631134228844f1579018693780609e5f4dcc1524f238a6602e40ee48d583d604fa469c8d311aa15c24fec9fd0986284a78dc28d05a53c662e880890a2e0fda788c6010ae13bce38a88089caf079c39c93a69ca701fc1224e4f8e1a1c543734e4383f20e22716c1571c5938c60f381849c5b079c0c34e1985f60be45a54e098426105c7784de7893e5052380c4e10e021d826eec62d08f536f606b941c9b7718bc32e4d8b806e493c10f4d778eda01926b4c2c3043d35162c392c90dc2159c2f34d418e624a7a672c0f718a130f637085e6985f067499f4235806e08d260bc0d71c592dae00a80a6956301fc1214873805a01249fa43a390e60e8c57f48738982133c57d48718b124922427c3f91ba521362978533255121160ce8362906701fc0534825850a179a324c61f0c91205e00d810e9027012443a47cb81c2043a1c5c42307151ec60b886b10a411ebe0b885208ec707cc39c838125164bda1f3c049019251c21d6c0e105490a562bf8294871701442c783ac852f133c680405383420d8a026c6210efa15ec1c582bb07ce0354325864903c2055c0298299052e140c270833b0226209441487d50fca1d8c9ec804d26bd1eae29685310a5e1324a234799822a07b4261872b262e14ea3cac55528d51e262b3847a8ebf0384213c62f054910962138425106d1d7659d870788a62cf235ac31306b5199e298852f05cd19861898358816702cc9b8462583ae07240a540fba58e03ea311c0b30bf24a8a2fbc52d0a6214cc2fb8aad08762a7a2fbc4550a5a14c4299843f19f9163621e8cfc8a9f1a749f293a8893b1cdc1bd43a9a6a21b021d1c4c918bd0b9e1cc92aa846b0b3c10f42138a5e14cc0bbc5c507e105ce3f688570d11045e357816d06450406396869726a9014e31286990531013e0e0932a8013013c0208f0d020200246bb8053082e3cda029c0411e1a035c30f83a3004e00340298f3107ee136423688150efa49540bd8f350a2617b2047d43f1561014e0208f0d01ae187c01384091e6a3ccc0298f2b1b761dd4406846b022e127c2ca8f2e80a70e8ca4d404f801204040478053009e0b3c2be861f004e0034933879d0f4a1e8c406883f08da192426c822b07ee102c7c0404f804e023c080857d00a63394167820d0c3e0e44109882b10a21e743d287a3101a1dec41f846d08d6495432586490a4e04540bb817302f61c9c34b822b0cc61b0c435886d10321f9c25584e300e21d740278d69037d084e1098027011e04042be805319ca0b3c004861f07460034173857d0f4a213432586b10bda1ec46de8f70844f08149f44213804e023c080857d00a60b3c004861f07460104006821304b2092c11382350c922134173c77b012e495211ac57d19ca0b3c30f8463092a08ac3d287cb109a192c35882350bda0a643d88307048908d67a78f531b163cea115c77b102603fc264846a844f3d447a38245060e0a643e188490c961ac42f68f8a8427009c2be8ce5059e083430f882b10a21e743d287a30f521f0c406877b107e11b423592550c961924293811502ee05cc34b87270cc613247a88299052e0da417e81410efe1f443ed88170ec21e6c173935f095609942c6813180a208aa029c08f020215f4004861f07420e8c0208027001a002c0298dc5042604c4110421384b2092c78f8f0f0bd209ec1214053801a01040048053011e04042be861f0742009c005821d02631e74406846b093a3c7424f94191e31023e080857d00120104013800d01b6035c78880530c460034020800901ae036c7888101001e1eb4406808f05963c540988f1f16d6158410983f708163c6a109c61f0742010400584d908ce12741e28f19093e3c72098c0d70082)) (q (ReplayFast.packedGroup 6 0x2e1e79e824d1e512dfe5bf8b8517be0cdc64a4ad195a22e1a6f6cded15b54896229956e9a1748946778bed8872342a5ebc43d17d92dfe5bf8343065a2f5a5bfcb5d06562dfa63bc2fd18ed50366f6940d15d155f67fb83ff235154be0f583052ae52e1ea978b86aaf7401c89d824b21c51a1e3998687070155e6008801d014d55de2298cf4aaab07cc0f58b2ea82b07cc0f588d89c333864aaa83051621271ea0a8adc919b23344e3557582ae13f471855738e6e0e02aa0ccc509922c82a8dc6632a352336aa08305119955c664582f9169155aeab884532ad555c6666956f889e32c2ab6c4cf09a232c2ab5ccb3089a3332ab4c30505f6230a0c0c7910301559e39b860eaacb04dc834556395d213345fb55618e6e183c4239310aabf070c0e980d0aabb025c60053f5968a133c9fa555baab610341fd91baaab747341fc91beaab30e541c983e095a354bc0f581e515a1555e34b81570a0613823c9c7930d85555670c8c8caaa7114c9eb49c7938e2382a5bc597296d4b763e78f1a836f3dec0db830e90cf144c37340eba5ba03ac433841f083647b299cc51326711a1e6bc868690730a3441c87dd10c108b6028822caaa3024c280900490f71c9c267887a905b0c0c267882caa9f1464375554d86660cd45c6418b81ee062aaa2c157270952a621f8d0a9997055c66554a1a0d2454415b90caa877551458c4a8fa876528454783031459528617f8301147550ee4b88a69060a28a29ddd3bb29422a3a9ddd3bb06020bec53353bba77625c29ecd3831a4129f6a5486f082e7199417d817294eb29f4a1d830505fa29d253eca8f14760be453e520983c203dc9ec43cf879e4822937d26f00cd53ae38d94eb1e2130962618c24aa97133c2648c22811f04bc04740e381c61242aa4c8790ebe124aaa3c3b500b155161818c44aa87070c17853398e2a1c3499c5519aa3210ec22689cca9ab1c5438d94d4aa83233417d88c4aa7f0a3462e49c7938e0be44c9553d899e13444e9553b8aca15ac3054d218e660df2171c11305c52d0e690953916862d22a9cc4cf0992346a5a1c4c1168554de05c8430aa6b10f45cd41738e6605ca05bc0b700b1530e58982fb16453896a618e24a3d71ccc8f55533805a49c410c5531996633d41828b30aa5f07cc0f381ed159954b67c18b2aaa57160ca775497a92e3122a94c597077d549e05b9525824e0162a91c7150e1a194c37452e1965e0c146784b2b96564b82a6ed46d29b92e0e194833f06822e0a5c3cb2103c22e1aa90c30506022be2a8fd51f2a3b5474a9084c1139d547ea8f8a14aa43132ca8e55018602320a0c5c33f2a024e0c0c5551f93fe12fc4f0551d93ee13144ea4cbf997e114c21e8cbcaa371994644551993d610e44ea538583ca0cfc9c29500a3f7175c8fd55178b920fd2a8ac07d00f60772a89c5cb0485544604281dcaa1f0634053550d87320e4c2484b6b80162daaa85c9bf087626daa84c727099e141429d5507a7ce48eca0146858c821cc4342550587324fcc50654e18b9609023c2c7850d1150fe28a94e092ff044c332943e919b233417e897e97930bd45e45503823e4972a80c1e5067e0df2a7fc5610ace182aa7ec2ff12e153ee289929096b32d645ab832d176d2d6619f832916b153e632e922aa59b0c7c9668320905b1cac07b850910593aa618292cf0c823aa2238c471097153de0e59244a9eb072c19254f3807a043aa78c5c10bcd528e10b82ec905b078429d882f105a1e0c3c694a3027d1a16342853a98bb218419d815518b953be2c885b6a9db17042f454eb8762536a788c6051e2153a65b283471825539e3f687cf05a55396009801f014d538e1a68b5aa9c311d47a5546d87320e5425a4deda8da37b231cc217073218e42b84935926624d42b8492f925a24bc2b854df85f64dc2602d4df181a12fc60254df8996131460054dd8bde12ea37ac28b0c751a2e23892d88d0f1a2c37a8686a9b711c425a46fb84021512342c82f105a215c42586850df64ba2a6cc41f2021535e0418242a9ab13d40e584bca9a71a5c0ab86c10f271e4c0c254d1a9a20c141808ad6a9a32b6c1818bb8a99f145c99654cd8f0a1a122a7c5270a9d532e0498b5ca993303417e8bce8a9f0dac2a7546b88be111c52a4dc59b8a51aaa63c0f7027d53160e084f0a88f511c67784d11a59530e18282f919213c8e0fb8f22a983146424d54bf83960bbaa5ec1131ef51e0607b87808957198c25553af909621523c0c1e10f0204fa42cc85926a24ebaa5dc4cd099e32d2a5cc66505fa1a22a5bc3b10c1552d62638c04a9670bfc17c8bb4a46748cc7fb8feb08063fbaa58c12b05e152be22c8a5aa95b0a3452754ab86aa1bb2098c58f026152a60e184baa94f070c3785433a866509aa24c0e9289152960f2834710b1208e41187ea9b8b371479082b71ea906260c481b10315528e0db81849a4334b45a784c31a41528653a82f714d1527e0d18362a93b5274a4f8a2905ee28aaa4fc2fd0606299aa4eca7d12e20bd451d549b99a20bdc63e5499a93225c461a82fd16015266a4c830305ee2c4aa4ccc9105ea2d3aa4bcb23060633425c4cb891a82332a87fd0f11f7a101487f532fa65e43c42088fbca1db43b41ee83d71e5943b679983d921d932fe666843b197d524e2618ce2a92305b4192547d899e28e2a35cdc51e71) (ReplayFast.packedGroup 6 0x10bc2188715178931b627684ef0e2a31b29a0c16d268157c627a81cd08613b0e747840d1d8557be1fc83fb1d415356a6a842e8d4f1a9c3558570abdb17fc40455eb955a115c68d47858e0606d40de86f90f0957a605c8434a88b012c6bd94450755579629585290a4a33f4670844f08a2346c9238aaca86353bc2db92778b2a10d2938c71b085212f277cd58b13a53bd62c986730ae13ba606492709dcb0a1455a4ed7807e02040504eab81820092680c52b0a52149468095bb19f93a5e1a393569c0717142b84db181023ae2405c52b0a4e14a42928d130762340a2b9c285014911862c2855708d214ac2928ca90ae63aac2c08ea7082e0ff46cb8e8f28523a5c6bd8815101e20343d3880b109236c47018ed708c2176c4158dcb007a4b0a76dc6e503464bdc2f5828706c53b5e063855728523a5c6d880a49d97104c7534eab8ae6160475384131d413a0601e95e49c37020401e80a29bd302040514d75881e3bba2b9c469195216042b9840f1ae915ce2078573005e386c206841107f237a270dc39d24ee35ea6f4c5570b023bbc6d58ec728523b5a6d8c19f0346372c92f8e809af7187c293852908cd32a66548d599d360f746ac4ca987b20f5c6b64c3f881e3b92234cca9187e37a429385291af63aac01c8411081a103c1fc8db11dea3be476585c528523b6c06b84690f921fec1ce857f1c353ae614280a29af730fc6f48d7b1d7236c4af494309d7335ec2c2852b0a5214949248ee907be04dc75c84d50096206c3a983aaa8633b6c77485290a4a04dc26a9431101a206aaf4c41508fa3bd2af3c81f1009578e03d8081101150c6293852901ae11a2654d5e31af530fe6548c3f1d9532a6a188eab07f6579a61fd5eb1b6250c47558041072614a42928081195257b477a84131df221c461f83b1076a029c08393272bd157b6a18848b1d5557aea188eab082a579e2458ef4995350c47558041072614a429280812bce067c0c68ef508263be42c494350b8a21c461f8107090a48f427893270bca1c4c65484b52bd327d401255e7a8623aac02080a6abcb0674961543187f23b2c208840d1b6250c477a55e387ba3ba2af0c3770511577ea70944b101157761b986710e45576e26894b8985b022461655d9840214faaebc011003a028aae7d5cf059e0ae482f54cb812a532aaeac50d040d574e3208bf6aba319dc25d55cfa07e0aec85d55cda6e60a82a08c57d282118d628584ff173d18c631a86310e4548ee91d8310ab9718ac3148722ab93078c1a78091030d39ce35283249cdf0d141bf46899ce639bc0ee466d8e7207cc1c087ed10ae198c344466b8cda19ac2b855c78cc6132434453b38a3214f258ac3b1162a074c21a44ab822a132425545a983d24eca2d0c5a10b524a62ae2c73b0dcd16fe18285beab873e4c15d8faaab8300741fb55bfa2b646c415c90d0ab7b12bc02b83c480d719bc25d406980d6000403455bb8e8a14f2adcc5990e4556de7bf85b6879f47dc1e78f8cab6b1d142a14ddd8936377424943c180aa0f02ad9c1ef06fd4ebe9d786beab6356bc5dd8bdf06822fe2ad7d5af188a0d1462b55af867a0d2c65b49259246249401254698aaa51a2ad6c67d0e45536e1e28055101136ce5db8db3178d0ea61a0872d07524b3a544c4bb011d22962e185e68fbb1a8c4528a8905061a8c4528a89156e114c3ee53cba4b221e492847dd956a06e628c820683670cac11887370bea1f7413481b303724f2a3eec7bb0f721f743f4831103624c42452c6a306ee228c4528289286f167c2d392989b7b08049f441038afe36f207ec103000a03f2106c20d00920866a1b8218a99f035c06a916ca4bf15d492f4c958baa3252238c67308e152f617e94bca96319cca6d4541840215027c7c02f1f1d4a8e2bc92a2a87f1a9ca1f54398d46533a345c6730d1550ce33d94b0a5130d5494453938a4e4e4a115c0d70455509e20b83fd1fdd42b6a13943328714096812840f215956a6ad495ab881e105c7f555a9a33210447fb55a784b242a229dc7310a7556961fe9190ab2f47cc8168405242127f6acb89fd11bd565eacb88d9099227d2acbc4cf0982234aabdd1ed2af542b61fe841720193f367e6825904a642b27e6cfcd049a3ec28f6d5a52b2d409681283ff082247b2812d01507f24092ad2c25b04a2095c7d455978c163ebc1268fca8c170964acb45918b22182a717c4c91a191936717864c97db113c2268becab471c5438d84bd2b43072c278558fab1e092412a8fcca85700eca15559587ae0f747ac4fd59faa5652acdd59b2b31567e10292acab3b19943415591ab2255caaa0d541199d566e85482531f59566686a8ff7049644caacbc25304b642aa780d5971e013f567ea90af04a63ee2acbc25304b23c92acad149205e092c8805593882e0ff48105591908e559aac7d0ad049e3ec29a4c58929d90a5614a857f00764d229e6c02f243d442e88b824d2215192e310864a962f187c3254aed965e2b7458c8b1715da4f34596406180920182ac6d58b13a6114c4ec558b889a113c50755898c024a4ca9b55878876336a780cf01049a3bfa585c2fb1615154e78585531e6d561602492709fab09347ea5583a08a04d48685271805a49c410f40a9885202a2845d08b026a4652ac0d23f029555fe12491d2aadf00dc78b4f3d8af2087a64ac5770299)))) (q (q (q (ReplayFast.packedGroup 6 0x19ac6828d1c88f3149429489f5276e2d0407886ff037606d437c828b01c231740128ca1007a0a7462f8c89069a0bd4ad5879288eb14a429289f5036a4d044048ca10e363c4437a8c5c8443185402283e082cf011430a83e107320fbc30a806b08c214a429283b1076627d423a8f110ae20fa440480b908f2115c2d98d1a808b0fbc30a806b08c214a42928393008a059c1d883b513ea11dc23a83a1004a3c441f580bd1011059e1c985290a4a11bc4fa847708ea0e8423e8f11178a10d41f58eaa808b18541e484690a5614a41ef80451ada3b3ca228eb2808b14a429283ef0c2a01ac23483df15564f4c61183c90a560114407879f1af63594758804b0756201440f84d5026e375424593f318da3b44650944b082a38f46d082311d02382c741857d005a0b2c11040458a5214941f7861508c201ac23483df15560f243aa881d09a6135433f8681008a18142c9859d086a346c0e980b908ae2a22022c5290a4a27d41ef83930d4e57c41d085290a4a27d41ef8393079214ac1f483eb0ae2059c02283ab1cc9059e294852513ea0e4c012816729f6347c682c64118bd337e386842e88f314a429288a7155a0ec423c8c3e87df0fbc295852513d627a42948cfd0c2a01ac23083a107be2ada1f7c61500d6118423483e10b2a0fba66bc5b51a190fbe292852b13d227ac353852919fa06d4538846f0922125c7a78c8509ee144c0788b9b1a1e0fbc9a08c9d18ba13a61468c5887df14ac29285131a1e27a44f586a70a5233f47a78b9b01e213dc5388c8508de06d406f84e907de0fd42b38cd7001e316415183252a7e327266bc52b0a4a27ac4f4852919fa17bc25c866f18b2190468643ef8a4a14ac4f489eb0d4e14a467e8f4f001a006c1f785710d16043a55bc46f29624e2425b87130cee072c2f7857107de13d230ac52b0a4a185466c8ab717c72f8c1e883dd1ab92f8e75983d31ad92ade2ca85250a56185466c8461156e0f0a30ac06b0c2a11bc5f14cc38f724d8261fcf11085e10d41f481d32ba215c25f1c5290a4a2f8a30ac5290a4a18545f1cce12bca165423083c5156f002c1d28ca89017072c0e98ef309e918560358aab0c2a1c6c38a842927f612e230acaab07760e5403584611016074c404861509ce1a9c00883a509211856555880b0966148c0ea872300d6074c40483e902420eec1ca925108c211a42928ab70c2a2cbc6408be30b6e33bc95b8747244a33cc3e382f919ad2f8e3a1873d19e233cc3208c508c2b1184090852303aa1c8c30a92492abe18647984615956e11842918615256e1d0c2f28ab88c2b11842db8615157330fc6ac4ab788c2149400889d31df223641d287430c2a284c61f953d1d35202e55583bb072a01ac230852509721c4c33986b710120fa42b889d315560eec23084b900d60fa433783950a4a16dc77a8451050a229a35bc1cd085613d2035c5250d6e149c03585291a2614ac6818aab10163b92555c4b7096a074c38d84348f0b149c292852b1a0617fca7746b799da1adc31ac5290a4e346455592b119864c9c31a8ab68d6f33b4958806b0dfe14ac29381b50df21adc25c92d9038614fc9f486f109ee1d2428d878519762e6459c8d071a12341418283470bae4d4c1be47858d6e01ac25c81c30de21d249f484b508c20ec494746b799da4ac4385871b0cde14f4984927f0de213dc0e282010d6e20245f146b780d61c2c37881c3096e0e54100853d09ee49fc98486770cde19cc67692b108c2149c9798b9f0b8a2f8c1d88b8f0f0a1adc55c4be38a56149c0dd81b50df232ec5cc8aa11672341c6848305068e50049c1837c973f57042b846b789a2029435b8d6d026a39c255cc45114691ade29384d10d6e3f545f1478588a22ae235bc30509a21e12035c5270a5257dc03586b719da346235bd5f7256214a4293806b198611a438281b515561d2468a9327173e0d1c66f86b72ac1337e294806b0a4e57dc55592b119862ade2948527264e2e7c1a387491a2a1bfc0da85d726ad2aae95885290a4e330c29e930924fe13dc5558b9f068e2adc3c687eb24cd2ade0dd940080d72adcafb806b076214ac2938cdf1a1233b639f93b299bf14ac55b95f700d60ec4293932717324ac465d834719be081455081bb0df2024c285938699bf14ac1d88527264e2e649588cbb0dfe06d429f854526ce13dc6828d090bae3a5a035c06b0a7e11f41f0406ba64e4ac42958527037606d40e181c5040a080425d806b0e161c6c29e93b3086a13dc6848cbb1a0e2ce45cc8aa1068e0c149ec940099af175c73b4ab7abee57e4230852b0a4e14a455b870d0e8a1d246768cdf19ae10d4947c3bb0b6d33b6230852b0a4e16dc2ca8435089e341255bd5f72bf24ac423085270a7a4c2493f86f1276613dc55b81c7171e57ec2ff8809086a114429186310732149c29488a3155612b41dd928f0e452e3e29381bb0df232bc6768b8f152a0d1c0499386abf714ac293845115412ade55b95fb19d12ade228844f156d57e60e286f10e9214ac29395f9089e335c05c95fb88ae2a52afcc52b0a4e341467480b908a22adaafbc5270a4a57dc772cce7089e11447728d24987f0f5c61f4ab58172114455a55f78a4a149c501852b1a0614a4689839908c2202ca75843501722ad422b85b31a4957d621784310e3657ce0e984bc941f283c22b88a6978b) (ReplayFast.packedGroup 6 0x122423a84b88d7b01142c186bc8703011431e8703036a1be41c046bd808a0bbc035873f08f219fc32e46b782420804aec814709024b6223cc06b08f2149c29485251a261d1468b447988f201ac388870d0e12011429385230a4a492c693447980d6149c3a287491a5611a42278cea87770eec18282fb161d0eee58f82fd18f10bbe03583bb0e7e0bbc23c86348b371b049a88d2088f301ac1dd874d0e7e1d243a282ef008a18b4386870b0972494496c81c303a614fc4048567008a122457a8b8f252656ac73b43bb8a4a0bbc293806b0e161c34022862d0a52344c1dd83b119ce113c30c8d2485df0114316806b0e1211e49f984f11e9607040e5853f008a194c317870b0a5214942388d1f1742317c650850b1caa0a341778c8888f301ac022856709ee1b54286848d0912145432884790d1611a425ec0450daa1c44384870b0a4612f492b8b8e897b14945448ab91722339459744798dfe06ec0da85290a4a347c5d08c5f1a3a0d34974886d0f2255740c3442d885e1adc40443bbabe610d2035c045168201ac1dd862d0c5210b4afa83b108f2202c25c4479808a156429186510f0a11e2216c045077618b4035852308f210a455543bb808a160c035842d0d7a0eec5a080450a46149425e846f09122aac1d8859a8d7b0e641cb839529a912f67888461187e1a9c2b883e91012076425e8722885b0eec0358b41008a149c292847f09122aac1d88ca919cd0eee0358b410a4e14941dd842d07623b92216c06b008a10b43168aaa885b149c5a0852507762814501806b09a63c4421a81d3085a011455595d10906185427344d38b060112216cb410a4a149c1dd8a03140a01ac0228221085a57d4217862d1e2110b65a083bb0442134c293852500d6011438185230df20ec4673842d0ca61944314868b18ca34a46938b4709a23aa4664836f0f0a1c8a216cb4107760884292852714062814788852507762d04293806b076210b2269cb410a4a149c1dd806b0e2a1c5c216c809156a339a1ddc06b077611bc63643bb80d62d0426981cd085a4e5c1dd44d387d201ac02286f50d7a1c4c38a862b0d4610d41d88bc5002215741d285ed09a52f161cb80450ae218542c584d28d7b01ac35e83b1086a11bcad146bd8a4601140358bc50dea0fa41cb8c230ae2162c35e4c23802215741d286bc978b18b427881cb039e49c4ae546bd80d60114291846f09e2072c0e792712b961af42c384e68d7b01ac21a83b10dea0fa41cb8b410a4a15c42cdcca913a501ae5a080450a4e14a42928d1313ee27d435e806b1a3e194c351865b1e224aec1f4857124ee14942948b4113ee27d4022806b1a3e196c32985271a261af43518f1125760fa42b8852303b23dfa035cb410a5214942cd8d1b0d621af42938d13008a115c55680b9178a31b4241806a978b2d0429285290d7a166c5e28d1b0bae1e5435889f513ee149c68980450a460fa42148b8f09ce34f42c595cb0ae12f1629285291a36115c55680b90bae1ac42938d13008a54dc21a83e90e2a2e3c2738eef0906142c7a58ba0971f161c2f247958a4a14a4302844f08ae338455683b32bd1166e35e8b410a4a14a42938d13008a1e545d089f713ea160ca1f8163171e1ac42cd865c971f1a9c2b883e909e51e5635e8b410a4a14a45e28795171e142c7434b8f82e21ac4141835e8f2b149429480451682149c68986b10bfe05c45c785830d7a27d44fb93f32642120c1f485710f2a139a35ecb410a4a14a42938d130a26145468f8ba10d7a2f161a78c008d7b01145a085250a52149c68985130a2a1af42ff8b8f1742347c24484f713ea18f437f81bb036a1be4360886d0f2250040c38aad0822105c1ff92471d4e3a3c2ca8614971f14a42928ba11a3e149c68985230c52572c62f927d06de0d341ae8d388d7b2d0429485250a4e344c28a8ba10a26347c02284f70c7a1bfc37c8d1b0bae115c35e8aad10de1fcc29485250502499c6624b418a7a2d042868ced0c692d065a080c70a7a13dc37892b124fe070c0e28bc5263a14346768b8e978b11445a0c53d008a149c23f84890a1a2aac98483b119522a5258ac62b0c5a3d2a544c0451bc6103c2448dca948b05b4357832093f307fc1c4418b85fe062a40fc4111b550e061c0881d9af21a0a275ca9708ae33ba25ec713095a1ada1ddc0b903b2074c2918723097a0e541dd842b0762149440e82210d4d12f625e84eb085d20764e98451114d1e4eab88ccc89cf1e4c40e44d38a461e4c269872309ce20766ba8ea089a734ec2078d3c80d7202426982210bfe53c40354793881a3b2a37ac605077610d230ac3970b0e380a23cd5cb0c5a18a40ea84b8844301142c3858b02cf134c035cec707f23a9a022c06b008a059c110804500d61c2c23c44d387fa103c74744798a1a4ed423ac1c30a7d11a6386870b162911862b08565077630fa1f7c50d0a7d0886022806b0a5614a4110850d0a7a14fc3a4820519fe115c54f42218442011403584610a1a33b4a86853d189614fc9a187490382071410283e90f8e4a4421a852907de114422b8ce313f24cc21f7c52915662abc52285d70a163bba110c04500d61c340b3c50d0a79011602283ef0c2a01ac23084690a5214940b38221072a0ec41da83b313ea1a9c24884970d6e13dc289851501e2347c5d0847507d20fac2b884790c76)) (q (ReplayFast.packedGroup 6 0x3f6232cc5650aba16da269c40f09a518d612d8fac89cf139c6f64607ab9e45bc15b908c8b3b105c20790108a47564c81783ff242513ae60a8c110bbe34c2274c5690ab617921c8c55f0aae16da148c21504e9088e18083410c820b4a10ccfcd228643c41259014841b38042ce839109d23a3401982231b9208647269455059e083210ccafd06e60adc27582191769088e70084e900663a341c8859d15fa0dc41b9939d1c9a13ac10c8523176908661078291051a088c48c821889d70dcc1ba8bb1051a2eca274c59d06e20dbc6ca80750266387c7268e3b0612361473f439189d613a4099420d86e60dc47138e950722380457e807500663a3406b820d1aad16762ce813309d637247008371176e0adca47459d9c020dc41b984e9273a2edc726852385563982274c37106de13a42758e7f1b0a3652275ce01011a0964a268db71d4913a6700825704923a946db8e3a89cf0ddca0644d38822103481944bd83d607bc51b4211842201bc3a8447988a62fea230c4611ae111d6298853307be01aa230c46108ea3bc442683fd1d8911d623a8ea308c211e44268ec503ae14b40e4853310e20f7c75b8ee1084612f424f8ed3090a377c0a281370eb912f629685310a6633f42298cfe88f311844268ec50c2e0ff4778447588c214bc29992a907f23b12238c44b17f511866d38e0907fe3b121f7c57d290a2c5a1dfc07f077700f4a3a43b38b02185c2f34381807600e481c42ef8b121f1a0dbc2f7051a199434c87270c8206dc4298682836f1f443ed81b684434b743ef41b58a12079c930417382c607ec28881a882d71964328857082cf0dd4303872280d716541df404582d60114035816702e614fc0e08483044105ce0b5850d02cf01140358489070101ae0b592b100d6011431e86ff0a56149c0dd81b50df214a41d98cfb19760e040b38d0902e61bc49f4870b1a0e13dc9588cbb0c7a4c9c23f925117324b641dd847882cf01ac02286df02ce4aa4177417383f62e641028aa109ee0d1c0498172870314ac035852702d64ac465d95d90a7a2ce43a283811a0d0ece0b583ef07660804237816b256201ac295852919722cdc28683811a0110b62888c4a876f143c29e43b387de0704286822189e21c2429e416b80d6011429585290a4a33f42698221173610b423083b9076e14ac29385251a0627ac4f486a70a5233f431e81bb036a1be42379251190a05ac59d83b30ca619442388c591a1e34340e580f7069a4f7c948885d09ee4d6a0b5c46f13d627a40b584f1091a05220b5c16b276e4b521d9c5250a5627a44f585710a5233f42938d0308de494464286a70c7a1bfc37c83b308ea34349ef885310aa1f4442594bd051612f40b684e9193912f64f589e90d4e13d427892f309ee144c1928d0f193a0cec360447588de148c33793b51a6e072c92585c909e90bbe177881f1d4d1186292852b00d63364654852500d614ac66c84d30a5233f42938d03008a11bc24492272492557c027936a885b14ac292806b085a2f8c66c442d8a4a01ac29584d313d627a42948cfd0a4e340c1f083a1156d0ece17e8cd685df105c2078d96844301ac29585270a4a340c28a822109a614ac292806b13d627a42948cfd0a4e340c1779249007e3d3c55b83b70d4d0bbe0228221091e14ac292806b0a4e340c0b184d313d627a42948cfd034e110c0fb93bf25f61a9c7a74221808a01ac29585270a4a340c58a816309a627ac4f4852919fa0bbc27382210abe0ecc0d5923703ee4bec9df43b38dc217b2177c04500d614ac29385251a062c540b184d30a56149403589eb13d2149c681804509ce57bc110855f252e3b0a110c6a70c2a13ca0b9cc6b0d8101ae0b980450b0e162c2ab806b0e160ecc234863508ea1c2411084e709ca4b647a7848d09790886110817380d61c2c1d9946d08d218d423a82ef0e1a149423081731df215c41f4880901723cc427541738b3a01ac38583b328da11d423084690c6a0bbc3868709036a14943a1874b08de3d3c53893b5085a4b640e583e925e615c410b8a13137a2364a9e8989064a493c0b9459d80d61c2c1d9946d08ea118431a82ef0e1a1c24292859d0e7a285c237857107d210b22cec06b0e160ecca36847508c211a431a82ef0e1a01142928ef90ae20fa49a188090daa02e47988cf2876714a4292863509a627d44fb847505de01ac1d9934307d215c43ca8d1b0e7a01ac31a85290a4a0ecc26982ef13ea27dc23a934307d215c43ca8d1b0e86197402243b389a614a431a852513ea27dc23a82ef00d61c343848045091211fc21683e90ae20ecc6548ce0876718d4035870d0a5214941d9843501721674af54381860a0e0231ac47500d61cfc3a48709008a14349a1853f07d207045c784f10906139a23cc3470b3511d6035870b008a149c23c86bd0dea1cfc31a86b708ea32a235bc74d0e161adc2348b2d060a32ba37ac5250a4e01ac23c86bd0a52344c38580450dea2d1c96c848702911bd629285270606319235ec6bd08f201ac29385250dea34a43a0838119911bd638284790f0a217c3f986bd0a4e06d429287170dea332238bc06b0a4e14943a58d250bb2301a382c4790f0a216c42186bd00d61c1429381b50df2149438b860f1a491c5e39e874b1a521c5c6644785808a18f438186f90d051c5e42f87f30deb502463244758906) (ReplayFast.packedGroup 6 0x12347c44897805e00ec799458f85fe0bcc18088cf130616ec4f044e18e261c24348422d8b1e08b20fdc4e103f614461ca83972a6d07eea8581fb13964e34270c27d0512225c61a843f136d128625084e083f714444e181fb176514460fd89bf0a220e541cb84471835144622f889683f730e447d851b187223ec28889bb09fe07ec3588395072e150c633870d138613a421785d7241626dc2119214987332bc3588c3909d230d463289b6995f1ac461c84e917670e541cb8bb32a15319621f843d112e318c4e14c3982e20e4c1cb94e5204930d61ca83971765306ea9b89b68c1b30d4632891284ff143c61c427d983609f45df89b704fe10f44e145e18c1a1782654c4cf098627bc61189e699430e5c1cc899d26822742644c5d9280531f6636809e98f315b42ad8393073219742484c6d83f20d5c9784c1b84ee306a632cc65143131ae011839300260e64087849298cb13f45064c3fa20e431415790d298730e5c1cc8d90986b30d42818509140930d648384fb1205061e0498186984719bca364c1b84f6306a60ec56d0ab64fac32e4c1b912e2efc4db844b138514462888bb098330e541cc8121096d305610095b497c71cfc2a04bc58cae54325dfc609072a0e5c0618436976f072c0e181a8976717fc2174bb182c64e425d0c42710f203a49224b9ba6aa43fa5ccc5870bd10ad6879919b05864232159c2b305961782159c2b320920ad481c42b385660b348644af995f213442658afe95f331442678af8971f2f6c0db8bce97070cbca014607ab9e181a5a3c5c10b861c8a416c34d10592c4e2bf8b1296830b1415e91d4967319c49f84b1f94ba4d7c6054ab58aae5172550caa1156a0be417a8c48962b0b0c4bb43ed817a0fb232ac64f0caa15c2589c03b289d2c3e634845514dd2adea1e8ae6956b2c041798b228c3b1d0430e4aa1986a2c4c17f8c7c9513090c11f85cf064129c60ce94f293f351f455e43ed87da20224bbc57f28ad24662248b3c907b02e4af646078c0e43ca3c2d1b70f0a3fe23d3c73f0a851e8609e94608edf0124a1646bb891a417a2e8d4cb14a5022604485d1048515862b085590b6d1ae630f941081fb024c07e460d85720b2c167905c8bc3178415b82c922d1178684282b120cd16f60e981c5021605122ddc6712665086e1a686410d8d083e196931a830f055419d818681331d1c4fc4073847e02f4aef406fa5a61972036c06d1dbe083c2098ee280db01bc6d1806d1d0a068c35c406f86de0dd410d8e3f00de383c019820f1dc6096403985bd0f4a1dbc04c80c706e201b474285bb0af21e8441e82890c1a2a842f045bd9c1e083c9518ee28437083c771837106ea512c2058ebe841f383c0368e8528b601b4742820f156e3b7a107cee70d7615f46db8e3f15fa083c1b88711038e0dcc27b85430b7a1e9c5e08bb712322ed427c8233044a2efc10d93ad0f3a4dbc72847a789ee3b9c35d857d00da3a140398ab51bb212546c58e2b01aa39422dec1c70e2213dc2a18db71c7e2a2410685890e32073c1ba8bb11836092c27c8da3183200fc27985c51b6217a2039c06d1d0a0dc41b780728b770dc41ba85bd0b7638fca258ebe8d770dc41b98a708d730dbc1b8806d06b23a12036ca89041a071c0e78327161e376403686bb0d7205f42448ede8d7712240d446b98d720dc41b78b6d16de0cac71a46b980da2c3c6ec82b3291a394211bd423170655345be406d961e37641b8837306ea3b9c1668e0f006e15f411b821f0f3a1e8c3d3883f0d763b8c35c925f188625dc61c8c1d1d9a38ac72880d50c420c2403646bb961e376477382cd1c1e00dc2be8237162a087c3d2877b151208341b8836f28a638fc1248bc70d763b7c23e8ecd24aa0d1c19d8c3a846f383c5878dd91dce0b341938a89041a1c6438886b10dd608dc23e8ecc962b2c3c6ec832706e2071c0e7836f284a368a587ca89041a122c1b88373273a39445878ee7056a0c9c38c8711038e073c1b78edf0dd61aec6218c4d06120cb471f8b751c3e06aa587ca89091e0832036c06d1c7d08de30f857d006e08da55acdb71c7e2a241068afd0496368c0ce8871014a0f2406395851ad52a262078ee31512516c5874a89961e383c55a8e51007615fc2078ee31d0a2a2458f8b1504aa0c24114847f1d992a267078ab51ca23a142078ee3161e00ec2bf839b06ea368c09993c91c7e0c241248a88963f106c76f4b0f9dce10445874b159b6e38fa587ce0f081e3b8c1cd8da302662c3c7428e9f1d023b7c2008ebe961f103c7718375279238fc55a8e510c420ae401d857f0492209c184879d0f4608a43d6883f1d9a01e475f85c52852519476f4ab986122eda55bc6e528412ad6715948d07360dc41b9939d092d2a86358835a9513121c1148ecc94e30b3c15c8dd9273a394250bc28d22a127d62989376854f4dcc15345e58ab217924c4c097270d217624d8f85092d216e25983c690ab15f46e8485383ee06a2426ce25169d1c1e3838b49087a2cea383c43b0e0d207e39681570a064e1a405c6a525811e561d895368f0b094c89a41b7866a06da3aec7471c851d460b194390a2e06a470d81aa8e9708fc04195108e8707ac9ca471789d24092382c4150826405237fc5c507ed1be62d185ab0ae11bd62b5855d0bd91af635e8feb07f23fba35ec41107fe464235bcfbd0492))) (q (q (ReplayFast.packedGroup 6 0x130448385190402151448984e9121619048fd422380f2123418b82230a8215b401182a307260e5c2a5868112c2454a2a5c56d00460a8c8b0879905ee26122a0c0130342008c942810e86fb435c89a824b1ff1088e00981a10046043c078832709ee07ec180873303ca0df43f687f10f9e1e4411181850dba13042a0854b14191b761cb8399260e06144d0934113e5150619384f70dba15042898907140a06160f2815703091dd628d88fe8d771a5c39686c08a970e5c1cc93410a2a0d721c0c56d0ab615a42b188d313e6280434b83a8862f01e42b680230ab615a42b1839707320e045d9854b05460a949a0831713fe234c59c86710d764e3c0ff83628d7712349f78520862f15b401182a5062e0a8c2ad839512061b8c246865d0d761dd45cd8c1b080a3fb41618f9c98370e541cb908f058646725cdc393072a463c16190868eeb0e4c1ca90e71f66107487c83951c0e19c41b9855b0ad24b2c2f346bb87260e5c1cc849f0d761dd41c9839707320b0c7cf9089080a424a481c393072e0e644818b9b093e483c815840523e12e6e1c98395072e480480e840523c9240e1c98395072e240c5cd82c5233a3fb4202918e97370e4c1ca839721ce43d42028fb292070e4c1cb8399093e1aec16287758eea43aa35dc393072e0e648d18ff1080a464a2a5c079072a0e642a5890308ca12343cc82c50d751e661ca839922f6127c8ba454b97660e0403c856d0ab615a41c98563072e27fc4698799091a152c372923317360b148bc8fe7080a45ba2a5c079176627fc2b485630702156c2b688d30f3212342b483b30a96306c7ee82c51f55306e47f80971251152e2a58fe68f331e646de89f68f334bf429a86e30f312ece28f89c38ab615a41c983970bda4092481c39507322c5423282c30d77455424f915888cb0e541cc90c1093e42f21c0c07909ee15b4011855b0ad2158c09789b725fa18f4371865d0d76130c23293eb0a2a281450c8697075207ec1a8892f0bda0a942ef838088cb131c261812f136e240c23289c3162b0e541cc9063093e41824e1c39702722582481c12f136e4bf42b686e30c7a13dc011839707320a949a089c301ee240c48989070d2e0ea44df49c387320e5c2b68023054a4d0409789b725fa156c371865d0c7a0c9c27b89c3120e281450c89d503c2534c581c5af0e5228424e1c12f136e4bf42b6855b0dc6197431e89c3139716d44f249c3864e26fc96782ff29cd26fe95881fa936f008c00989b68d7701e419384f70ada008c1cb83990d760a8c15283730ce22ce49a08317140227cc34b83a903f60d4447f80f703c2534c394872b13f627dc29692ca8d7701e41c989bf2176454c8b782c30d7526fe03c89bf11fe06842088fdd1f2e0b0c7d549bf825e008c009839502e203dc0879061079a246e2da89ce8a97105c1c0d15f2302431c161848d20c901e603c83810342152c48d49698dca0eca4b0cfdd080a455a48dc0230026043c60c89648a9715b4011854b0546258426284bf12e225b433893ee9043477c1ca83992032246c87b4701904214a424f84a70e01152e2a58961aab2258248dc0910529152e2328395072e0f344e1917088cb0e4c1ca839922da127c8b5438180f24bf2081c091270d01e62b680230ab61b8c246865d07020a8c152831307320e5c9a08969060e308c4b283950a96127c23280790206433c820813902922302081cc2312ca127c1ca891b1fda3e7409c81029237308c4b28395123623042638961052a16bc12582590bd6451248dd38f03fa07d4446809311e501e61c98395072e463c80590e7227a477484381390066092c07f8b0300f1152e1cc83930a9644fc80790eb0496246a2a5c39707320f5c2a587759f6e101487d454b92c216bc2ad856907320a542a58fd30bce0934814454b8ab615a41cc8961052a16bc12582590bce451a1c0c393073226fc4e5849f070242ec7f0905f22a600cca678c170eea1de440687a308d6152c6b44381937e272c1c083cd162a25dc81c4b15893e0e5c06b8b151f56101485f4b15879a15fc1ce92ff0fee04e43a99275221d272e1c98395072e45c48b589c3880a3f8a4dfc393072a0e648b690c122e6418c8ac83cd162926ee12c90de936f0684087499d8ce20bb24c1c161063923361c488cc9287286427f8a0491f749b48ca48978dbe17b23ccc397073214849a0836084d7565c13591e9081240422c7d15b057246c226dc27d048509ae200841b2041011e1c98395079655644b0804704d60e4c2c79194808f5564023896121a2163c135d55904fa07ec14182810f32226a0dac19d013d011eaac8047050a226c61a843f1399011eaac89dd008e2efc13c89cd0896226a023d55913ba225c26d81b512c22c4c2bf89430bea1e6444d82812a0607ec467833d03d60bfc1bc87e90f7251c4024804704d51e66aac89dd018e0a2422f92b113a906d62b68023054606d41cb83f922ed06d64b082ab056e41cc4b082b9055646c44c18961051a267465082b705620ae4155856d0afe156c1ca8397073212341ce8f450ffe1db447d89e50cba1a5c61189cf036a042460e88cf13aa13ec3cc41b58046004c47e810f036a30544ea48fb8ada008c15180132512043c097946089b73ccc7ae83971f020e647c3955912c215b401182c3058a0aac78e8f8d1ea20a941838ca109b6) (ReplayFast.packedGroup 6 0x306461188db09962382038c07113860e4c1cb86e5204901c60388465140101c603c817511fe01c414586b113fe15b42ad8393072e259432e834d0c8248c48e18405239d119603c8519084b5564a8f407982ea23fc03884f700f207ec2128a010a3202aa212c28b0ada156c2b48563068e259421289852616234c07b92cf27061b72212c72d068e0e5c1cc828d05e62684a5293410fe21fac4f9879110961a5c0c282bb0d8101e633f83770e8e01e4500842508ca07041c444258e5227ec212828688cb05d447f867f06ee01e4500827d129201c414584f7003e15a44948243069e0c748f69507134101e628c891313ed01c62a0807100f223fc0bac51b015727dc380843b13cd01e603c807102ea02ac25384db0a961544261856d0ab6119427488e088cb136c03c807102ea02ac2538465118225e408481f5013206940fd8161065e2572232c56d00461194151875d03f60d04472810903ea4e3a232c46509460b2c24687988aa315b42ad85690ac628644b6834b125d152e2b6855b0cfe132426088db09d3042418b44db80f201c40ba80ab0a3e129e48384c10986243c45c809903f623cc19e88ec83070e541cb8399030505d628d851902ea22e426484c7121e0e3e2da88fc8307483424f91fe80e301c40c184a680e30e3c038417587260e5c37d871680e301c425384c5098201e42b6855b0ad2158c05584db02ea0d2449744db8ada156c2b48563012e24ba253c0710a82129caac951c894f129c28c8a00894f0e4c1cb86b1094e22846318716894f136c212cc35087e279a038c54100f20e5c038842513fe1d1428c850d140227cc25384e913ce0f949928fff13f6024c63188a089d34c2461a88a109b7115c4fd44a7869a2592251cb1505921192212c18300e20e3e03c851912164b140fd418380f202ae2a581830f1901c62a084f7072e0e64055807113ee27cc0f393410a262684500869910c21cac19d8c5d0fb603c443292fd0c7a1b02038c0ab00f20e541cc84a3097e01c43c68175071e127c7d982cb059240742468f9c871f3edc16582c9205612347cf4175803e15a41c9839902ea127c7db900f052a0d0c124827d04863f4a0bac01f0ad20e4c1ca900b1f660a54124834309b63f3a038c4bf07260e541cb839909d205e4038838f084a05d4252d1e7093e4772212c395072e0e6487a849f21f50e3e1cb8399071e127c87d909305961234907438f872a0e5c87a908f05961234900407182f212fc1c9839500e2127c1c7848d2082421c12a857f28560af4836438f893e0e4c1ca840521ce4794165825500661ae2038c4bf07260e541cc8797091a01c490290f723be0b2c0bac255052901c60ba81e70a521294253864d0e560d341a7840500e20e4c1cc90eb1d2647c401986b310aa50443ce8551100210941c7464d87260e6420290eb23e20b2c019857d0c9a21523cbc17907260e64844904304aa0a5415e907089d3152c0c1c40507260e541cc818289470e4c1ca8397073228149a08513134e286419d854b0f1a10140c1d1bd093e46e2055c54100f213dc1ca839702ae23340c18a1513ee27ac5df894d06da1e5c04c81fb03ca13a461a8a110e6e0dfc25180ab08611e5e46d84c70b6a27520c1c8cd0a82060c4f38701872a0e5c380953711411c0622f8c3513f5060e03c8541119a246c25f88ad03061c04aac89cc8e032efc288888908be30d44a8418383061c0419f89630f2e02e44464797872a0e5c2184701897e13dc1c98395072e1c04055843107c227323c6c39507323ff424f90008e031ce41b381e702ae0dfc251c527072a0e643f887e9037e1c0425191c68307079c27b80ad1206060c4f8845f186a28820c1c4bf0e720d9c0f381570a4e13dc1c983990cae125c0788961067e20843cb878d0126060a410c393072a0e6425184a710412586a1795b2915b27bc28884551159240e1b393931205246e1ca839703f6244c26184bf123623844f781ff19be0e2248dc0990b6a233a489c1fb0ada156c2b4856313fe026446984cd12350a1e4fd82871141242e1a3833f12f1240e3f89266919b13640b8854100f2008c1c980130732148421d8a1513ee195c24b88cd03f6026408748cd87ca152c274c56d0ab615a42b184e88a970e541cb8399238a127c8e545418a82308c1ca8399096e074c1cb946d0e3610dc4f781c30e1610ec3788a148a8301e41ca83990a8e308c60c946d0e1612dc0e188cd03a60e5c38d843703961c4c27a856d0046242c26788d711a2150445c81a5091a0a8c48188c08a8330642678395073212dc0e9839728da1c6c21b88d103961c4c27a88d70cbe04442a082e50fa21fa43eb81e702ae4a7c2a588be921701e4448946d0cbe0e541cc85471846306438584b703862334088854105ca1f443f487d703a60e5c38d843703961c4c27a88db140a27ac485890703c2055c2a5929f1299242e2b68023072e069424682a312da240e1f2917922c60b2c85f4891a8da1c2c1ca8399294e12da2a5cd3504f915061ca8399096e070ca36870b1832308c2a388c51326133c4c585452612263c22b889089d30d0c497407987260e6403c8c23183226dc27486e3092d13a62b6855b062f0e4c1cc865d092d088e338869080f315b42ad83170cfe01e497e86e30cb901e618b807900460e4c0098397091a0684087822311fe)) (q (ReplayFast.packedGroup 6 0x3c448a850b003e1e44436855b0506253a2b4c547127a158e10b899d127624e417a828d01ee416a2a8c54b0d6215422adc7291911154604c854702e20d822a5c9530c8224e22a3c217042a151c18e831f03821c241c445479272085c10a807906a624544ab88ef042e0854abc86f50bbe025cacc8fe505563ef2250c16d0941150630182748a571b1c37986c48a37133c34245118026013c04e938089db1cc49b844e98c12545a26dc57f07b25612253c0130b4112960cf84a381024cfa07dc03901ae03ec1ce43cb87960f5c1ee83d11ee9128610b82150d5e0c92232c1e503c62252222c5090d85109622b843d14610ea686891af049a44ba1cccb871ec10e5e7808552872b1c5437543938ce20bc21c7c0ad267a57221c0c3511c850d9e0ff874106a60e2218bd1a71fe90c4638986ea850f055c2808343131106c60d8923a84fb3fec2008ffe83f707acab941838e7e4af2055c849162d01e61a8898280e3449c15c914c808f19041be402383da542200fc33b2609004e02380230726004c1cc801f00f2306424980f1021e007c03c8c2318f201e460c8c23072a0e642a3801f0ada008c1c982a309224a2431e8071014331b457a407181420e541cc8079096e070c00f946d0e16150c60c871b072e074c21b80710e2613b4088865f1846151c05588e1132628244b889ad03da056414682e50fae1f4c94f87cd12aa3c6c194827c815702841ca839900f212dc0e1801f28da1c2c2a18c190e360e5c0e9843700e214ac38984ed0222197c2a384cf0e62231446b88c111920dac34e828d1ef61f4c3ea87cd106a3c6c2fc832904fa22fa050c395073201e425b81c3003e51b438585430222306461185470ada008c2ad85690726158c00988db142a262c17e8491092618f4078881101422864087896d2512269c1468f7b0fa61f3478d8331125d028600f8399072601e461184910ada156c358865c80f307ec00f80790306305405085b1142102860fd801f00f2060c60a8311143225b41b380a1120e02ac294856d00460e5c1cc84650e520a1c9a084ed134e0a94349930b131619a441c428783f6007c03c8183182a0c4450c872908ca0284483896d069a0e641c984910c7a0d9c05585290c1a28140ab869725b621b443287e709421e6a0fdc535084a02ac25f80a1071e01e41438327094602640fd833f062225e2143c0ab097e007c1c98399050e0c4424884930c7a03c418b89e5050e007c1cc8393092218f424980f1062e0c441c085af14410e0622f8447116a14444f8431789fa079c39594d28623007c5e24287814201e400f8311050e1ce439581fb0132195ca8283608623007ca8642878cae02ac25f8079003e0e4c1cc849306220a1c28489ca862302ac25f955913a10a1e078863d072e0e649a0939109da1d7c0a78693261638c43c587910fb621b4360897913624e944cb40ab814201e400f8393072e0e6447f8491092618f40788965015627dc0f381830cae2804284872b069a534c4f9934113421d7c62e930b051a26120c1c079084a02ae1cc801f072612442b6855b040256d49b3865c814301e400f8393073204242494079803e01e405089f70156147494a8c788157007c63540a1803e31ac00f80a10306147463c40a1803e2ec42b6855b0ad20e4c2b18399252a236c50284910142131c31e865704fa07ec4ea8a19129a07e434b827f064e0d4449789a70462056418887db10ca2c0c5028a190d2e250c36040a1803e2ec41c9839909224fac31e865711b628144b68a190d2e250c1d44079815601e414385b501410a1e00f83990726124431e856d0ab615a42b188d3099e27fc6358657176228044b289f309f61cac34b838104fa07ec4a481f904fe0c9c1a886c1125226844328231278d02ae2b6855b0ad2158c25f84cd11a501e64e784c3119d007e03c801f2ab230d4a8c407980f255640558287097e277422f889b072a0e5c223953713990a1e00f8a11003e556422789d48307236c2648a148143130426188e080e327ac65488d0803f01c40c18c63003e004c05041838306556422240a18a3602820c1c51b00e2007c0098227014105d61a3881e80f30e541cc84b7038651b438583930de20f8403c8c19184605d446740ab862e27dc05581fb072a0e5c0c180c7050e54dc22389e68307060c038801f0026027a18bc0ab137d060e038819b034602ac0fd818304ff1d1c1c440ab80e202ac13f819f062e13dc28a92fd12ca18f41c043178a3e09fea728070830715b42ad819f0a3e0c5a055c0ab12ca36f4038808d09ee27fc39983010306147413f88ff2a8a27ca0c1c9ff00e2023427b8a010eea0d0432083010e660e5c1cc81e5270a166c0a781570d2613d44f9407180e2060c2ad85690bd201c430b818289470c9c1a3809903f50d9e1b3836d04fa2532232c5f30bea27ac5df894c83070e4c1ca839903061194252840b094e403a0c1c3950732128c0c184052052127c80d44a7893e402a252c393072a0e5c1cc84a488cb1074201846489470e4c1ca839923de127c8f14465872a0e5c1cc9017093e407a0bac9d5099e2782038c39500e251b438d8397073212dc0e984371832308c23284a302ea129c50a84531439129e26789eb087a2842251c89100e111961c983970c2e40920bac8db0876234203ccc2300f213342688a1480f3) (q (ReplayFast.packedGroup 6 0x1e063c0844583020b7438b872d042e085418e81c1063e1c24349816109420a4400e8011013e1c048f687eb10961b0c27b8543088a1e3648084fb120911163618445071f140c50142dd842e085418e814f02c21afc25082910e2e060403c801f06da007400889b912fa23e429385030f1a225404f846501220e3c7e082dd1fbd1e363c687808f2f0a144e0478d842e085418e81612af11e0614881810aba15ac10a88252af50a4638b818100f2085c10a8345069e0a444c188f88e2f060403c8217042a272438b832b068626bc4c189108e2f060400f80791392085c10a8781046226bc250831d0d7e0584505814f132a244429381e512ea0bcc38b87f106f11e0603c89c9042e08548869125225a0b5c4ca86dd2606288c18288e28eeb520c1bc472b92f61b744d54717803e0db410b821505e64544889912d05ba09940df42e185c206fa380c72d2b66499c441432f85f20bec46f4181922e01e44908937065e1c5c47492670fd6212c10b922b0e0218f44ce8181123a24ac39584a1123d1c5e38b891f00f224dc1978921042e245c380872b133a2472395c2f3142d1c5e10b821513050cbe4908217042a0cbc1a3831d02c223a2380c56f042e1574a7c46f3a82a26f40f688ca865f0cbc49042298cc61e6a001c627000608a236ec21713391afe10b8215063e0c7438994be80f30a0403c4335922e24cc0db891e80f3007c10b855d0ad6085436286bf066a0a0c4c686dd00f225ec2f3891d0bb20ce4118913a8dbb1afc19a86c5050623d42ae801d0ad6085400885e7013e24741a7957a866b0a0c19a86dd12dd0cd6141856f042e00842ae801d0ad60854008922b0cba1d1c04c8e430712043c0e0831d0bce027c19a957b29420bd445d46dda58a222c22f896a8d8f08c449946bf8d7e15bc10b855d0cba48ac4ba46c5842e0bb417586c18e16070c1c446bf842e008410a80110e8e02647218389133a238c4ba8911021e07044ca80f7063a0bd419a90688d7723dc04888928d731bd4abd46b383fe4bc2342c6850d66247c1a488f68d670cc419988e88d0b245c4ad833711e10cd619a891712b60ce44ba43358d0a0cd41a5891e8d0b24dc19889ae8c9b0cac44242df86160b7416f88368c1b39cc1ac4603934a1284501432d912a224c1968882893b559c423849c8bf3085c10a91e0865f0cbc48f45a18b42242450f881f140d168639b85a11222282c0ab93868b431764474881f1255166e2cd88e9065a247a2cdc32b068623da2b4c215072d12ae0f79572852324844e483391331007e00f827b04f20a442558547887a115c44e44ab91520e9e21f89ec8523030c3048290803f007cabc84ab0a8d007e00f83a7051212ac4a5894f087a567c4a244ab874e114c4a743a78956166c1d3894b08aa15a21d3c3a70dea1b949d0459b802624542b7855d0ad6159410a80110b36252c2d983a5204a08645cf850d09a5166e48a821508aa113421d88871282251492392af076222f44a384c31fa915a61428886874f15a41d3801f291115b614285e88ad30a141d3855d0ad617a22b1d5792af5152e142809e874f152c1d38215122a575cabd454b8a960a144a7454b874e245410a957b2af2114c2a3d327129512ae14295d6874f245400f893f067a24e20c0c5030d75007e48a89390ac60e9c49d854b117a12ac4a982fd0302007c2a3893d051a06dca5e89570fa60d5c3e688ef01ee3c6a2b1c3a71276152c45e84ab12a60bf40c08547127a085c50b893889570e9c49d8181042e007400887470502221c2558e4311de027c2a8c0911f823fa416b8fde89570e9c49d854b117a12ac17a893889570a0414183a71276151c49e821712720a342a890b6874f152c45e821724b2251c08a81810a8e24f401082150022267417682eb12a6197c38d81d309920e9c4ab8c6d11de043c49c891502aa03dc181903b0f02092c82843a792a6060400f8547127a1a643938283129e0e9c2b18914874f152c45e85290a8e24f41b4886b10ca20643cd84ab0be60e9c21a89448a97085c2a593031275152e2a589388ac71ca42ec86be8a97152c04c8547127a0a3400f8217003a15ac10a8011122a0a0c140894f0aa243248538c3d218e1764129895718fa3eaa2a8c94f122a007c10b855d003a15ac10a80110aa20b0c2b485630bce30f4636912b013e092c7f34569922a085c00e8215049a176412c904f12ae3f1c636933e8ac7085c00e821520ca44a41258c2f1fc9154610b856b042a45848918c3d049a457a2a5c181003e151c49e856f042e08544a98939051a0bdc8b09151224642dc964915f049a24520c0c547127a060449c401f9272007c2a3893d03030cc448a401f9272007c4ab864112a6151c49e82170aba15ac4ce893b051a2454141894f0bce17648af82c5218d007e00f8c6d11dd007e49c8181117a007c4a981710042004418180f7021e06e610b905b057240ea0c0c01f12a605c42a3893d042e007410a801112724c0c49d891505ee0a3485b912304963f74140809e803f085c49c801f059e0aec16390b6803f151c49e8171004200442a5801f12ae06e44a5891503ce24e42a3893d02aa085c10a85bb27e224ec32f866f051a251c08c855122460b9485b87d7049606022a8c217058a430c2da84bf1281152e45e810f0ac5007e2a3893d0a96154445e81e10ad2) (ReplayFast.packedGroup 6 0x1321dbc50329a50cbe17b897e86535624af4418b83d6062a18ec30523d50b760f0887a85230304aa3420f8e66537a057c01f12b608c448b4079803e0a441978231063a083c0578079042a14741948285114e575c16e4329876e007c148832f04620854107831d015e01e419495d705063f2c44a8415279e44e428b88a2876f007c148832f0462085410780c72bae3f2c0648f3e865f0c740578079050a1474496845511090ca6142831d865224c418e845312590ca6107832f042a007c1488231227215742b585e9082644ea148c217042a01e42fe8291112602bc28e82d788aa2692148c0af042e085403c85fd050a1474194420f815e085c10a80790bfa0a4428e820f05ae0cac142832885af0edc14880af00f2147414282d6876f0a04148420f815e01e428e892d041e0a421c7c28512610cbe03c851f015d0cb605c8808865326a422989a4861725bc229896a85af270422989bc85230a4416b83290656245a16bc30b05ae0c7422a89bc863b01e428e80ae86170b5c148864d11290a4610b821500f217f416b829113310b5e14180af00f231b42a5429192b60cf448f4181aad20cbc4c840af85220604057855d0ad60854474957905ad0a460c080af1106085c10a80790bfa23dc00f801d002223a404f82310639099e010801117c6043a057c291042e085403c85fd003e00740088267015e22141968893013e08c404b8fca815f099c0578217042a01e42fe838f1242166c0f28217042a01e42fe891f02aa15742b582850bd224c41858737262224ac3f8869d0a021f9c27183ff270d0e3e03c957904ce085c10a85fd0aba15ac29589990b360b5e2b6957a84cf0ddc1408291042e085403c85fd003e007400888851126027c1334291815e4b140c080c7015e01e400e80110522027c28c955085230a440c080c700f202bc39f801d00220e3c04f83b70a4a0b5c48e892b0226143c2ad43b780f2085c10a85fd12f6154448f42d785220edc0aa838f003e06040f180ad018e0db410b801d0022027c48e80931fbe3f046c982d70ee90ede063801d0022027c292438f852206040f180c7015e085c10a80790bfa007c00e801124b2027c1db8445071e14a471c899f0462249a222c0790e7e1114292892b124e143c08a855ba4f222ea292c1e3003e02b410a809123da4f02222c0790e7e085c10a85fd1346267c287811524f2231a1dbc0790e7e085c10a85fd02aa0edc4d1438f803e02b41b682170ec206fc3f487bf2b661bdc3998269133a1b1c4d5430b8e7e4da2148c0c705210b7e4e286dd12f90a4610b821500f217f44cc801f003a004404f892104cf08c41484229a606232a057c0af0303085c10a80790bfa1a12057c181125a02bc107c28508a624c2057c181125a23a40f38217042a01e42fe891f02aa02bc00e8011110a027c0d9820f0452024c7ef4229803e099c44280ad0a4a0db41858229123a0b7c39c8283124108a6292801f06da085c92c89270506248439c93c50dba1fa41148932841f004400e809f110a23a40498fc0830302bc10b821500f217f400f8231134a060410784551125083e14282150aba15acabc84448303085c10a80790bfa007c11888f706860e3c4cc40af815e0604140828303672214496845f126102be0c0892d0366060410b821500f217f400f855b018e0a1449088e91262166c2fa820f224a42ac3f487b904d202bc89684591e7e0aaca99455b842e085403c85fd003e248447488850b36055405693c525de1fa22a5c01f04c60a220d9c181042e085403c85fd123d060610b821500f217f40c089a50a9626640d9828508a626a22a5c217042a01e42fe838f8502224c22f8283135106061c781812af214ae10a8337050a15742b584458bd255ea1c7c217042a01e42fe8685042a42ac10b9125225a0aac4784181803a004404f81b30522060218ec21505bb02547e54291842e085419b91251f96024444a86c5111e0a3444541b38022007404f8217042a01e42fe859b1f96025c0c0c90508aa220a03cc0790522060410a95790d7106c64de8895089226d203cc01f030201e41188291042a1bd40d8913a80f301e416e871709fe14144d1842d134901e638b81810bbe060416e81b300f20a4410b82150dea55ec871916723ae067c84182b712b506ce03c82910302007c10a823122720e3c10a8291003e060411890ab042e44940b8871723da17740cf905301aa0adc6c541b18302177c38b407985ba0a4438b818100f2007c00e821500220c7447c88f704621a640d989090362152c8f641b18d321cb45c181b126ad0c7616e82910e2e060403c801f0a562664118815527ce1f8c3f087db0f221ef443295c90ab622544e08445063914ae0c082150a5655e48f6452b8302007c38b92670fd21fac3ed93e710960b741488217003a0044295863d0ac6027c35d923112b5158e14881810aba15ac10a82850bce158a222c29103020854008883d25861ae21c7c6f522750c7605989b485bb0a4438b8181042e0854250831d0d7e058416e838f130e23d40f28503103e182c080438f888a085c10a831f0e120c740b084a10e2e168427b92bd0f1a14241c745a1842e085418e81610f02023422282dd0e2e1cb40a7831f0d26128414893870f320a142d047998e5a4d5c36181f303d621bc48288b70fe636f41bd82fb1219)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eac48e8221803e098c03c809105120d4447a4159808e01e400f8217042a088418082f7060608a41c282e304ca190416282af058e429c81c8231036a153c0ac8fab012223d2132c22105ee0c0c180822905c601e41c28623003e157400e856b042a004419a82310a9e158c4bd826506a6027c2f384e10aa5153e10b821505da4c0c175871329ea231a270c62304420cd4181830105ee08a403c801f042e15ac171823109c20ecc1a9897b2606231a270c22105ee0c0c1718623066a011c10b80c9076e43241269180876f188c15682ab209206d47df4335842e085489582ab21690b8e10b891d260622ea110c2170aba15ac1108335059e06e40da85e905c506d603c801d002206d219ac22100f2085c00e8011216e0aec0dc8335036a3eb219ac04701923ca2171c2b922be105c7ee42218c460884023801f04c6085c8b090d7056e41e4144821700420044171810f260601e41938931123a23a4397828d03c6247c42d83b706a624da171c67f00f2085c1ab8335126e496498182eb1176249c3348727022207a426494cc8443188c03c8217003a0854008822122c2435c1be82b7013e067483c4221803e188c03c82630512018411883850aba00742b580110c8204ec0ac809f1f5a156c35d83530bcd056603c838106ae26ba09dc62300c201e410b801d0022092c15c82cf1fba06d40dc4061842e085489190a9057244d2023c079064e007c1b68217042a22a42fa813b11561cbc03088a30a4e011c44782ed05d6197c38981cb064a224c34e8159110a4f949a7404780c2228c454813b11561cbc00f85f50c4601e41938263003a085400882f70cca153c4498289110a0d441a9809f008e22c2030c13b115612844498623042e018444082210606223c92c889f099256fa030c623003e085c10a812f2606223c17b828d22c2448c88790b70c8608c40308f4c827722a431186dd111e04ec2508893044216d444c84e125a20524171850d08a6229a171c0190aca13c42378485078a0f2a110c28d003e085c10a888105ea448c11888848277228c09d822084cb007c1318381051104ee29386dd111e188c03c8327003e0db410b821509c217e4449828d275205643ef87e30faa4d1444082f502260b8c7a6912322b6099409d81be8443228c36e888f1152188c3a2885509c2088242ac8830c4600840088881021e03dc0dc9078844301e4193801f042e085409792d102920c940788893051a08847a69123221e42dc118857d00c11d1645186dd111e007c2fa862300f20c9c10b821505ea0bcc4408895070a13849688691064a197c1b0889317c6153c39a88a6866b01e41ab835106691c0642a89308d0f058c6ee43c38a060f0a311c623003e098c14492b10e01188e2d8863d016601e42b78217003215742b282152592197436686d70c461a1c380ca0f08aa114c45446878bfe16cc141870124b21d14343889508b626ca343c079064e1ce49e287ed10ae1a1c4ef898106025672343c1f308b622ac9dd84cb0d0d1d162b7855d0ad6159410a88a71426274c49789bd03de0c0434383dd07311c0629983c5086a074c0ec82eb2b59188e371851d26ce081c0e0860c8a8f1d1440483a7838a1bc20d8c3f7101102ce05986230a8e0e9c38082830361219610b904920ce0aac83c4701887e4ac44da46238166151c1d3870101664d6431147018166085410b837700f20d8c1ac8e7303824d9c311c43f08aa27a20c3c1e30a16061a059c0b30a8e0a0c45440b38166225443288b1113a151c454862303e64d644534623910a22543968623112612842fc88a311161a4c232c46509ee13ec63388a688cb22543968079064e0dfc3f5884b25d216c445540b3912a2194458889d00f20c9c00f888308ca22141af84a10e02228c3f4850302ea02cc0804865913a33b421d88a68c4701e4193801f0462188c1bf486188de12da42dc91f094224aa42cc28306b119a62b7855d0ad615943318669126a1b7448e4335926e0cd448e40b38f72094c0594855846226a2423c0571e69088611093a8907b439415d90b89073030401248378e5a177c1a28858885311bc9da851329ed0f0e0ab927310465292177c5c50b1216541ef83a5001600341e183c507ee10a43eb86a724ae1c8c2db873b05dd20d62c2803f104b0f7c1d24821896a3e0c33982a28d574a5c95486ab010200fc7c880a3254e145442984851e9515b6040803f014616242e2856c8003000400380fe88db035c236481f9f160f648fa407d80fa543a400c50d0a86070c9da46558b2e56e2009c0130ca91be600986f882d7004c0b546a780261a9a3ebc0131de91f1600987c48fa7004c9c047cd802650da335c0130cd51e6600993468f1b004cac04781802653aa3bac0131e211d860098f3a8e2f004c9ff46f780264fb2363c013276d1b1600992868d7f004c97346b980264dd22fdc0130bf51a1600992b68c9b004c94c460b802649022fec013247d17be00985ee804b004c0124571802615c21d1c3a312e11776ae18fbe8b43004c92585cf02d5166e2b7855d0ad615944fe4229842e08a44be456380f225ec4c683530ac513f627e8e568ac717644ca455b842a566a2a8c67f27e90ace19382b28a571a8c4334525a40e01e2287c59910b5138e08e925c897b07cc25e43ed8c020fb2222c01304c6007c986404d8a4e) (ReplayFast.packedGroup 6 0x121475e849f19fa10f468d41b5842606d20f9c40d1d21077e0eb852d039214cc0788137028a1c1a0ddc5890bd106e6299852f03760fc430b81b883770fec0dd85c50abe159c2988533082a10346ce8e91007e077c75783c7002a3ae20efc2850a6214bc2fb949508f63af424f8ec08167012c05941bb836a06e620983fb1d9106d629785332552104c20a8dac83670dc4296873f0d4a19520d8d0350496453a0acc5352aa5053e0a781590b5e06c459f84c1166d06c6261829682b333542618b28829f33f466c8b3b0b5e38ba081c199247102ce24f813701ae135440d8753101a0e32057c0e114e1027e4108125096d01c62fa9560808f011c4458071008e02cc00f836d00f2085c00e8215002202b448b89750206257c1a98357015e256c478809f02aa078c04881591f8e36240df8fc902220b641758958820701e400e856b06ee040c39b87330e7225bc4b8896b0bfe14741ac854709420fda081c377122e01e41938217042a56cc3f88791036223c41ac8091094239cc4b3814f038238b4081896b09ee1e9a0d8c51d08aa25aa0acc01f046201e419387bf0fc604ee13486fd269d01c60388047111501c635895d700e204ec2a586f500f2157400e856b002216cc1d2902507ee12847a9835e82771ac437a8079064e007c10a8455125a06c44de85df1fb207bc89882310c0501c6141845712de011e023821700e20a0c09d85b102b208a418088df260626420acc2d505ee153a09dc30305ea0bfc16f4071808e0a0c023807100f20c9c00f813b110a248405681ef06f21fb43f888570ee6032c2b7855d0ad615942d885b3126a248c1ee805f041e0b8a09dc071027601e42ae856b02b20d54aeb85ed0c46099c7fc4159803e04ec03c835b0a3a056411882d71125056603886232bae085c10a8fc71fb60ae47d4407180e204ec0238623036605640da808d0042006400e80110b66032422d85691249056603c821718ce06840ac41b5842a24b40648398836701c409d86f50a3a11540d8c095125901c609d80470c4601e4193801f042e08544428283112a06cc0d886f506aa14743728893114e08c412e841500e106ce384873d0a4906c644a81b103be07cc37888a68363225444280470c4601e419383790fd21f6c0d888b10a4a0d6c34984a108ca228a0d8c01f04c601e41aa88932676228c3ee85170dcd05660648dc4827701e4023828306c60d642b5801d0166128410a82171ce607342ff81b080c33eb47fc82b91fb9011e0d9862300f2007c023813b0a96018449882db04620d4c4d4413b808e06cc311801f04c60a2403c801f070a0e043808060808f05640d9862300f2085c2a58385008e0e041ab813b22c2435c17082b7036a219209dc1b3042e04ec0da81b905760b3c85b413b8aba15ac2f38623036601840ac801f042e082c133891d123e21fc49b828d046618fc32290b71fba443c8af822527c64a8a023c079003e17d40ac81b3008e188c00e8011013e099416d835305c206ec48f86bb02763eb20ddc061003e085c10582310466088448e887f11d207c41468155216e3f7488781bb006615f4112869b28a10b8610b821522c20df448e828d123d0b6e00e8011013e188c0d9806100f215742b585e706c20c1c16d90d7236e3fe43ad92b925450b6e03c8361060e15742b585e7003a004404f81590366099c293891c84cb0074008809f02b206cc311855d0ad6085439a8729044209942f389370f0a099e09d855a84cb0074008809f0c4601e410b821506a6247c4d286bb06fa04ec13385dc8443018403c801f042e0c1c1188361123a24b4146826722c242dc0dec2cf20b506ee00f80ad00f20c9c1b6830f0fbe1f8c3f087e50faa1ef443181bb037a1c0c17241bb85c220ea0acc2d503660564311801f0ade085c2ae856b0aca085436e893500c20bb417582310e26072c192872a836705642b782170aba15ac2b2821503660b544ce82ed05d6286c38981cb064a1cac49a95d70ac506ce0ac80790aba00742b5801103660bd417f897d123a06ec395835106a6027c2f38264837706cc17a891d131a04bc3118079003e085c10a82310ac60cd49d382af058e413a0d9c1590c46007c10b821504420b6c2fc81b3126206ec4c645f9803e085c10a88bb0376230a16dc01f0ade085c2ae856b0aca08544c8893503770a341188335058a429a0d9c01f04c616d41448221008e01e400e801103760b6c1ab809f0ac601e41ab81b304ce05222b1c0470c4601e4193801f0462099495f83350baa1eec162887685b7011c22e89e28377007c2fa872905b621043dc92bf0462247414681ba85b71ca400f85f50042006400e801108ba183c2ec892483771a6403c8327003e1ee43ed8863061e0b6c0dd94068a9f264417989c4844308842a7852782b2007c02380ad0c4601e41b68263051224cc498891f10b60e142fa835106a6149c474893703c6055c394869726c6249c2a9c66f0d21153e0ac8047003e098c03c8289070a153c1c089ab135216d422e899a8a9f157400e856b0022027c2f48265842e085413282c5055e3eac270d0a704a6431a132c623066a099412583b784a64422132c623042e0edc7f3422182b2011c311801f04c601e42ae801d0ad60044395826505120b8c2b1835106a6088404f85e7206909960238217058a0abc1639039036a)) (q (ReplayFast.packedGroup 6 0x40ba2b7c4cb098a317a2b4d0b11f76094c8824169980a2fdc5f784c117e505960b481650049158e04383f68abb16043e3455b8a7e14f40e193fc8ab31bdc068431fa3fa0c7a2a7c5e1107a40f22a5c31310f1151e22282748a67073495392350c0210d2298c447146d0c6e18d81c888f310f423c452f831a0722296ce890572392a293c6a506a61baa292c74d2611021604281c8834b07e40b083510349145e28b8bf50bae2fe228bc5db0bbe33da1fac3f507e6173427844d589aa135e26b813d026e40ea26bcf2902723c3226ad5831e650006000884685df000417744758002495a232c0010b41118600095cc87e300045a343cd80021d2a153c001054d059e000816687670004797438d800256da1bec0012a290de6000863086bf0004ae5430980025772171c0011efd0b8600092ca85bf00049b9429980023902133c0010d89039e00080e684cb00045b9422580021a12110c00124950776000928081bb000406e41db80021c8a0e4c00103b906d60008631273503fe335869081f70c14336404d82b24f72003cc510982313a000c1b508c2000400382211ab5001e0008d6f039206d4230839b000e35f434080ff09020132003c1db007600040e48d6f000e03ec0da846108fe359c9f087ff0efa305c16f4221891200046b782e31af903fe0008d7d000e359c30f82e0800f000414c8d6e8003072411281db01f606d42308001027a0f744bb80071d5a122c07f40078392076c07d8977036a11842be93f710e6001c025941d1c5211d42458dce800308940e481db005a03ec0da84611dd609942be8977043e3a743d2848b0ef608846ed800127ed089611281b508c2099424481db01f625dc74e8225836a118423f81c903b600b407d83dd061212244bb80fb1d3208946e687690ef2305a112c76f1c51076e0da846103b636d424681db1b6a352c70883dd039203ec0da84611c3a0894340848b279a38120edcd4b1c220f740da846101e2099c1af847f0cce076c70e435f9a96072470882671c0a00ac07883dd1c1a0df46f742679a9600ac70883dd039203ec1e68e0d182e1ddc3b3876f1bdd09961e4826504ce3ad2170cd4b1ab600ec1bc404d9a9618f414c82e31ab600ec9f087fb107e1fdc3e187ff1a66351c24b846306be18841708379009a1eaa171cd4b0afa06d4230848b08fa351c6b380370c3e035c171846b093e11d46af42e381f606d4230852d0a5e2054406877d109249543d88b1685330f2413283d11abd084e313829881ff03ec0da846108fa122476e8e1d1bd6035c016813701fe38cc3bb87670415076e6fb8db51c0a04dc17041d7995a130c58c41d1898225c20e4c1db03ae07240e88d5504260f2434483d504ca399a109c1c903ae0b8c6aa8dfb03b607441c682130d110e3601680fb071a398c1d987690ef20f34a3c8e6c879b06d423e84608767082c711438d81f606d4230857f262a39b423f86671cfa0b8472442e39b86075c0e4814b036a11846fd80fb091a122c1718e63079225da170c57b05c10b8e0ed81d70e1e14b429881c903a21c7434882e2844304f4110437d81f614bc299876f0ed21db43bc87ff182e0e742bb8de502ee213a1bcc0fb1ab6487c6be435f8a6214bc6a882e71acd0c3e01693e10ff2082a16fc48d1a8d0b6e1ed8b12841700b4a3f40fb841603ec73e82db1cbe0b2c6fd42db84160b6c72480fb1cfa37ec1678dc301c206d423081d70e3a0bc4151856705be25a473c42df841603ec73e8dfb059e370c0da846105b639240eb81c90916398c20e830f1b1d03ee10582db1c9206d42308583061203ec6dd86e305bd03ee105852f0a620b6c72482e71cda0c246e181d103b6075c0e48689036a118438e848927e2398c6fd857f036a1184296852f1aaa084c1ed87af01f50b6e16d82b7041637ea19aca371466130451d42db8416370c10582db1bf50b96005936485b70ae40da8461091a082c73e42d994560bcc516420b85b2082c6f742d985b2082c1628e3285b3082c1848db9058637ba105c1b508c2075c38e82f104160b6423f82e505860aac6ed8dd71b7e18bc1518489002e373416d857f0076373c1e6946f04650b9638e81d705e2082c16f81b508c20b64371847f1c2238346da8139055a37dc31782a3002e1224702858305b636ec703867f06f10b6616c8e1d058e36d216cc2c3058a37aa105c71d06121c3c17286910e3a075c178830905b20cd41af862506120b646fb8e1d058237fc9ce83131be603841518567160e02bc1a98d830766082a1bcc3cd0466579c26b435f83ae14b429881c9029642b219ac2c5057a396c745939d0626391419a81b508c2122c7568b1307920f341328eba866b06d4230824d1df61b949a6430f829602ba184c1b5091a1182172ceeb058a3842171cb2b0d110b8615d930e85bf0b7c1708dc3057a371a170c2c30592397a16fcdfb1b6a0afc6ff42db8a6214cc16b42d9855e0aac70e42d78b2a0f1a14bc2f518f508860ed81d703920744110426787a20f4c6b740038612000a132c5310a6601aa12ec5a50ae108ce24f9274845315f415c864a844b187c3108e0d0cce37da110c6891ade04d46ed4213826e04e46aa420b84a6385a0f9c285277d077e14080a48373159c2ac85e8836b0fec0da81f307f606d40dc852d0a6214cc23a8eaf1ac23b0429b81df1ba6) (ReplayFast.packedGroup 6 0x134457044e5892e126c42e84e50f1103a607480e5115a0a8249cc5cd07ed24dea7f835e8b9b17242e649358eea57a2499cc690876316a498c30529f924be1a78343189914c651c8531146124b65f78add09922fda491c923011124ae0478457168524a68d38fea907b20f433b4927a05a05e484c492585ce125a491d3d301bd248622f844b1939247e2c386d307e217a22f2c5670bc9247624d84970a1a11ea48dcab71821245e48b891b21de10247d8491b880210147dd49179f6a43a420d90fc922b00b4a2047a187aa1e8241bc4ff106d23862ed93da918323045ac488991122382460c33d11811fe60ea87f890fb079c43e45278e82149a10dc727043503ee26480fa922746541fc91a492233fcc1ff91a485930b2416590788b3b16748fa8411205d243e20783f9235124064878900822f045c173486fa3ea104c8f9482190de2082487c40d082646623ccc2eb05e2085c19a456fa9461e6227ac4f508fa15ba47ec2ff16651c8e39182f32a0122c645888fd082a3faa486c3790971242e8688b1323291c7670c871c852f0a5c484c90915fe0bcc588490985f20bfc6194907a82e0bcc17f8b08920b320459782f91961240e8c5840f230524068d9840f232d23fe07481c891fb22c48cb48f9a706062247bcb21098e331247ac5ef09712206a5d8881163123365b88c45068e315a410c8cd186e2082479cbf717be0bec5e548f1a9a22ba4a7e8be891df2b94606830517c919de33b81da91d32f1c4748bb891db2f746d948e191c2538c5f548e58136027401248e391c62b6a469cf8311a5236e09487c491a7234c46d88e515c923a61a38b5691cb236c2638c008ddb1c5437648e395d60d1c56448e186820cfc5b448db91a612fc2668ae091af1ccc1bd43d187a20f741e991c891a72b745f984c317dd183630683628aa31544ab18b4483a32f040e88bbc91a3064432548cf97f22f7c5ae817517e1233661b901281a30814068424f9f76093c85848c984aa09247eb451191122dbc1a28b74835301e428881a8918f0cdc5b748c59cba38dc1248df891830cac1a18b6c917f3fa4865824b225922f689c90050496438245dc51f035922e602787de916b0a8c901486f882a0fec206900c824b049443748b1881a10447fa48ad86e20722455c6572b89229e79b88a71e91039e89690cb049a462a06ec0dd01ce125a454c8a91e4a094479548a9849a095c79f46b7aaf61adc1278255216516867dc85a120051dde3bb878c914f09247b843d787ae0f641ee914087af3d041eb8f4687a33d9c1e88f6c914755fc8a448a1807e029a44fc5ef0c16164a287c0cf0c960004287489da26609248c54577a3a615dc880489ba84e55f244ccf031e5209647b0489784aa3fda44ac25704b23fa2449c2592331224624680ea911f08fc25883cc911b566444682532b4d22367d6824d1f91222e090867c846f222c11b45938b2619f2445c343069e0cdc64b4889867a0d241a58b8c910f51cc17c830519052216590956d199d220e59a8b19159e05d4596488189962c9243fc1390eb704f4787474b8eb61d2a43dc3130542159c7294877838e07540a1486f88e612da435c5810bd1219e578954b18511dde01e81488af715ec2bf8c9522111aa62c186cd07190c9619286a90eed21962c1835f0cb9216e040843690ab0c041798b7a909f2e2c5b782f716ed213618981af07ea174a03ec03d00f9212620092128deb1b7437a48478e361c3434847038e063d823d3c5952ba107761b881db03ba1e9a41ec71f03aa12ea40fc81f07ba0f5c7bc481b8e26206a410c3f92045179e1f885e68f8b026c3e243198b9e0c6240dc5d306691feea238b4f1662132c5a447f981ca0b7a3f2c6af29211f8e2c38ab50bcd1cae1be80a68963005439541b5896206d218cc3190481146e0f6851a8fc300041e247df83ee069a3eec1371ec11ef686b90b7057640ea3a6c74d24a51eee5c48cd08f5f31cca79409f835e027a3d5c0ef00490a5e623829716411e9e35485708cef27d433b85708c7f18fc667478594d228a417c8a668e3b31ec38e8cce8efb32c402f8b208ef307b451647778d5a15c236ec6dd1e3e04e47c5475ba5be3bf409c8f088e974b7c781474586b20d8c36d82df1ce50cd633c86750ae1023e04783348e6f114c39b45cd8b9a076a39bc45515491cd633e81da8b8f171c2b8472b803604b20ebc1d719611b4636886db03b51c8e63a82f719691c7617e8b208e1f0d3c593470387b24662362c6c50d7704f435d45ed8bda1a7c2b84701812e025452146f7a3060fe48c246f5a0ee3d8409b91ae8dbb04f409a909a8d8b3c5409c8f6c8d7704d483f469d9eae55948c3469b9e8e04d482a418b8e72062a34bc1cd0d2707140d4419b8336064c0e446898b0e225a342d18d059e41a2336c6d306bd19ae01f80a28cd30b1c872466786fa028a32ac0e10049192e06780cd0391191621382a102461802321c64d0dcd18fe17b8c7a8c6350145da8bb905f625c2313caf912e106060c089c511960bf44be462585860b1c881462381ca04b2310ce2529862132301ccc105f2321a300c39305e2164c2db42358afa08d22fcc5f920e211f483a45f9891612148d545f78af215f484f45e18bde12da003c00712e117760b580fe85bf0b7c151456f8d4e13ca003c56f000d168612b857784aa))) (q (q (ReplayFast.packedGroup 6 0x29e40db8a80931713042678aee931300bc01c8f0c9297342c22995868e6f1cdc4a54987996633dc1a38b9292c3111c22f8a8692bb20440d7849292a7112c65e45318a622cec2258b489297250c551843d1549252656084571a5d20e605e8838928f10d405e86fe872b1c341ca42a78f120a9a188c70b06212516535845f18a114b62968dfc9213022c2f748fb8c9a1baa479ca9d08ae33da453d0e1162646fa204c409083646ea33bc70b0e261c6c33b487798fe0a8c08d81448ac717142b140e981d20a8a3c2c945161d199e0ca86668e4723ec17a830317a50aa615482bd1be9001e2d880068c7f103c1fe91ba8c633144678830119610bee0a18971188e0bec61944a384024e3a10cc64d0dd1077600081c9010600920a1c63f05e60c04646400783ba186492981dd0c2e0a0c2d98007028618c42514143800e16cc0ee82190212050a2b9c7230ae5086631880070b660a0c30c86170c260774142804702964b444b385a70b3e09ec08f87f912921e1410c4085810602120a1c613050a050a318c285014a0774084828503ba184c00385b30287050c96a933510ee18c22b9c57312e118c609087e1086a4efa251ce2102964b4494d95a9023e1f841e588f284330c941ac4169889a114452d4007800e07740fa85b30506185c1428149014a05a2003c1dd03ea0a0c251836306b209ec2cf85a7038e07140e085b30c32185c3098285008e05240528785064a21bc10c888d1faa174400380e128660b7a003c007265e134c20782c50dc640d22b9cc3105f63112132c26512c1128e45381dd03ea16cc1418617050a05242b9854f02d316740b494330c62128a453c27b038a16cc3c2c613050a251a387c70f114e2b32387c3430e1d0b6616c87848ba31c042e841dd8c2e0772060c06b078a005406086ff101107762d881dc920f3d8c1ed919a83bb0a0c2d981dd050a56a4547845110b507760ee828526b20292062c017018a1e2211bc23711d923f6a0b890716320bd463a48a99bf20ac472348a7868a2b52443c8a9114d07762d881dc90b7221ca9088fd12e101ee03d885a91f72b6457482f715ad23de5728ae91592350457148cd8596466a35bc6b7119922769708cb0912f2a6c1828a2e910f50ec65a48818e1a578a437c21907b20e5a0eec1dd050a0a0c41e486590de1034207921a907b2a3c22a87cc83bb185c0ee88fa8f9b20f443287cd1641219618182ff199d107e20f8865083610748d948659fee10647fa462396b6024c528431b8c460c6a41ec971188e0c1457f47cd86022d2a339cb270606334a303ca7508aa1c7223bc107031a0004012425188ee3d2a073c89704a2039a0eec61703b9135e3729322897f115454d42e185c2075e0eb88f7099a12fc58e42e1920e24244a984cd097e0bcc58641dd85060a142d885b316562204a1981dd0e3a29d422d888716120bec59941dd850a128c2d885b316560b840928285050622042a8859f0b4e186430980470c4e0cf40ee87cd107a159c15184d7294107762a888810c4e0cf414280470c0e07741ad89868c0f189c595871f0ce6219416f895d081e181a26bc90125ee56a2170c2850946565414285b1050616cc44084bd0aa22cac2cf85a70c32184c13d80470c4e0cf44a581dd130e0d6c1ac92d70f9a2bb4170889d1c3e135a4c3d4a11cba11824a5c673095a124c24b865d0dc6147c052894a930b194c32d8570883f46648cb841f1fd524363d385710fae24324c0cf63059e3c4a4bfd5a92552243a4bed0bb055e43ca4bdc97b058a0abc793497b9eaa0aac79c4979a2a6433415c919a8947128cad4819f1201128e48784a32b5125d6a6d806a921f243cad2919885cf0b9c17549738dbe17aa4b6c73f0bd525ae3c482a292a32c4c8c1494f92a2253a4b4c1ff0f19119610a846486330e1418c81da92cf071493247e18b2a1f8211ec23d04e92596171857092c7067405249579b0e53b413a40c38c12030a201c4032421228e4ab88a304ae093489b495792ae4402061c0c304e925869b6857089af1d2c4b0825909ad22764b08af7049a135a222c23b08891b0625a86c1096d0cd619a82ec876f3efc1db90b484a3094412b90a88443172c2e78220912f227486a46358c6a252c44b90d4895f12bc32548958d4a329231ac94b112a18d24b0c6dd25c521b61a787290bb2025c28581890f1e1e44421886d12e6183a4afc19d0f5d25768db90d5059e0ae483b8c7f22bd256e03f895984de544a4abd0af04a2437a4aac7750659254e25f84cd15f525465a090df0582440a342c6852195253e8689187059646c24a6c7890549252e7f490cb04b2462a442d3f3035e291213fc20304fd220644088849293153c4a3d3bf011220224a2c45708a629b21a6c333069a32aa382c775085d1ade35b8cb7069a2e1235bc341067e2e5a2d0c4530a0a33da2bbc5770d6e1682269c4d30e09250e22b94a88e0b1c148fc84172025111622285409283176c49d493f88a610f462c46b784b626ea2a7d1ed0d6d0ace159854e927b30b4219493b812e0982496cb1d09822c9226fc15709bd1e4e226844f0f2524a62268c68923314c422f8918833306640c881c891ff0dcc3c493aa90371c6c40d45558aaa4c4a456c2a529fe0eca42ec43b17f91e2607288fe862f469c18b892908023fba262c92d098a52d457444c5898a) (ReplayFast.packedGroup 6 0x113c6054539a9d22f9a200c50708010b4e2f780b6828f23040a382d3118d144608d82851662114c59744e381123f521e3c70b26110bee0248f56809b01349eb414d8af60532160c25b1e55046e9a2811a83fb54d45d4411d9726114c5c8411baa06252c0fe82fb00f21ddc04081490216052c08d8e2112ce138c13392d1253604740978285050214441e483e10b5a16941e389a52bc606e438a9523064608dc31f82c08a230a044a5814902160bec0fe8e2112ce138c133929b023a0cc42888b7f112a1ada288c1fd2536252c17d80790eee02042718967133204741988281050a1bdc1bd8572866722241994331a8320f2a17dc28102920d641b8836317c607f494d810b064e252c08e82850662138c4b392d104ce18340d7865512d620442488081037253ec27b85b5011a0a1448782fb08a6144429c861b0bfa18cc665884e8c670bcc1808c908c3726544b845fda9364e1c1808bae8a234be43dd433182920d641b88363129607f414280cd09c64b44133860d066225ac31993f087331064424437b844e2372199c51111d10cc62b08c7e85a72f541998b5a85a309d406195288583438c8e08f71061e4472116d2ad050a23720a3c331118d04769a2811c828717f43638146823b252c7c881fd0296047c090811d03aa074c0e58679025e0a144b783c9073e05242da848b090a099caec84ef05020f7ca9b8143045a06e4145c7b7126508b637784ff058224ca0a1d5370916072c07881d502220a1419383630bca18343588e4f051631fc3fc861b0e4a24cca9b8285018e11e465f822d02860c040ac422d87320dec03487ed0eca1da43e787d50f5220fc16882d3221615f43238f7b045a46841fd919c92df3df44a5c1fd2abe052a49fc57d10e924ce49f893288031004603493b9726142c67b48fb8bd6519c47d485d8b12361a368c5df1275179636885e488f311e442e8c0a8cf3123c0a445e5a9e251a42f244bd897a19e23f2c4bd129607a454541dd86e205b40ee87e492af02242a74953849a3f6a4a5c4bd0cf22c824a1c40f1e150cee5b18c0f06762f6a04fcf83013d24be04780952159144649785108da3519c0dc94ed0cfa1b423bccb8f181911ee23d945f08be254a33cc1f10ef10b7e4cb82de8ccf029401e866682cf19e40b3493d96162c6a490d19b0572454a454c0091f0d1936917864c8fa7248465147ab8fa61eaa077c02508fe03ba27fc8a9174e2eb427f8ba4919b26b44b844b785ae0f82164d0e122ca0aac8c442c193620b2416082bd220d05fe0bf84b68c070af446645638ac6180a28dc3030a35000e1248002922b4f4415f48dd97da252a454c50713150aa615488a8914b11544a1461d8afa24521a5c34b17b9094628a8250847b1cb473740bb817608f22e5c3530c3909ce2e582728cab085c32a45c7842a171a3cbc797008d2136023828512dd1cd6023828511b91a9e023828513b10e3e1c78046862b0c5442646458c5e191227ac6a709e906a60fb81a88d531b5c35440038562000a287c71f0a1d17962f288a50e9e1cd2484c2c5230522f615f87cb24551ede3db82be8ac70c1463b4471963e51ac2388a5a849f158c12788bc82ff072c0e9890882fb14040bf817d1f310d2638e8a7508be1882198c34911820cc45be4817801a205a1a5c33d06620d2c64b464d9352041e086810700491406834918902f63fa2200c50116c50b3612a958f049210047e842b3927a030a132c5eb19da1e142f582b30d660992159c2cd056606e42f5864d04c91ede63f922a8c9b09dc978922b03820eb43e592ed001a1eda132c2cd037217ac91583ad01c231fc2c08d8704ca4bb438581cb05e10b36166895684cb361ca7694670372011c1528265039a19a2166c58928ce17ac023864d0599231e4608c3b118e2ee24abc5eb29820b32464c09514810b3615f878484e709cca6b42b3859a0acc2f588c9032a4d9c3c248c9859a0acc01e81b90bd6485c9bf83ad24550ace2f5851d11920acc3c248c9859a52540dc85eb054a4dfc45dc5811b0d0c46188868588a60c5e22a8a5c8623296c22b8c0a859b0b3408485eb062207e43a89367062d158e46488bc862f17ac0fc8685245e0e540d5856313250c4614482cd037217ac342922f246e0e5418882f118fe2bd4944827512ae4bac2c483168d0b147c2f5466992ae0a22166c8bb0bd50b2687082c523b10afe16489af057e19a481e42bf85820afc82442c98d0a0b2486b82cd20750a46093829092a3254486549b1a45a46224d7c2c3057a0b1484249ad96de0c1456549aba96e12d24c5c50b131526a60af808a933320242188605078925164cc894518a5269e39b89a590721dd440449a3a892069a1e1c463078526864d084c91346115c21f8d1093472b0c21e8aa69343268422b843f19fd2686557843d153d267e4cf847d0ab5267e25a84b70e16529a326c73f0c9a553a4c7cf31131d25264a4845308aa2b124cdc839086926664cc8a6f08b631a24ccc45d08b229b24cbc371053d25862cc92a488f7258454640e38922038c23d4477832a11da4c5c5011a51219e433899713162bca4cbc8672a9630924b0c961151526562608c608d271b24369838c81c7038c24d4533886a14cc349499390121cda4c6cabf131a29b24c8c45f0892327a202d1bf080a47324c7d22908ae114c54b498d9582)) (q (ReplayFast.packedGroup 6 0x13c4595859b0b4a0f7c21a92a9290e18ec2b887190e42387ca3d85d3069701f49c5433983aa1c440e3871f0b6616c4003806d0de2052c24284b916550b861b8836f069614b2154c00728f5000e046848f06ca08342bf81c70e2212342a181d50e3e121c25c806d1c3e0dcc408836f065601e415485b50b4605ac2dc80031c420b82154c1d5038e052c70f837106e60dbc1958af51c8e397471b88c505522ae2195ce1f039e0dbc0ce860c800738dc72e8e47000639aa06cc58701b21a4a17dc34b05f631345e3832b18850bee35888ed06720d1461d42e785ce296c21d8a5485cf10fc22a8bfa85cb046c023878c847308e41444273885e09cc21842038e82080a0dac2fb222505fe7b182b91e9901f60bf86db00f21cfc38887090e161604145828503724a346c38663036a0b941ef849b092201f427984af01c50b962ea817f0e161c2439d87410db61cfc14281b90b02361c03c8663036a02341f083a1194a09e41738f8305c90b9e1428479197e05644a7893282b30a1408d87071686219c0ac843d0f6632720dac04f2abe4bb417882e482ff16041458285261206e4435928d1b0e15ac2e188fb036a16d495083f1009e557c14084f309ae0f7c1d082e702fe12542f2849905d50b9eaaf804f050a53b46c38485117213d417385e489eb50cc092874489af0f8424884ad01c506d62da8285036a0a2c946837306de046c57a8e7507f639a20dac581050a53b443583f1051615ac47d81b90cc64a34a3386ef036a0f8426b807d0a1d06d606780cd0742506c27a81b50c951bbe142886b0516046c2c0856b11f6257c24a468382360a1433bc707197e0c140264663850a1bba172c285122a24ca145c5190a26147c3728663091601e408d8285102e0b9437f81b90b02255425b94330515198e28c86e50b0201e414281b9251a255414282bf1265080e101838882b3133c0ac431b8cc6096412b8fc082cb01e444785bd02ca0c6c5444663a23a09547e241bb8b8a06ea308c1eb1a9103ee4b88bc101f62ef22ffc16525d917b693591ae817715c435f80ba8b7b12c404242238e8e088a0bbc0c1128e05da25ac677096912962e185ec8933038410b811b0ab2065c3e543d38036003411c854685df0f6c4bb40518b7a0bbc063849922de1614028882522e901468648f55005a444417780c70092014424c916f22fa0f741e942ef85de12948ba4499a19244447aa83d90afe12622dec051007a01047f3841122dd0f4e2de806485df0144177916f22fa3d541e990c9005a44448b0876f0b7b1d943a98233090a45ea177c2ef00a1129602884a505de45ba252c0510b0a0f7c93d42ef881a0fe4208917f22f212947f3405180a20bbc8bc8f550b7a45bc2c283df24920ffc7f342ef80a244448648e591eaa01242de916f0b0a0f7c92483a51fce004406482ef230215e412c887507ba45f22ded11100924324833857f07b24aac8b04051a2ea432483385bd0c2e46042bc911100a243248b08f550bc70f4c95545bda2ea4324833911122c23d5409a82c307a6082c43987650af21d4c8c0838b251a45e22d4c3db0edd14ce08d80a48a53574c5fc44038806486a10cc0790e76168c2d5821889bb14cc94b44ab8e661a0a065c1ef019511a602487ba874f525415243958d4a52aa186c9a3035906ae35f828882bf06ac0af876883f701e446d923682f71c6c3908395123e1bb207dcad702f62f0c22f8a4b01f60a045dc417b95ae03ec1418bb882b70cfc19e805a828306b40bd805a81b31cf42c186c90bc61844336896480ef23a41d3405d824a16f441c405b80b62b244638b63040215145b2805b1592046c22b8a3e80b724a402d894b16b9016e02e8a3f0b6616d402d8b6680bb11a45b08285040a089c2928b6526ce2d9c5ad8b690bd6132418285d7235d016e0fd8b6516aa11a45b088eb11ce249c182872f0cc613242fa80ad03d20db408a85292a5e4ee43f687f10fd21e0c40c81bf0f360504254807709ba0364186805b00ba056a0fdc46916c209dc5ad85ff09561ccc13d8b6503f61fb442b95c6895716a425545ff895609dc5ad83050b5316d45b344ab84ee2d6c25582ff16ad12ae2348b6116ba131c13c8a3f04ee2d6c08a85a90f061fb4255827b16c911a62348b650e924c2451f894b16ba17fc1d3843f16bd11a62ff894b16ba0e9c21e8b5e874f0ec423483a70869252e2278b65050a114451f45ff925217fc5af870d261210fc51f4929918e2d8a2ffc70d0bfe4c2451f45ff8bfe182406395e1124d23a61d888e8924f4ac45ad48e98e1a1c6c53e48c788a611545b28285147d23066778763196522562e28b989127046c98490ac910b43344498fea9093528c176862f0ae12006044888c8ff33e547d1824d1f251f3ea648ae48833106491046ed8e1a1bb220cc41929b247d220dc3511109106620d8419205d1c4e286846f1002150c38994c4806700cc10e47bb805a49ba15dc2bb262d1ede5fa8a5308be2fca3bbc0410e491da603c81068b9f173c12146338af618ca0bdc17b2786249a0bdd07f200605ec8e847258b0a0e92203c40723d11bbe2f485c512a9138e27185228d8f113c494467980fe4e8a323c343197d18fe6588343172118ce5fa845317e50b4e1dc82d28c3711f425c459782ea3022054c597015117f66598b9319d205d467b457b889a) (ReplayFast.packedGroup 6 0xc1be437980060de21afc00306bd11be001880285c7000c1714225800608920edc00303b5072600181c8880b055c27e43e3a76a11bcad0437b97ee0c0c56e4375858a00ca062c003115a006c06241f383e623721b8c23b0c710dbe1828d20859b16ac2ee42b184021ae2154d3d30e6d09f633793b484b71cec32b8552849f12242d9848f0b624e6412d824f04b61224241848f0b6616c49cc81491656494413d82830c2e0a1430382739002226a12dc5850912123c30b825b04f6138a12dc00302820c9c9cc8285008e16cc2cf85b10c2e0a0c309861902920d7c2b8825b0cbe1734291425b82d22fdc5ef831d15b9093e0a4855083b310ec052401380061604347868d0b460fc400985e683ab2b94573845f144d071e9e9808904e5053e0a79083038e105c7cd41c783b241f40ea907b038e08ae01f8de883b3053c1fe908283ab053c2079082838f053c841841707fa103c2098f9b20fa41ec84086ab1f2220d428a832882b31edca578a5c829f185c0ac814f20f505660ac83df1e2a185c2c4807920d205240dc85eb19da06ec35d87050e0d05660ac8489210221c420a8f9a82b340f4019857d1e2a412c02488711f36056415f8ee882b33c541ee907e829f0fe4946907c828b0bfc5ef413382660514872825923b5051612a825b221104ce7df903504ae4022042c003010901b648b824f059a101413e406b86061d5a018c28506f616da004c74311a9000e0a292a1028a00c469f81c70266161400183a5091211f40048d628063071c0a2814f02b200c409982a90af20ac46bf806b07c611f46cd8d9f049a1224036821d045636ba035c2b1038e0514099800303aa1c840ec871f10120dbc6cc861b00d50dbe158814502b235fc0a782a90af22bf402485e31b190ac60a782a90af22bf40248259056201b2154c14f2916071c0ac81331bc2122423e806d1dee3b542be84d6838f05140018711038e150c4c7861705523bb420a8da88553105c2098da482b304cc2c2800324f5053e0a7948b1c29053e0a284171b01051609980031ef9023e2b1893d167d000e047852d00060f240ea81c7028a0aa46fc408f8a5a000c1e481d5038e051404782a91b820b3c15b8e7b291a391a047c1c7026614b400181d5028a01b438f83df0976076439084350a420f240ac82850b5e053c21f808e82b304cc0ac852d0006350c0e381d5028a01b40ec872107be10d429087070272354a0acc133038e14b400181d5028a1484036871f07be12ec57e85490b6a16cc5a1804903b21c8421a808d07920dc41ba836f0e6e115c65f81592a651526036852d00060f2457e852f027a04dc6e0452f8af221ca296c13307be076439084350b664a8439b85218e22071c378450f88b223f21b9caf502364eea154c37306de2bd42da88fc826704cc95082a88267023400181328a03068424844f5907210c2279c7d711e9136e4c887d28813079469a44058812101218cd4e106310b0677f82c11e6d11e604d818d0c16192a0dacf57219606d449f918c85cf11e414282e689af08ac11a40ab893e0b3c2bc80d70c3e08ac235882b101a177c05544bd8ea620341d583e508cd08ae3d1883f0f4a00dc167861f04561922257c0790bfd02ee00e80ba85171b7c145449b805e16a224cc0030ccd0f561a786d081670f5405942678006099a24ac353101512063f28535097911de90b843b850a22ea200c195000614ba18ac6ad062903062ca80c08783160c3224339807a11da18cc36f06310cae0fb87c4861f16544ba42ab8e1e238a147c457087e336a042c085048509765e984c1179907f60fe845308762e720bec5ad04b905e60be85011fea05e483a4233965e28bc22f8b30842332c422f8cb28417093489a4065a5620a22019d04900ca4274019908d1e42413483c813d061d019684e8033211a0f6c79040339e4200cc1ef9091009642741e49079027a412401687a10eca1d9c3a9879f00ca427c2fb8f3d0f760afc155824d00a241642a5904d0466425a032c20b00673c8401983dd213900ce790803300924132019cf211efa3e940648585074a003c8248031065601943b287670f5a1e7c951909f006615242a683392a660f0482c821125ca0a3c183805103720a921e0c5850656361a19cc32b04960ce2019d2a3213e0cac019824b10ba41621b2c5ef29250ce66c3905886570cac8468617081e427a195c32b1f4a16cc7be432b8c2e105c84f42e1a92a269a168c2ab00a1082e84e8f2120f20f2430b813d2092413410587650ea60b4484683f9251a4252168c3c903760f7c84a838b21210ac606483dd10e90a4e535845518a108a6200805a841b07340e281a6839f030c1e082d0824f055c5ec4075824e0baa001c00306721c44984947a800702340e78075065602340e78365011a073c03a820d000608a40288e89056252044bb4229811a073c03a820d0452392c165897707b2353a114c2b9039e08342bf803b05c2067ca21879d0f46203441f8229281e1ac4290806d0902136434082931cd50b8619c82e128f512161e48b1285c3073c046807505c20cac00187190e221bac9c542e1818e02340e7836500ea08340018afd0e321c441b786e7108a0b8424284db1ae512160e7840f0419073e00194130b0a122c0ea81c702961c44378806d0672000c38c872103b2073c38f84850972)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec20a0c02d2add049618e8a5e81db0b7c0de40eb85860dd2072c37b1775031620d83b3003606342b140af8aee050203dc0eb0dc601ec4ae954906260d4c05780c505fa19ec07240c5815e1b8c03d954906a6196c31782170189039638d8007051209d406180bf817e12da057c07b0dc6257431794490dc202bc17484d709a502be371807b2a921b8436b865b12ba0a6c3179433015e4c8413c8285042e0bf42a687750b2102be08d8ddd015e134a03dc483024a494431794490dc64914370807b0502123c32b80eb0dae1b3410b85a5130a03b4152835901ca150c3ef40ed85024af408d828506aa0c4c5688167041222847c883ed0ba617c434180ed075108267ea888d168606ae22987cc82cf4af408d88f10452224c8d641258c5e51243718483248a1b8403d82810dae4af408d86572656353457a84d706aa0c4c44682291fea105c8d940ed837e2d0c2ed959081d71b8c37086cd1156196c37080eb01da01ea075c6d70d9a03aa076c2850a5903ae003838c818b1c5c27d40bb95a62b341808aca80f703b431780bb054a006c3718ba1054221e43af858b01d61b5c03d821724a2059c35f8775018a1b5c371853d0cae488c092820882cf18bc05d82a1054a1b3436b80ed00361b8c5d0875f01d601ec184814919da21e49288359024b0c9c13b823f024a24ac7ea88f700b6024c51341258e9624bc7ea831081db02ec03d8858817703ac127816705fa18bca2486e3017603b4922829b0036003c2c582170cae33b41d281ab024a1f5c1d883148357258433e855f07ee10bc39b41678c5e0d4c2c58217035502ee31782a301760d4c189858b01d618bca2486e30dae1b3410b824f0512059c061801f0ae2174c24183f4817718bc2c586cd0dae02ec1a980eb047102ee0b380ba81d7029403dc62f00f60d54152949500f60d5407592eb0c5e0a9400d875f0dc62e841ab830d038a4b1c13a8239851207ee127800681d718bc03d835505420a9409182f100f60d5431782a500360a8409180eb0332063410b865b10350636136823e81d701ec1aa875f0c5e1b8c18681c5054a085c15081230036147432d82f10e36206c11f827b132501ee03d873d0a3e0e546a6851f00f61cf41ca875f176e4de4178407b8a3e063403d81ad0ebe121c247923d035a04349bf81fb002a4dfc144823b07ee03aa0fdc2390ca9063631781f9092a4dec152407ba6f218bc03d937f242e003c01e8bb705e20a8a03dc62f074d000e36986c90b0e000c0ed847529d901b608d8c6d0511000e00186e10dbe06b40368617091e225436f826a8007185c31486e100f21b7c32b8391032a063401e807b019a135c00181fb28ce19f203dc391007a01eca1a86170c521b8403c85870a3a0b821c8c39105020e4403d94350e360cb408d861700da197c32b863d0a3a0ee46158707197e0c0430843b9a86a0cb449943918c2e161c37086df0d2e1b4c721866880f718a438d86e100f21b7ca1c923d0c2a17142cc848709ba06b2036c6170c521b8403c85870dbe195c28e8d8700f6166430a8437072206b4247849900da0ef41dc81f280db01b48564499835a01e43264493819a0caa1c8c6e100f218a42cc86150dbe161c32b84370c2e15c41c883df00f214746368493074642b40df833d2ab5124e25684b30772124c083809b093110de37086df0b7901ee30b88950c2e161c32b94671b0e1c6c37086df0a3a149c03d803d013a1a5c21b873680f71c6c30b85871b0e195c28e86df0dc2519c293853b0502028c03d87368a77185c2c386290cae519c37086df00f214ec0fb809b019a4dec012889f00b114ee14480bb0145149e3148079035a48bc4d48487021a041c2f095250cf913ee2fd8288803f098c00f86be883709bca7041bfaa8224b426184cf198d011602281be865f011441d42fd8dae1b340ed415982b21edc22d845d18150b5630b839110d507b622986a6836f46d486982b922b904fe3988a27099e07b408982fd0cca1754197882f0a7613dc0db8a6105aa016c52580f7027e53343bf863d0fa2149ca5694bc85ab0d5c0fc875109f229620dbc53b09ee0b5443e84fb00b62964525841b036e293a197c731099e07b41978a4a8bab1cc426785d510ae52e22eaca510fda16fa1ccca5b02362b9218cc39906310d7e2c1835f0ae117365fc8a6100be2baa1f1c7130e160f8a203cc3d0ad6004c1c843e38e120f8a201c09500b50f3605c832b26950e661cc840723e90c6620191f28483090418c83cd0abe159c08f888a8b8723845e185df18dd11be14c859a88573d8420b8f02878b0f14215846e8b7b042493145b988c6555a23cc0011c250c6e18d8fa688131ccc40e8408856f1b8403c80d882f318d40bc805a84a71fe41298259206d06f63de81bd00660adc02841bd857206f2001c00308f1059600181648b5f000c79145a9800616f206cc00301b112d600184b483f7000c0fd433980060ce2153c003054d167e001890c8337000c0cd459b800625322c4c0030fc1119600184648443000c110457f800624e206ec00301b9158e00187888657000c1954199800606622a6c0030b99152600189368a87000c468452d80061aa2290c0030e5513f6001866c89af000c32540018006000223ac00308e91186001846087e3000c1f843cd80060f321d9c00307650e36001838c86fb) (ReplayFast.packedGroup 6 0xbdc526446781720ec498f931d07c23e44aaf44658a1a40ca214c66f08510f361d8893485230a441e64253826e001209ac397111a04d412942c183e657a44c7416782ce0b0412c82551ee101fe00d807f0a8d111e4988b5306022c1221bc2c7058a411a212c0e70d02228a211c0c103050de6a4b893116020c045a741e983de07a4591424ba60619d41d6424786fe4c441bc41c989a61f1c41041bb95a60bfc5c54087a066092c8a54035855e3eaa014c035048e3cb40148fb0804b20e40128087101104ee3dc87db027506de0dd81b6810f021c0e4442188ca1a42206c6710add100e38e808f088e18821ffc0c10bd50a0e1ff853507920a04141815887ff116c20182ff08b20ffa201c4cd08b20ffc1a0850525150ffe5f3828514a10fee2b0931887eb2aac3c0847313350fbe15f894487730ee47c743e3829e528416182ad21710f4e08d815887731ffc3b6849a8753165417940d98752036497881c50e82011c2da85a504ca0ee42e08984877320242e2835e81b31d0402380c10772004c06c43b98b02011c47d40198016006400b8b6b0ab10ea696287368717024c201430980360f4c15242358b020bca0bbc8c900b5030630b80c105160c242da80c18db21b3c171858105e61b7c28c8513108e154c0608177085e07ca0fdc0a7096214820ddc2d1187d00b67ae802d03763df492d8235235d00b60dd90d1005a46bc2bc83c9222a07ec8d2838b106a08ac06389230752204a1c5d195005a49b20fdc3b9005b0f24868802d0c2e0c5488a8049251a469411a83df233e07ec1c5842f100e22946bb42358c2e08d20ddc0271fe610448ca8911037649a21dcc3fd235d0ece48c8530832f242c00284d5026e2c4c7ac417f82fe3ca20c7c18f032e07221d3d3e9074d00e601d8988806f00e401b940a874f14fc23f86f10e164b6492892b107660e9c2a2839500ee0c544bf83a5874a18821d9cced0a4a4c9c1b183a70a7e11fc984870b09720e5403b955f2552149408d847f24a24c9c676833315ea1bda1d3c4890a7d0e9622b8a74872b14341f143918abe155c179438d83ea04249fc437b85c60bca1bcc7330e5a34c2129c2530ff2411c125905686eb11442278ac486af06ec9a4842e86ab13c42778715010257a41fa42d1858a0b42197c1c5063b15041444315862a14f418a93090c2e16d418643158c2e25b2186c5eb061325cc372826485e7009c2db4295826e1c1a124c9a103b3109459e843f1471037e013828881a71f04197400583b241ac1248f99000a41bc0699075082615b483b40d381be10841248f9903b241ac002906f106a41b47be8f13009641cc1e4803f09ee12242fc8033093e187c1d588050f92379c233846b20b613640698217252617244cd40df84923e640ec906b000a41bc04083f301be14547c840df83b241ac1248f99000a41bc04083f301be4144a319077207609341738c41085a3b5a002c1d920d609247cc803f07fa0fec392907720ea17e4789907307920f7c23b82f3091241b482890690066012c211849f0c3e0eac25e88050f3a1f242358005104e40ea124c249082e41da124c61703b241ac1ff81bb20dd07661cd830d049241442088f990736001c1fc840d03b217ac8378f1920e909262088f9920760a54126824920ee41a476d840d20e90a562088f9906123c4c1ec903b07f2103483790750b8a3b6c34482bf05290c368358309881e41da081c3131ca601fc43d8567031a0a94a24859b001e048c26b810285e70fec1ff90751db63e62174d34506c50b8628588f924cd00d601a802f00763bfa151c2a301d62602151cf291e863c32150d2b10e6d0a6e5ff8adf060a2f8213dc2f315b1028601381a70b6a0282135c29b2abd069e05086570e7631b428e86910ce2057e14b850f15410286636851d014220f20aec193013a026c30584d6814309ec135851f0142057c0ae80a118da01d428e87cd03ee0bb417593ab2602072c0d38c6d11ca114c39a884d05fe1e5a0d3c1a7091e134a0afc51f02be4de4941415d842e147c0fb807b26024a0c14d815d0ab10a6e2a1812311c909ee28f809d021a013c921426b800601f416a415f83ee4dec03c88e502be06b2127c73b0cae129c03e86e682770554118813a8473078418194c6846b4a3448941fb8e1a1c6c1f8886a81c712441bc80e282d32eec0a2c14515b9059e7858eff04ae3c1209fc13f1499049621a81d3097503b6245848f0dcd009e2d385b3004e49ec003402782d2049401385b10b66001c14186130c3207ec0a487251656003ca19862715ea03b2092c5a70b66059c9cc8749004e169c2d885b30c2e0a14003828324f611f493f86fb19da1434092823507ba11445478898846b1c043a58882824b131492884e708560f742e888ce804f009c9cc80270e92169c2d885b30c2e0a1493f850d0a3205a4003828304f607ec392927b08fa1bec29184e3001a15fc11c805b0cbe22a431180930b9a0d1c0928a2682d3169c2d98166804f169c2d9802702cf492400340278b4e16c42d98617050a001c141827b0e4a49ec12784e30292009c2f68169138d009e013847d047208d41358167082e44020b3c57d043a1e744068167082e426a135c417243108d620b921c82cf08d49268166847340c47dc90270e9621447d0420982721f720b3c2cf0c3e11b41f7925509b2)) (q (ReplayFast.packedGroup 6 0x60c597420785ba094c01641d1821214ca003c1d1023605242478007131e1234aec41d18292123c0e88149044a09dc009810902364bd4044889083a3052411285b5250a204494e92d10b4a004c08d80470b060c9411b8109023602941e4848d040e107c20c865d06c24a442a784ff00b6229c19d81d104ba0bdc1a642378ca605242da822503fe4bc43a09285253a259c968811b008e05f435c836f12c6022a112c11b008e160c11285a512ce004c0138149046e12345f18653130a1bb418e92f3132508de968811b0292042411286d70d9a0b8c11b85b50b0601ec3064237808e037c1ac826f04760d7a112c14902120d8c2c181490b6a36ec9688109044a13dc32e929109fe16d42c18dbb080e08962da8149044a08dc24682c8846f05242da822500260f24097848d1ede446c8eb852f21c1089696881090b06197411b862b0641007e327801f04490f0e2558d791a690ea64518ab10aed0e3e51e8ac1099e2b1a1c5c0a50aed0d2e19a8af4806f00dc81f431786524aa217cc0f700090b760098f610826103c7af84891eb10b1e7b08813222d0a4642b828f8e5a571a028c3b100a10a2e1ec83e6827f04fc52f42838b0a0f7c1d4427d8d421a7c37c418b85fe062c29b920884b300041e2420b860600b206cc20b236d004e06c828f004e036400983fb0d1e1a341f880790b46160c2ee4013804e0adc37080790025036601385b5000635143f180d90512011c38b80270b6a000c6a287e301b20a242d2858309fa171c18a80c30e6d093e13c80890502046c142928d188222e41278ad104b2153c7ea8135010e0c9c29b8af108262d240388b2084b316d408d828500460b9c12c84670e9642b401684170db909662298ae4849f0a146208633072e3f5409a83dd0a21045e0d788792866045a107d5a907fe22c2101ccc3108106ae0d58378811f29d4310844b011d060e0c1845b08ba2d220c1ca3908b228da0a3c5771ca6228a03ec3b704b2254a027c6c50d39000e9c5807d2716083c101811b0516060c0018285009e4a3403c85810876194c4aa8c7316d61ebc0a382e70c8e07f20a3c147095e0e84aad4147884e0f8c499404fa7160d2c36986c905c6083c101828b030631c421d804f25da051c03c85810ca6195c30a895505ce1a0c45f420f858e4e2a0f0ccf5060a32ca0dec85b06f211643e6415b82360a0457a412b82360a143fd405d92863c1a011c05d037a2b9c01181e117cd008e0118a5d08aa0a42011c0230256302c28381710502056a095c05d0256089c608412b837a2b9c182820e80bb0174608812b180606f457384c9005901760de8ae70256300c2da8bf5098e00b2011c05b00ba2f9c13e805b004630445e181bd15ce4fac605828317ea008c2da8c1080bb06f402e8ae703c30bfc5e1405d8046304402d805d03c2304a02ec0231822016c1c7851d1816017427b8061049e0c420f0c1e127d6302a0f0c50500b9008e02d8023264e302a011c023182607846368be683c306f40118c1301422b9c0958c030b7e01743f684f9103230241f484a880471cc40de8ae70256300c2648023105e215c0358bc282b72f9c0958c03037a2b9c261815b25f106f60f08be7037a2f8c609932700b6046c52e95d9071614342cb41e1a56206f608d8317181504ae0958ae7023629740de8c0b264e016c5f18395182630240f08be7071605d2148d2b1181506f609581bc83c304ac94e8ae682570784188812b041f0a045f3412b85ba30440f0812f1236302c2df87ed10ae0be41078bd102560e3c14882e685f3078431942dd83c216d4319427d98da304a0f0d3270257016c0f083d3182610bc5f3853902562f4417c82dd181609f423842dd8a12017213ed2670fe21f9c0ba85030202102c994412b87a6304c02d842f17ce499c3f887e702560b74608827d08c50b761e98c1300b610bc5f392670fe220c416e830518160e5492883c3181111c61ca8c0888c749442dc8c08885f4ac4605805b07a6304c5e1882d050630442da8bf487a72f0c1e9828119da0c421e9cced1816016c5f382ff0a0e01763b1805d1806130c0decae702361a1202ec7630a6a0e3c0de8c111236132c08d812117ea11c41d8805d263906f63b185350b6a2fd426683d315cd056e5f3815b178506e61c18288806700cc0de4051837210ba019c033058a01420dcc04703721d820b9c0f1064e05ca203c4f72bb109a6933882326510546431815104d10fa6231923c86eb0b4401a83b7055e1382043c569010e093412c8fd68497092c178436f8ace164c2a6433185a2163a147c617080d0636228828e80ff003403f40838106063203dc07b1b75050601d814085a707ac1b742c78dc201f2156c00b05a5077625081dc83db1c6c4d541a785a224820bdc3c9066104761ba88f280a30abc1639038806700cc02882ad0379018629a8473050a0184226850702390186226847309ee14d40f9806108ea57a438a8251017211dc14281ed26964f4c1f48ab11e96181408d84530b42069c4c2817b26fe21e46298a71037907b629a958b03d911d6030853503e611cc0b185af03ee000424386a3247a0944ade856508e9121e2268473050a168223bc8090e2a4cb223ac8e5269511ce29a8027131d0186226845508a613e454a828519d100d603082d1006a3efa0bbc1770716025c525446d94be) (ReplayFast.packedGroup 6 0xf84241805900aa056400f8ab480b30e842f0404f804e007c1fd4043803e009c1fd801f0b06000403d80250086013c1418483074212242478443041a22e402c80470f550156495802c809f010c244801f09060a0c9938001004a009c0c8866b06aa0a0413c83290e9e02da021c001003e160c02780af008e0f840098001003e160c03d8025008601540c78057020d015600f858300de009400f8515204a2ad41fb4043839a074c02a8107008603bc10640afa64e007c013828104f21d3c057934b016f152498c40af8002007c2c1804f834606740374001804a007c0038079015e02dc0b593270026013c1408279019a033c04e812307920f84000801711fe158c195816513062bd417d80e712a1000619c88e5055a015c000819b0d0d048e0668027003e160ca1881f2809f02dc0b58013015e0094013801f0246013c1fd932700f20f8419c84d50622095c37a412382d64c9c003812302f2115c51b417988a6048a092c027003e160c0bc83e1072253bc3eb812482f316541d882f2824705ac9938027000e2d2422a8a38809f05ac05b80af00f20094013801f009e0ce4091416b815e077c0b58079003e001c2c18dbb156a0d2a0b5c0af03be0b74009802d016e001c4808903091a001409b82aa816f009405788a1091e0094057866b09122edc00f8283016e06a2057c1bd091e007c141801302d6122405781ad02f102be0578027003e001c0e484e7286600c20e4c54f02ce071c09e8707188207620dec16b00f2004c00f80070b0636ec55a833515ea56a20b5c027003e001c9588281002609dc0b581bd2b5240944ab80fa837b009c0b581bd091a010c2c1801f08fe0a049588079004a1b04279839107621cda0dec16b004e160c0e4416b8026009c14092b1003e001c1418483091e1b04244892b015d043e013801f000e160c1c894ef0b3e2caa012c1d50502009c01283ed054100960ea8281037a00941f08483021e00742c184b502d507560de810f003a007c003858303aa05f4317834a83ab0754003810f004e007c1f6867683ab009400381bd07c212240878027003e4ac46208065074906f6013801f037a33b41fd41bd804e007c1fd8025003600740068583003e009ca77899b0ac20e4408781bd06f61a94152833502b61cda0dec007021e009c00f87410379043e012810f000e0b7400e801b001a009c0ea8013037107560168489091e14f462080050e1a04dc4cd81d8821f043c0128027003e160c0ea83e129de0b020eac02705ba00b4003848f052a0012087c02d004a007400d800d004e007c0038583133613d41f6952b0eea02041f0862d091e122425a824f1255009600f8283002600940dc408b826e043c0024025803e160c2ca808b000e00741f685710c5e0cd40128af4817b02f4984888101a1022e012801f004e1654009858305e60a0c00a800705ae50cc04581d5080606e20eac205074d072e33284088373243c04095a88117007c013801505ae50cc01280070c7a023c01682dd03724f541d9847b0902133c1e18665011506e601681b9000a04dc0ec41b9803600342468c4b021d022e6458c85089629e2012c02705020a8400f80270b2a09dc009858305e60a0c00e800707da0ec42b8862f066a12c401280a901160df4812408b803e009c2ca827707da160c17983b1000e00742b8862f066a12c401280a90c5602f414081c1070607e4966841b014a022a012c01d00360054006835f070e00920b5c0130062009c00f80070b064ac413b892b075201ec0dc83350b5212c41be8fd482b305640098031004e007c003858302d615c4317833503964ac413b82430cd624ac7ea41cb803e001c57a416b803e15520acc027003e048e1f083fa80cb14f429f870b2a8500c600f80070062048c0138065003e001c14088f08247001c00f802701f6009c00f80070502008c22988ee81f7008c0ea8453181a0c0c07d403184ee23c200fc027003e089c2da958d0ca2168c2da868d0d1e160c166854d12aa00c200fc01f0d1e048c246853c8247048c2da816b0881048e00f81230b6a004c00392b1039605641128220803f072c09184d5002616d410386dd003e089c119824d0c6508ce43f869a803f048c00985b5040e1b7426a801f256205644a2824d05861d6c82a401f808e048c2d185b50d1a160c06f801f018611049f583630666013a112c2250eba1ebc2a7422592be223409e83968443228c4af8fd4842b0e5c7ea813d1119072e2d1868f042a088416641238b6a001c09181cb044a113459842258a6a116428841cb824614d42da80070396116411941cb824614d400385b503062cc20b5c2890b461a3434780c30c121082091c5b5000e048c0b58b2f03960a040c141cb800e1a342da812302d64fc45978183000e2d2413c8af10bea031c1cc8b2111b20c9c2c18b4d06c6176424e8297250609ac300416ba5624facadd86e306c5048e09181cb018e4b140b58221065e4fa20b5c0790b4605aa0e5c225258a168c34680070b06072c42482368397089496285b5000e072c11bc22705b1072e11085830c0226740e5936d078108962da8007005a0b741ee82271662115c51741238b46004c346868f000e048c57280e70c6a256c21041238b4616d43468583044a18044ce88490396048c110936d084d0896003822505020a5a112c0070b6a))) (q (q (ReplayFast.packedGroup 6 0x50c1ca8ce300c21ac40ae93eb19ea1c9c264800919664b141a883271936314c28b86990c824ebc0354009966233d42648727022a0ddc182815902e600220aec0931662057406b8cb28127050c2868c152baa4c9c0498cb282bb4ac40a1415999ea1c9c5988cb302b256cc14887ec82870184087c45519dd018654c82811966043c67b938d00c1043e54c8c5302362cc406b8163068210b406dc1f702362cc43538cef03e608b406d85af013a026c1b2406199de144c351810f050232cc0ae8327075e050c03088c082bb0a04659810f01b633ba087c11b166233bc09584c30852338a06bc1eb0e5a1ac41bb898706fe1fc43c887ed0f062e4c08780d719de062c62940d7821e0ddc35885fd03d61cb44c3837f0fda215c1ca850d19c656ec06b410f9726025c01140d799ea0784147409381262e4a05dc25704aa4052059c11b050a1a0c0fe870705f224ca04cc05b15c62b6c0ba8aea810b0e6cad44075862e4aa41d892930ace15ac0ae8c73014e00f4000891c80970f2404c839105aa02cc10282790176012caaf808510dd012e1e48099050a02cc10286590ac20334a1988ff00ea549c472804a80eb506403a805708de0062059c2850792026416a857b17da02e413c80b30cf2022481240b387ae207c12690ec813319c4941943302f5018e226809880972dac0bd402b9e56437c01590e30c2e432c09e83dd021e046c00182811632050c1138510805700ac7be816a80570f2486f8f2b07be436c025841321c2122c244847d029e439486e802b026e02cc30f80d7093e11ac40a880f0eda1d540318449075505ae20b8fae82a3000c438413f8c2e043a07cc02d111a42b2079c1ff0481031618980c4819700b444684c48127046c4c78cf502362a6404981e506ee05c44ed89d7027e063469a816b0fe21fa43f58c210f221dcc3dc884b015a032c629833f17c633dc49d818705c24ba4079821b02a603e437e86950bbe05420b5c53506ee1a9c0aa8cf503ca34d43f587b527a610cc10080c3056608bc01192eb02da0f5412c81b319ed05961bb814282b3009ca9841558ae6216c99993030e3619d418482b10c61051e013885b0236050c29a82111509050e0a1811b027e051c25f8cf0828f050c08d813f06020a4a0a1c13f113a051c1828143050a55da0a3c13f0a2204fc44e814388aa225a09fc85b027e15cc08d93270d6e050c1808a9b19f22e5493387f10f22101c0a3414392e215cc09f8733264e046c0a18a9d14860d1c93381e50a161fac42580271532175c36186fd2ac1050e9938155080e050a0aac457004e2e4a0a1d3270d6e07bc399932702360dfc3f887910ba2050a0a3c0930287062407884a2827f04fc5f1938d112d04fe0138be308ae54c2092c50b08c9048e0f181ef1709043e2f58ced131e17ac676873707be0d5a07dc2811965006e2da87250082052200bc11b008e006c00b814281df055402240db80c24be2067c479079502ee14280b7889e008a057c2c721a902a6017839c81330a14666811b050a34b41828b48811708bc130407b82360a1447885db06f101be14284230bd50166338800127dd015606d82128087010c20b84152365010e7fb84131fe900c618a82350c2e33b4a3440258d7a22c406086170ab900861ed802c803f22c4ad480c12699004e2da827f258a004c000802707dd004e00092c50502004c01385b51289004e91587470712070c00983932739004e3a383890386070404c875d102e0e4c0708c7f05be18dc4ac83228023430c1579102800f233405d830303750006003801f004e0004008802100260a04012803100861b8c02a4043a5624bc40e181c5263a1cda018c02d256224aa012c011003e009c0038025256224aca19949908ae5272012c0112562007c0138007004a00c401194330f9e117c09f4025800200440098c6d0716004413b8013000231b40128353047e02947ea4021800200443a092b1004a009c00f80070b0619641c882f3056e14b41bd828104ee4bc435285cf0386008408787a7028e03ea008c001004a160c00f8027000e016413c938d00220e4417982b70a5a1654121802115ea50cca9683a90061008601680e70aa100462c1801f004e01eca19805900de0b7401680010ca6004c9c680070c7a02a400883cd0e0e0b740168137000a1234247890080230044010808b008502a603d805900de0b74016801300024e3413c8025003e009c003863d25ae147c054856b00f21bcc1fb86d70d9a1e54a9d82fd0cbe02bc09b800501da2402057c8cb0786237a054c2ad020e124c45c407b80de00b40008059271a09e4013801f000e2d0c0df83a310ce17d4856833d0bb61272037c00100b24e3400f8027000e06aa02cc0470b06000402c86cb003e1b541bd806f09120f840168013004a009c003863d121e083c03d81db0cbe33b4289848125524ef409283c3037d01ee27480a880df001c00f8027151e115c1bc40598026016443280270512007c1418001273e009c1544059800e00040098055003e4e7c013892b28660d2202ac901005a007c000939f004e001c141892b09062aac39b404f803212da021c8b71196237c0e588c28003013c02183630001013e00f80550506000413b804f0b4a0a0402383850026010c0138ab506be02a40ef902480ab0a0402392b1009e0094013801f000e) (ReplayFast.packedGroup 6 0x56c2868287003904ae0538039013a0c9c3f9812b007e34843fa81e5009a4c9c027412ba56201340538039013a04ac09fc101005a07fc260929b008d04ae04e92b1009a1e1c3ec80a7099e044ca5e812b009e08e40af412b86a2057c146812a8073027417b815e806f00e40a080368007000c09f400d801a05520e0c003071d01460018050837f00344b441bd801a09f20c1c0030305023e001808e8377000c23641b98006263207fc00d01fd06d6001822a8367000c1244177800605da0d8c0030639037e00180de835b000c18641ab800624aa0bec00d02f906a600684a4834700343214107801a041a0cdc00d0669065e00183108327000c13241918006263a0c7c003129106360018784823b000c08e418b80061cda0c3c003242d060600189f882f7000c547417980063cc20bac003277905ce00192f482df003430540a38006028a052c003014905b60018a3882d7000c4594163800622ba0afc00314e505760018a6882b7000c53041598006296a0a8c003144d053e0018a508287000c52f412d80062a02095c0031505048e00685708237000c531411580062aa2087c00314a904060018a3c81f7000c55f40ef80062a1206ec003153903660018a5281af000c54940d180062a5a066c0031559031e0018a76817b000c55740b980062af205ac003153502ce0018a56815f000c51b40a7800629fa04ec003158d026e0018a248133000c523408d8006290a03dc003158501e60018a7a80eb000c562407180062992037c0031459018e0018a8a809f000c524404d80062b02023c003156500fe0018a90803b000c55d4019800628d2006c0470007046c14280190502000c0f986332ad6563405c800d03ee4d2c04e809b04f202349d1801d08a6113c2ed8c1f2aaa1ecc64c829926fe182c9a68cf3120a20dc1a28ce723161abca1f82511169007600c80030502002400e803f00c600b201fc01d0006002400c81f3001a4d2c04d809d050a0a0408d840d0f2600b200ec285023600640018009089a2d240f9800d2696026c04e958d0256131c68d84930cde0ef4a6e400d850a006414080032ad618cc08d801d00120034226812b17522d241a18097098e346c12d934d256634bc10482e0803b046c140801915a20a14001956b0c66114c22785db0c7e09e40388c1e801b00b4142811b0032000c004844d16920a04ab582ff0d8d000e2da800d003a000c1408019009a013c03783292bd254dc2d687751f224ce401f833306c6240a037c04f07620f7c006804d18e616d400182810032046c00094f3007e06e4272890e809f01340068c730b6a0a0400c811b29e602ca026c5b5001a00741408019050a026c027806f009a1a0c0168075055a124a03ac01902360a1438384cf09921634a9c406f801a16b400e8329287e24d2027c00d03ee033400e83df0002013c1da80dd11c9013e13c85b5001a000c140801905ce1a0c480890f03460224073400d8b6a000c1408019001a00fcad4400d803a01bc001804f001a09e400c811b073e035c03a889b011203e203ac281003200fa037c5b50006013c9a5827901724e8c00c82810236119c01f80f8809f09e414080190d0609cc173401d80060a0408d801d042e01e42da804f0776557c17581812b52122c021404f8002085c00c828500660c2a025c0d921ad00fe08d8285035500c686682cf2335006600c811b050a0a040188023044e056c21e829b00ea567a018c2270032056c018955f078e0bc2018d43305020004102811b006201d401f804b10b64c9c027403fa71a01bc08d803f264e310403d949f117a25c4419842523b501d603a803f264e02f405340758236012c42d9309188202f4386850d00ea0cb200cc019050200c69c69327066500660188099000250cc140938d18824c24993850d0e160bb400c803f007a249200cd3090e16081400c800100de50cc063856f106602f41b182d701ce0f440da40998062089c102811b013200fc1419327133e07ea04cc281000201bc0a68031011a089c9c6811b050a02d41ca802d18824c9c13c80ef01a202bc04c84eb09a2065c422895081df022448740d1a93e039a05ac001006203349c682050236310413c9309264e03742868709003207ec096800d007a135c48e892502de159c558831e815f031c38180ae8063034405a959f044e3104018850d07e6226a06dc36901dd035e1d883f48013009c00440ab9e56035c7b880ab01b5035e0558f650c2e0fe49468f688157161405580fb1ee2185c09f80d71eae046caaf860102b60a04113815e81f702ac20b8f04815703ec0558f7081f7054409f40ab9efa0f7c7b38f6d08263dbc245847d0912053c7b580ab1ee5036e2078f6481af000c09f4093a36e0ae48af407d876e01f40d8406183e2048c9938cb08013043c07d800900c232cc0498b9319de1ce40808ce881270184677800919d207cc5fa809302c2326c15993cf1841024e03081f70d4e08b404d800903e60ca419c809310a60c9c06d409380c2024c67b80fb02362cc40878cb301ae07dc116819301b60d145fa410f850203ee030898e8127024c54c851f17260184677800919d22fd404b840501f5024e087806181260182080c2870045024e9588cb3264e2e4c0048ce900d7140c0f2817504d20d1c20581008013050c004806199da33da004c0931662)) (q (ReplayFast.packedGroup 6 0xfe22f815a807b2f2456d40158bea0db4394869901a64df2008cced0309002601e801b00a20004004800d80fa22343408fd48013005400d867f032e0e4400680010012048407a83dd002100f600a801b0cfe0e44000803d077e394c18980a6807b3df40618009007a09d40e681c5019d00f60618015001209c41e58e13007e073a00ac01b00a2000400a85770c6a1a0409940158012025c02888a307ba221a006c26f06260c24122400984ee003422b8008801b005400d867f001a0024077803d01a233b408e834511ae1fac3f787b5108603742f980d701864c9c1178941011900f629a818c802b0054676818c801b051c006401b80c2022c00d8ced024a00f203fc979034e25f2030c17900c1006e041807f00360204030805110dd020e000808b0e8e154c423807f00c209dc04480d480ff1ddc00dc03d0706022c3a3801b0002029c18980830836088c153401b80fe022c03080010e8e029c00d809b108e088c230401b80364ac40288135030501fe000808b0e8e16ac03f856701fd01fe01e838301160484019807f044603a203fc1d3072606bc24b403d8202022c000801300de211c06f803d00fe028a080c06100a2059c1ee8576819309b40b981950802015c13340b581360692045c0610116114403d408b889e01860c692b1031a33b400a8009026e0c9c08080b5196a01840de844b0fd633740b2812301921ed404581c282030004676801500a204841b182e900aa041c0808092826f00040c68ced002a014409b90e3231602ac88e91db009251dc8e94137831a33b4ad74125a7d60d8a083c051002a43542d185ab2b6223f4871899d03020d6c35a81d302160452080c12100a2067435a888d058a01f2049c2d1012502be1ba888c80ab015486a812b236d010e0218ffa814f00cc090408183a21ebc0fc895f1c861c2c090809b01020df40839283015d02060e887af12be1d7496280a7013609dca0f80811146039c443813d00d502064af81010f5e067c4af8121007a4f2c0b790ad0102253c247831882030484057c0011229026e04d83510149026e052816107021c241918097812a00f40c34095800201be15f812080d70064035806f08aa0572037c06b004633b409b85df0032025495880df036a050411e83450fd61ed421f826102c608bc061406b88ae00660b580af19da040495880970032062c04d806b00dd025e0a8817719da0704080818b013602949a680970249062e0b59327015d05de0b580af88a602ba090c18b024201440d4837702ed06a6993818a82ef062c676833306c606a40bb80a5200d072e0f180da82434ac409041c99fee40d47de902f202a3c2c16282ee81b3002422b80d88227147408993450b6a028407c41c38186037a0e0c1010bb205aa00ac11d0bb20022005c00b002a0b9205bc26301bd009e01380b68307009c0c1408f804e023a011c027004506f60138246836b009c0f441b3804e0de20d8c02709d506b601381b2831f009c0c7406d804e01b20d5c027035506a601385c28337009c3194199804e136a0cbc0270ac1064e01381968323009c0f6418d804e06420c5c02703190476013811c830b009c0c54181804e18020bfc027030105e6013817882eb009c959416d804e05d20b5c02702d9058e0138b3c82bf009c5d4415d804e2d2205ec027017902e601380b880f7009c03d4079804e01e203ac02700e901c6013807082af009c6134155804e2de20a9c0271a5905060138b22827f009c5d1413b804e2eba09bc02716a104a60138d22821f009c69740bb804e324a042c0271a6101560758437221100fe094803e808702ec7d8402588a210e4087401f805a04dc09140039f5a009400f81230006010c245847d000a4b7c7f8885100023fe2012c085004a015491940858006226c02ac88d1f5a00047fc92eb28b20c1c7fb86351be23f7401a808502463fac30e879d0f86104c15d80550bf102de01180b717ad04ae16780048247048c7ac80031ec20ff421581b51eb5048e09180511ec1048e1cd840f1eb104860138c4908ae057208ac123053a066a060c3db0b39018e32b873b043206f406086ea802f1df4031400f801e005a030c1ef00c1044e28e804e8217009c0d84105866e04ea07ac97b02fd038e0f381e302b10376397860e81ab0c3c1e54011805a0cc400840b1a5a2042430640a7a562013a03bc62501d6411202ec315009d01469a6804f0e7e030429e404fa69a160430b9467000600042f494ed035217140c8818b0b6a064c0d6805125761b6c071402b8056436201fc19916d500e601c805d082e3de201cc41100b9007600e92b1003a04ac42f80a700720274026813f009a133c276401d8256029c01c809d007e041409081c1020a040404e816302d6029c01c812b007e0c9c16987ed10be042c09084c9008e03743ea94bd0fe21e4408981eb10520dac03b8395022a00741f2814100ea4e649ac84f7009e4cdc0ab818509be054c02293b101aa03d402a80b10eb105060828101013a029c01c812b007e217c08581210992011c06e8077087a0452090c73310be4dc2085c7332bb5041608281f506c5041604e8141009a055426080470d1604840538039007e0c9c3fa87f10f220e349fc8877009e0d74078810b020a55d400e81dd10c1055605380390059050604e803f264e013c10087330a7e) (q (ReplayFast.packedGroup 6 0x10201dc23b0081002600490ce807300248664037801243c201ac009219500ce00490d480630024852402b80124282014c0092145009e00490d6803f002479b401d8012440200cc0092211004e00490e48023002486f400d801200aa002c01f00090026090801100a20024040802500190026090800900260004915401382420044028802500260036000800c802700244af83bf0161004600480010065003600480350126107403f4009804a004c008800902420144000800d0b4a16b4018806f014a067c248811706e221e2009c01302420004008800d04ee01bc013801900524d1447882db0245004e006801300c6048400085b5004e006401d8ed90f4a007415e82cb120e56c2008c011001a037c3ae80950212020400092c5009e04840138019006212142a8401180220034000812100a200a406f8081006304cc16286348053048400c803b00a20534013821d0f4a007415e82cb024644648db890708d2107409787af000500763fe876b01563e3c1ed911f0ede463200cc6031212470a008c095001b000400e801902420144070801107060e1413b80c5010200a463f81af05be159c0cb8191001a04bc10a8723256203e2014c019010204840289433250a00a41e4800d042a2c4c958805101f242b416291f680530484028819701965124162858900fa13141e780e48023000400c8037005206bc24881a101be030c0088362805300640008037005200c406f40378cc2152c28040318b5a1694a19801901c2030c018819d022604341ad8445022900c6a198359022a02fc2a04029a866007400c8197075a0c4c06f802912ce4ccc38d8274803b00640708001108e007416f873b070a06bc00080530921007633f85b500360004111805700b216ec00b808b11a600b200cc001006200640288121020603ac00e800516260b3c025403182420a8c00e83db00ed0076075812b0569006600c80eb00a2001402a82cf003a00c200cc051003200e406089768033052400c803f00d5006601b814d043e1e943bd814902463c1c78b8f77027203f400c403fa56a422a014c06100bd007620e8ff8801f09dc007400b809e05c4048818d002a029400080250b6a072400e82770016063c0ba81b1069e142428d8120803b013c00083630039008e13b800a802b00a4011801501be00040488185018610cc6f88035024100a60b880a480470004048804f02e2029400ec1330aee0c6c0b38635004a0ee40214015802a04840c68277001a03dc02080ad064e000402785cb0e8202442d285ad034613dc0c4878b0f1e04143b88869033201cc10a8081011a01da00ac001009e1d040c686e90d421a7c0be400f81be003602e804f00d6002c03683670d6616d4079800d02424a140ff8741001e052414f80150916123c0db852b0451005603581ff029604440a4808100161acc2da836701e64a14007829f00ba013c036800d00b6038c0908741079201040148001004617d41b6852b00fe03d40a680a90ffe1db40348067015a012443187bf01b6049c022400d82424a140a4808100024e74057400b80d616d400a9285268a4a7402e800b02be04ec09f803f02a9002e00a8023029200040409285253a017402783c9003a002c0428075025202ec04884c1005a40bc8188fc31e120bdc2ba88731f71002e027816d00460524000808101e2259c0ff800b250a4a7400680bd00f200fe260802d05ee0482006c509069e01040568091031200943c584b7001a1ee4117808904be202200ec01500460524000808100ba013c05c8091004a05d40e4401580ba005400e803f08ae013201fc0470136010401f85d9029203c4000886d0bea013c04c8bab01ba080c0064047821202d201fc45702b1007600a929d00ba007401f804708be050c26080b2808f117c942802d0376048201fd29d009e0f242ec9285000200fc01691211f16487402493f7220100fe00085d9009e117c090816d0982190406382f7236d007694e804f007e4a1400e845f008e130404e401d8136117c00e8576802b010402e8453250a4a740278071002a04b45ed85d902924d1404080011702024401281c8802b01c40dc8065179e3234a8d801480cb01943bc812080cb08c400a934500ca19945d54071809a347c6478ca7181e02b408c937d0f7e4d140e58bac80cb4afc62a935c80bb1d34035404181be0104958811b08ae055c020c45508a601c2013c94f024100960138185004a023c0a4804112ce0194013805d07be071c0e18435086202040df870d0e2a0fac076848b032613fc043408f80ca02940358025004e0f7c02e808e80cb00949a285b5004e0f7c0008065014e027c09081ab00ed01960328025004e0f7c040934500ba01ac047c193030a071c10a4065804a0f7c06f93d3030a009e993802507be4ac406f93d30b6a0004676802709160d8c0374027a562156caec8065035a023c0164025831a00043bb806f014e4ac404b8061004e00946f881c2812f4ac403080d8811b04f4129407780ee00b202fc4c511e200b200bc67f0b6a006c000943300b204840c18017099a00b417f845b029d005e02f82ff03ae005c79982c51f19017e0168123098e017c066408b8cfe16d400d8001024205a433f801b04462f2c17a8adc80af16d4a19839300ae5062012c3c900c2037c21980248107066c030c00901bd) (ReplayFast.packedGroup 4 0x8009002a000c002807b001600b4007812f256205fa002c0070021000e0008015000a000c005c01502420c0c007400580024ac40054003801e001404080028017114c0088009000e03ea004c0012562002400880150242002c22b80190026003400740138002043c636815e801f003c000400380220144019802500061074442400980261ac400a801900120484035800d02ea005a00cc457002211540038152802f01440908303006500560c68013a5620002008c0012562064a006c4cf0415002609780230001001e33f85b5003500060908007264e33b444483630002003401a4007809e048400380b7004a4d140a48967010616b42da80110012047c3cc824b0076042a004d40506e6002c42a884e800f02dc0908025000201440a68013079216d400b8007024600b40158039004e01247c7802f0fee1ffc3d4876d0262019c00480050516000c4af803f01cd001e028817b036600642ec801f19da028400a8006802f009402888f10021004e00080250242018400b88f10106004c0138ced0a51005e0288025002201840908145002e007200fc4470ce5007601e94b304f50066018801d003e00dc1dc80188027048c0108038802300cc2078038801b02ac009800d00220ee4014403f8192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31329 : (runProg 6 (evenMask 217) (s31329,get4 s31329 0) p31329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z6986,(R u1 Z3 1)⟩,⟨(R u79 Z791 79),Z4692,Z7775,(R u79 Z791 79)⟩,⟨(R u38 Z1929 38),(R Z5404 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R Z6194 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3974,Z7124,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4845,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2169 106),Z5613,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,Z6495,Z3087,Z3087⟩⟩,⟨⟨(R Z484 u42 42),Z4170,(R (R Z7285 u82 82) u108 108),(R Z484 u42 42)⟩,⟨Z1407,(R Z4976 u90 90),Z1407,Z1407⟩,⟨(R u38 Z2357 38),Z5826,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3240 63),(R Z6716 u68 68),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z692,Z4430,Z7632,Z692⟩,⟨(R Z1631 u24 24),Z5134,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6034 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3433,(R (R Z6858 u68 68) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7011 u108 108),(R u65 Z31 65)⟩,⟨Z889,Z4728,Z889,Z889⟩,⟨Z1977,Z5470,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4028,(R (R (R Z7176 u82 82) u83 83) u92 92),(R Z295 u102 102)⟩,⟨(R Z1283 u90 90),Z4878,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2192,Z5694,Z2192,Z2192⟩,⟨(R u127 Z3152 127),Z6555,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4270 u86 86),(R (R Z7390 u83 83) u108 108),(R u79 Z545 79)⟩,⟨Z1496,Z5008,Z1496,Z1496⟩,⟨(R Z2398 u102 102),Z5860,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3261 127),(R Z6747 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,Z4492,(R Z7656 u92 92),Z716⟩,⟨(R u106 Z1753 106),Z5179,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2681 116),Z6079,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3491,(R Z6896 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7044 u82 82),(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),(R Z4754 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2035 40),(R Z5530 u90 90),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2978,Z6334,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R Z4068 u90 90),(R Z7221 u82 82),(R u79 Z344 79)⟩,⟨Z1301,Z4900,Z1301,Z1301⟩,⟨Z2248,Z5730,Z2248,Z2248⟩,⟨Z3200,(R Z6612 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z590,Z4330,(R Z7448 u108 108),Z590⟩,⟨Z1513,Z5043,Z1513,Z1513⟩,⟨(R Z2503 u108 108),(R Z5957 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),(R Z6783 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4542,Z7695,(R u79 Z742 79)⟩,⟨Z1813,(R (R Z5336 u86 86) u90 90),Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R Z6122 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R Z6921 u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,Z7098,(R Z162 u20 20)⟩,⟨(R Z1100 u24 24),(R Z4798 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2055 40),(R Z5574 u90 90),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z3023 63),(R Z6454 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4116,(R Z7244 u82 82),(R u65 Z440 65)⟩,⟨Z1361,(R Z4946 u86 86),Z1361,Z1361⟩,⟨Z2318,Z5775,Z2318,Z2318⟩,⟨Z3221,(R Z6676 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z647 79),(R Z4384 u90 90),(R Z7577 u92 92),(R u79 Z647 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5082 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6000 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3342,(R (R Z6827 u68 68) u92 92),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z759 15),Z4584,(R Z7736 u108 108),(R u15 Z759 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5365 u86 86),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2775,Z6162,Z2775,Z2775⟩,⟨Z3594,Z6961,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z6991,(R u1 Z18 1)⟩,⟨Z810,Z4704,(R Z7790 u108 108),Z810⟩,⟨(R u38 Z1933 38),(R Z5409 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R Z6210 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3992,Z7131,(R u65 Z239 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4854,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2179 106),Z5639,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3096 u52 52),Z6530,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u106 Z498 106),Z4178,(R Z7292 u82 82),(R u106 Z498 106)⟩,⟨Z1452,Z4981,Z1452,Z1452⟩,⟨Z2364,Z5831,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,Z4454,(R Z7639 u92 92),Z696⟩,⟨(R Z1655 u92 92),Z5145,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2573 113),Z6043,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3445,(R (R Z6874 u68 68) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7025,(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R Z4737 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2015,Z5504,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6256 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4038,(R (R Z7190 u82 82) u92 92),(R (R Z299 u86 86) u102 102)⟩,⟨Z1289,Z4882,Z1289,Z1289⟩,⟨Z2212,Z5705,Z2212,Z2212⟩,⟨(R u127 Z3163 127),Z6566,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4292 u86 86),Z7421,(R u79 Z556 79)⟩,⟨Z1501,Z5013,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5865,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,Z4502,(R Z7665 u92 92),Z720⟩,⟨Z1785,Z5187,Z1785,Z1785⟩,⟨(R u116 Z2687 116),Z6094,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3498,(R Z6902 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7052 u82 82),(R u1 Z91 1)⟩,⟨Z1081,Z4767,Z1081,Z1081⟩,⟨(R u40 Z2039 40),(R Z5539 u90 90),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2989 u42 42),(R Z6404 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u40 Z366 40),Z4076,(R Z7226 u82 82),(R u40 Z366 40)⟩,⟨Z1305,(R Z4905 u86 86),Z1305,Z1305⟩,⟨Z2252,Z5743,Z2252,Z2252⟩,⟨Z3208,Z6624,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4348,(R Z7481 u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1517,Z5051,Z1517,Z1517⟩,⟨(R u49 Z2510 49),(R (R Z5962 u68 68) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),(R Z6791 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4550,(R Z7700 u108 108),(R u79 Z746 79)⟩,⟨Z1818,(R Z5341 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6130,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z6934 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3875,(R Z7107 u92 92),(R Z166 u20 20)⟩,⟨(R Z1153 u24 24),(R Z4815 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5581 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6462 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4126 u86 86),(R Z7249 u82 82),(R u65 Z449 65)⟩,⟨Z1383,(R Z4950 u86 86),Z1383,Z1383⟩,⟨Z2330,Z5780,Z2330,Z2330⟩,⟨Z3225,(R Z6687 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),(R Z4404 u90 90),Z7587,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5087 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6009 u68 68) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,(R Z6831 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z763 15),Z4634,(R Z7743 u108 108),(R u15 Z763 15)⟩,⟨Z1911,(R Z5371 u86 86),Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z6167,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3614,(R Z6971 u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z6996 u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4712,(R Z7808 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5415 u86 86),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u116 Z2886 116),(R (R Z6216 u82 82) u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z261,Z4000,Z7144,Z261⟩,⟨Z1247,Z4858,Z1247,Z1247⟩,⟨(R (R u106 Z2183 106) u108 108),Z5650,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6540,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z512,Z4186,(R Z7331 u83 83),Z512⟩,⟨Z1471,Z4987,Z1471,Z1471⟩,⟨Z2378,Z5835,Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z6735 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,Z4462,(R Z7644 u92 92),Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5153,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6058,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3456,(R Z6883 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7030 u108 108),(R u1 Z40 1)⟩,⟨Z1025,Z4743,Z1025,Z1025⟩,⟨(R Z2025 u104 104),(R Z5511 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6290 u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4046,(R Z7198 u82 82),(R u15 Z318 15)⟩,⟨Z1293,Z4892,Z1293,Z1293⟩,⟨Z2231,Z5713,Z2231,Z2231⟩,⟨Z3177,Z6579,Z3177,Z3177⟩⟩,⟨⟨Z569,(R Z4302 u86 86),(R Z7430 u92 92),Z569⟩,⟨Z1505,Z5018,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5872,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4512,(R (R Z7681 u92 92) u108 108),(R u15 Z726 15)⟩,⟨Z1796,(R (R Z5313 u86 86) u90 90),Z1796,Z1796⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6099,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3524,(R Z6907 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7070 u92 92),(R u1 Z104 1)⟩,⟨Z1085,(R Z4788 u86 86),Z1085,Z1085⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5547 u90 90),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u106 Z2994 106),(R Z6430 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4092,(R (R (R Z7233 u82 82) u92 92) u108 108),(R (R Z401 u68 68) u104 104)⟩,⟨Z1309,Z4917,Z1309,Z1309⟩,⟨Z2262,Z5750,Z2262,Z2262⟩,⟨Z3212,Z6659,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z619 15),Z4360,(R Z7567 u92 92),(R u15 Z619 15)⟩,⟨Z1529,Z5055,Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R Z5980 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R (R Z6813 u68 68) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4572,(R Z7723 u108 108),(R u79 Z750 79)⟩,⟨(R u40 Z1823 40),(R Z5349 u86 86),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2745 113),Z6138,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z6938,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3880,(R Z7112 u92 92),(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),(R Z4824 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2112 106),(R Z5586 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R (R Z6475 u92 92) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4134 u90 90),(R Z7255 u82 82),Z459⟩,⟨(R (R Z1392 u83 83) u92 92),Z4962,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2344,Z5784,Z2344,Z2344⟩,⟨Z3229,Z6696,Z3229,Z3229⟩⟩,⟨⟨Z671,(R Z4414 u90 90),Z7597,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5105 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6016 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R Z6837 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),Z4648,Z7758,(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R Z5377 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6174 u82 82),Z2806,Z2806⟩,⟨Z3618,(R Z6976 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7003,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4720,(R Z7835 u108 108),(R Z885 u20 20)⟩,⟨(R u38 Z1941 38),(R Z5426 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6230 u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z268,Z4010,(R Z7163 u108 108),Z268⟩,⟨Z1260,Z4865,Z1260,Z1260⟩,⟨(R u106 Z2187 106),Z5668,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3128 63),Z6548,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4259 u86 86) u90 90),(R (R Z7342 u83 83) u92 92),(R u15 Z531 15)⟩,⟨Z1482,Z5002,Z1482,Z1482⟩,⟨(R u106 Z2386 106),Z5856,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3256 127),(R Z6739 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,Z4470,(R Z7650 u92 92),Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6066,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z6889 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R Z7040 u82 82),(R u1 Z44 1)⟩,⟨Z1063,Z4748,Z1063,Z1063⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5520 u90 90),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2958 113),Z6307,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R Z7216 u82 82),(R u79 Z335 79)⟩,⟨Z1297,Z4896,Z1297,Z1297⟩,⟨(R Z2238 u108 108),Z5726,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,Z6599,Z3195,Z3195⟩⟩,⟨⟨Z581,(R Z4314 u90 90),Z7440,Z581⟩,⟨Z1509,Z5031,Z1509,Z1509⟩,⟨(R u40 Z2471 40),Z5911,(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u63 Z3274 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4534,Z7688,(R u15 Z732 15)⟩,⟨Z1800,(R (R Z5329 u86 86) u90 90),Z1800,Z1800⟩,⟨Z2700,(R Z6108 u83 83),Z2700,Z2700⟩,⟨Z3536,(R (R Z6912 u82 82) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3861,Z7081,(R (R Z139 u68 68) u83 83)⟩,⟨Z1095,(R Z4794 u86 86),Z1095,Z1095⟩,⟨(R u40 Z2047 40),(R Z5562 u90 90),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u106 Z3005 106),Z6446,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4106,(R Z7238 u82 82),(R u1 Z424 1)⟩,⟨Z1344,(R Z4939 u86 86),Z1344,Z1344⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨Z3217,Z6670,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z634 15),(R Z4370 u90 90),(R Z7572 u92 92),(R u15 Z634 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5076 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),(R Z5991 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,(R (R Z6819 u68 68) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z754 79),Z4578,Z7729,(R u79 Z754 79)⟩,⟨(R u40 Z1831 40),(R Z5358 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2768,(R Z6150 u108 108),Z2768,Z2768⟩,⟨Z3579,Z6944,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3884,(R Z7117 u92 92),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4834,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2121,Z5603,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z6488 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z476,Z4146,(R Z7263 u82 82),Z476⟩,⟨Z1400,(R Z4969 u90 90),Z1400,Z1400⟩,⟨(R u38 Z2350 38),Z5788,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3235 63),Z6711,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R Z4420 u90 90),Z7611,Z688⟩,⟨(R Z1627 u24 24),Z5124,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6026 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z6846 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),Z4682,Z7764,(R u79 Z787 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5381 u86 86),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2826 63),(R (R Z6186 u82 82) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,(R Z6981 u92 92),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z6987 u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4694,(R Z7782 u108 108),(R u79 Z792 79)⟩,⟨(R u38 Z1930 38),(R Z5405 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R Z6195 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3978,Z7126,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4848,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2170 106),Z5615,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3093 u52 52),Z6511,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z485 u42 42),Z4172,(R (R Z7286 u82 82) u108 108),(R Z485 u42 42)⟩,⟨Z1410,(R Z4977 u90 90),Z1410,Z1410⟩,⟨Z2358,Z5828,Z2358,Z2358⟩,⟨(R u63 Z3242 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z693,Z4432,(R Z7633 u92 92),Z693⟩,⟨(R u88 Z1646 88),Z5137,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6036 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3434,(R Z6861 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7012,(R u65 Z32 65)⟩,⟨Z934,Z4730,Z934,Z934⟩,⟨(R u40 Z1978 40),Z5495,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2929 49),(R (R Z6248 u83 83) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4030,(R (R Z7177 u82 82) u83 83),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),Z4879,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2193,Z5702,Z2193,Z2193⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4274 u86 86),(R Z7411 u92 92),(R u79 Z550 79)⟩,⟨Z1497,Z5009,Z1497,Z1497⟩,⟨Z2401,Z5861,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,Z4494,(R Z7661 u92 92),Z717⟩,⟨(R u106 Z1758 106),Z5180,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6082 u108 108),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3493,Z6899,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3829,(R Z7047 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1072 u86 86),Z4758,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2036 40),(R Z5531 u90 90),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2980,Z6346,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z346 79),Z4070,(R (R Z7222 u82 82) u108 108),(R u79 Z346 79)⟩,⟨Z1302,Z4901,Z1302,Z1302⟩,⟨Z2249,Z5738,Z2249,Z2249⟩,⟨Z3201,Z6615,Z3201,Z3201⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4332,Z7451,(R (R Z612 u68 68) u92 92)⟩,⟨Z1514,Z5044,Z1514,Z1514⟩,⟨(R Z2504 u104 104),(R Z5958 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3295 127),(R Z6784 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4544,Z7696,(R u79 Z743 79)⟩,⟨Z1814,(R (R Z5337 u86 86) u90 90),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z6124 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R (R Z6927 u83 83) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z163,Z3868,Z7101,Z163⟩,⟨Z1129,Z4809,Z1129,Z1129⟩,⟨Z2083,(R Z5575 u90 90),Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z6456 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4118,(R Z7246 u82 82),(R u65 Z441 65)⟩,⟨Z1362,(R Z4947 u86 86),Z1362,Z1362⟩,⟨Z2319,Z5776,Z2319,Z2319⟩,⟨Z3222,(R Z6682 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),(R Z4392 u90 90),Z7580,(R u79 Z648 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5084 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6006 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3345,(R (R Z6828 u68 68) u92 92),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z760 15),Z4586,Z7739,(R u15 Z760 15)⟩,⟨Z1871,(R Z5368 u86 86),Z1871,Z1871⟩,⟨Z2781,Z6163,Z2781,Z2781⟩,⟨Z3595,Z6962,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z6992,(R u65 Z19 65)⟩,⟨Z811,Z4706,Z7792,Z811⟩,⟨(R u38 Z1934 38),(R Z5412 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,(R Z6211 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z244,(R Z3994 u90 90),(R Z7132 u108 108),Z244⟩,⟨Z1235,Z4855,Z1235,Z1235⟩,⟨(R u106 Z2180 106),Z5647,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3097 u52 52),Z6532,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u106 Z500 106),Z4180,(R (R Z7295 u83 83) u92 92),(R u106 Z500 106)⟩,⟨Z1465,Z4983,Z1465,Z1465⟩,⟨(R u38 Z2368 38),Z5832,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),(R Z6729 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4456,(R Z7641 u92 92),Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6050,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R (R Z6876 u68 68) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7026,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4738,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,Z5506,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R (R Z6274 u83 83) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4042,(R Z7191 u82 82),Z300⟩,⟨Z1290,Z4889,Z1290,Z1290⟩,⟨Z2214,Z5707,Z2214,Z2214⟩,⟨(R u127 Z3164 127),Z6567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4294 u86 86),Z7422,(R u79 Z557 79)⟩,⟨Z1502,Z5015,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5866,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,Z4506,(R Z7674 u92 92),Z721⟩,⟨Z1787,Z5188,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6095,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3500,(R Z6904 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R Z7057 u83 83),(R u1 Z92 1)⟩,⟨Z1082,(R (R Z4785 u86 86) u90 90),Z1082,Z1082⟩,⟨(R u40 Z2040 40),(R Z5540 u90 90),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2990 u42 42),Z6406,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z4078,(R (R Z7227 u82 82) u92 92),(R Z374 u24 24)⟩,⟨Z1306,(R Z4907 u90 90),Z1306,Z1306⟩,⟨Z2259,Z5744,Z2259,Z2259⟩,⟨Z3209,Z6627,Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4354,Z7484,(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1518,Z5052,Z1518,Z1518⟩,⟨(R u49 Z2511 49),(R (R Z5964 u68 68) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R Z6792 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4552,Z7706,(R u79 Z747 79)⟩,⟨(R u40 Z1819 40),(R Z5342 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2739 113),Z6131,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z6935,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3876,(R Z7108 u92 92),(R Z167 u20 20)⟩,⟨(R Z1154 u24 24),(R Z4816 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5582 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6470 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4127 u86 86),(R Z7251 u82 82),(R u65 Z450 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4951 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2338,Z5781,Z2338,Z2338⟩,⟨Z3226,(R Z6688 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z659 79),(R Z4406 u90 90),Z7588,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5102 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z6010 u68 68) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z6833 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),Z4636,Z7744,(R u15 Z764 15)⟩,⟨Z1912,(R Z5372 u86 86),Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z6168,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3615,(R Z6972 u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,Z6997,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4714,(R Z7810 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5416 u86 86),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6218 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u38 Z262 38),Z4002,Z7146,(R u38 Z262 38)⟩,⟨Z1248,Z4860,Z1248,Z1248⟩,⟨(R (R u106 Z2184 106) u108 108),Z5651,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3124,Z6545,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4188,(R (R Z7332 u83 83) u92 92),(R u15 Z518 15)⟩,⟨Z1478,Z4988,Z1478,Z1478⟩,⟨(R u106 Z2380 106),Z5853,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,Z4464,(R Z7646 u92 92),Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5154,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6059,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3458,(R Z6884 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7032,(R u1 Z41 1)⟩,⟨Z1038,Z4745,Z1038,Z1038⟩,⟨(R Z2027 u104 104),(R Z5517 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6292 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4047,(R Z7200 u82 82),(R u15 Z320 15)⟩,⟨Z1294,Z4893,Z1294,Z1294⟩,⟨Z2235,Z5714,Z2235,Z2235⟩,⟨Z3184,(R Z6583 u108 108),Z3184,Z3184⟩⟩,⟨⟨Z577,(R Z4306 u86 86),(R Z7432 u92 92),Z577⟩,⟨Z1506,Z5019,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5874 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4514,(R Z7683 u92 92),(R u15 Z728 15)⟩,⟨Z1797,(R Z5314 u86 86),Z1797,Z1797⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6102 u82 82),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3527,(R Z6908 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z113,Z3858,Z7071,Z113⟩,⟨Z1086,(R Z4789 u86 86),Z1086,Z1086⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5548 u90 90),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u106 Z2997 106),Z6434,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4098,(R (R Z7234 u82 82) u92 92),Z406⟩,⟨Z1311,Z4919,Z1311,Z1311⟩,⟨(R Z2263 u42 42),Z5752,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3214,Z6660,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z620 15),Z4362,(R Z7568 u92 92),(R u15 Z620 15)⟩,⟨Z1530,Z5056,Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z6816 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4574,(R Z7725 u108 108),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),(R Z5350 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2750,Z6140,Z2750,Z2750⟩,⟨Z3574,Z6940,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3881,(R (R Z7113 u92 92) u108 108),(R u1 Z206 1)⟩,⟨Z1171,(R Z4825 u90 90),Z1171,Z1171⟩,⟨(R u106 Z2113 106),Z5587,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R (R Z6476 u92 92) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,(R Z4136 u90 90),(R Z7256 u82 82),Z465⟩,⟨Z1395,Z4964,Z1395,Z1395⟩,⟨Z2345,Z5785,Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z6698,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R Z4416 u90 90),Z7599,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5113 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6022 u68 68),Z2541,Z2541⟩,⟨Z3397,(R Z6838 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),Z4676,(R Z7759 u108 108),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),(R Z5378 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6176 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R (R Z6977 u92 92) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,Z7007,(R u65 Z28 65)⟩,⟨(R Z886 u20 20),Z4722,(R Z7844 u108 108),(R Z886 u20 20)⟩,⟨(R u38 Z1942 38),(R Z5427 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2912,(R Z6231 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z275,Z4012,(R Z7165 u108 108),Z275⟩,⟨Z1273,Z4866,Z1273,Z1273⟩,⟨(R (R u106 Z2188 106) u108 108),Z5669,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3137 63),(R Z6551 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4260 u86 86) u90 90),(R Z7349 u83 83),(R u79 Z539 79)⟩,⟨Z1490,Z5004,Z1490,Z1490⟩,⟨(R u106 Z2387 106),Z5857,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3257 127),(R Z6740 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4474,(R Z7651 u92 92),Z712⟩,⟨Z1712,Z5168,Z1712,Z1712⟩,⟨(R u116 Z2678 116),Z6070,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3467,Z6890,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R Z7041 u82 82) u92 92),(R u1 Z45 1)⟩,⟨Z1064,Z4749,Z1064,Z1064⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5521 u90 90),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2961,Z6310,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u86 86),(R Z7217 u82 82),(R u79 Z340 79)⟩,⟨Z1298,Z4897,Z1298,Z1298⟩,⟨(R Z2240 u108 108),Z5727,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,Z6600,Z3196,Z3196⟩⟩,⟨⟨Z583,Z4318,Z7442,Z583⟩,⟨Z1510,Z5032,Z1510,Z1510⟩,⟨Z2477,Z5915,Z2477,Z2477⟩,⟨(R u127 Z3291 127),(R Z6780 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4536,Z7689,(R u15 Z734 15)⟩,⟨Z1808,(R (R Z5330 u86 86) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6110,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,(R Z6913 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z146,Z3862,(R Z7095 u92 92),Z146⟩,⟨Z1096,(R Z4795 u86 86),Z1096,Z1096⟩,⟨(R u40 Z2048 40),(R Z5563 u90 90),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3008 106),Z6448,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4108,(R Z7239 u82 82),(R u1 Z426 1)⟩,⟨Z1350,(R Z4941 u86 86),Z1350,Z1350⟩,⟨Z2300,Z5765,Z2300,Z2300⟩,⟨Z3218,Z6671,Z3218,Z3218⟩⟩,⟨⟨Z643,(R Z4374 u90 90),(R (R Z7573 u92 92) u108 108),Z643⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5077 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),(R Z5992 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R (R Z6821 u68 68) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z755 79),Z4579,Z7732,(R u79 Z755 79)⟩,⟨Z1833,(R Z5359 u86 86),Z1833,Z1833⟩,⟨(R u38 Z2769 38),(R Z6152 u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3589,Z6945,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3885,Z7118,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4835,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,Z5604,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6490 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4148,(R Z7266 u82 82),(R Z481 u42 42)⟩,⟨Z1401,(R Z4973 u90 90),Z1401,Z1401⟩,⟨Z2351,Z5823,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z6712,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4422,Z7622,Z689⟩,⟨(R Z1628 u24 24),Z5125,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6027 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z6848 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),Z4684,Z7768,(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5393 u86 86),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2834 127),(R (R Z6188 u82 82) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,Z6982,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z6988,(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4696,Z7786,(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),(R Z5406 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R Z6196 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3986 u86 86),Z7127,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4849,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2171 106),Z5628,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3094,(R Z6514 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z489 106),Z4174,(R Z7288 u82 82),(R u106 Z489 106)⟩,⟨Z1413,(R Z4978 u90 90),Z1413,Z1413⟩,⟨(R u38 Z2362 38),Z5829,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3244 63),(R Z6720 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,Z4448,(R Z7635 u92 92),Z694⟩,⟨(R u88 Z1647 88),Z5138,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6038 u83 83),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3437,(R Z6862 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7014,(R u65 Z34 65)⟩,⟨Z935,Z4733,Z935,Z935⟩,⟨Z1989,Z5497,Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R Z6250 u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4032,(R (R Z7186 u82 82) u83 83),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),Z4880,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2197,Z5703,Z2197,Z2197⟩,⟨(R u127 Z3154 127),Z6562,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4276 u86 86),Z7412,(R u79 Z551 79)⟩,⟨Z1499,Z5010,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5863,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z6749 u68 68) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z718,Z4498,(R (R Z7662 u92 92) u108 108),Z718⟩,⟨(R Z1761 u102 102),Z5183,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z6086,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3495,Z6900,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7048 u82 82) u108 108),Z88⟩,⟨(R Z1074 u86 86),Z4762,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2037 40),(R Z5532 u90 90),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2983,Z6348,Z2983,Z2983⟩⟩,⟨⟨Z349,Z4072,(R Z7223 u82 82),Z349⟩,⟨Z1303,Z4902,Z1303,Z1303⟩,⟨Z2250,Z5739,Z2250,Z2250⟩,⟨Z3202,Z6616,Z3202,Z3202⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4338,Z7459,(R (R Z613 u68 68) u108 108)⟩,⟨Z1515,Z5045,Z1515,Z1515⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5959 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R Z6785 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4546,Z7697,(R u79 Z744 79)⟩,⟨Z1815,(R (R Z5338 u86 86) u90 90),Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6126,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3555,(R Z6930 u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3873,Z7105,(R Z164 u20 20)⟩,⟨Z1141,Z4810,Z1141,Z1141⟩,⟨Z2096,(R Z5577 u90 90),Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z6459 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4120,(R Z7247 u82 82),(R u65 Z446 65)⟩,⟨Z1364,(R Z4948 u86 86),Z1364,Z1364⟩,⟨Z2326,Z5777,Z2326,Z2326⟩,⟨Z3223,(R Z6683 u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z656 79),(R Z4400 u90 90),Z7584,(R u79 Z656 79)⟩,⟨Z1553,(R Z5085 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2533 113),(R Z6007 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z6829 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),Z4588,Z7740,(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),(R Z5369 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2800 u102 102),Z6164,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3596,Z6969,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,Z6993,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4708,Z7806,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5413 u86 86),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2859,(R Z6212 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z247,(R Z3996 u90 90),Z7136,Z247⟩,⟨Z1236,Z4856,Z1236,Z1236⟩,⟨(R u106 Z2181 106),Z5648,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u116 Z3099 116),Z6538,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u106 Z503 106),Z4182,(R Z7296 u83 83),(R u106 Z503 106)⟩,⟨Z1467,Z4985,Z1467,Z1467⟩,⟨(R u106 Z2375 106),Z5833,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,Z4458,(R Z7642 u92 92),Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6054 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3452,(R (R Z6877 u68 68) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7027 u108 108),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4740,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2019,(R Z5509 u90 90),Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R Z6278 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4044,(R Z7192 u82 82),(R u15 Z308 15)⟩,⟨Z1291,Z4890,Z1291,Z1291⟩,⟨Z2229,Z5711,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6568,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,(R Z4298 u86 86),(R Z7423 u92 92),Z562⟩,⟨Z1503,Z5016,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5869,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,Z4508,(R (R Z7678 u92 92) u108 108),Z722⟩,⟨Z1788,Z5189,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6096,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3517,(R (R Z6905 u82 82) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R Z7067 u83 83),(R u1 Z100 1)⟩,⟨Z1083,(R Z4786 u86 86),Z1083,Z1083⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5541 u90 90),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z2991 u42 42),Z6410,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z4080,(R (R Z7228 u82 82) u92 92),(R u88 Z382 88)⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z2260,Z5747,Z2260,Z2260⟩,⟨Z3210,(R Z6654 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4356,Z7485,(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1519,Z5053,Z1519,Z1519⟩,⟨(R u49 Z2512 49),(R (R Z5966 u68 68) u83 83),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3300 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4560,Z7708,(R u79 Z748 79)⟩,⟨Z1820,(R Z5346 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2743 113),Z6132,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3564,Z6936,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3878,(R Z7109 u92 92),Z194⟩,⟨(R u88 Z1158 88),(R Z4822 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R Z5584 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6472 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4128 u86 86),(R (R Z7252 u82 82) u108 108),(R u65 Z452 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4956,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2342,Z5782,Z2342,Z2342⟩,⟨Z3227,Z6694,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z660 79),(R Z4408 u90 90),Z7591,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5103 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R (R Z6834 u68 68) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),Z4638,Z7746,(R u15 Z765 15)⟩,⟨Z1913,(R Z5374 u86 86),Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6170 u82 82) u83 83),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3616,(R Z6973 u92 92),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,Z6999,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,Z7813,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5417 u86 86),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u116 Z2896 116),(R Z6226 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u38 Z263 38),Z4006,Z7151,(R u38 Z263 38)⟩,⟨Z1256,Z4863,Z1256,Z1256⟩,⟨(R (R u106 Z2185 106) u108 108),Z5653,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3126 63),Z6546,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4254 u86 86),(R (R (R Z7338 u83 83) u92 92) u108 108),(R u15 Z519 15)⟩,⟨Z1479,Z4989,Z1479,Z1479⟩,⟨(R u106 Z2381 106),Z5854,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z6737 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4466,(R (R Z7647 u92 92) u108 108),Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5155,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6062,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3460,Z6886,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7036,(R u1 Z42 1)⟩,⟨Z1046,Z4746,Z1046,Z1046⟩,⟨(R Z2028 u104 104),(R Z5518 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6298,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R Z7201 u82 82),(R u79 Z328 79)⟩,⟨Z1295,Z4894,Z1295,Z1295⟩,⟨(R Z2236 u108 108),Z5715,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3188,(R Z6584 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z579,(R Z4308 u86 86),(R Z7433 u92 92),Z579⟩,⟨Z1507,Z5020,Z1507,Z1507⟩,⟨Z2454,Z5879,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4522,(R Z7684 u92 92),(R u15 Z730 15)⟩,⟨Z1798,(R (R Z5327 u86 86) u90 90),Z1798,Z1798⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6104 u82 82),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3528,(R Z6909 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7077 u108 108),(R u65 Z127 65)⟩,⟨Z1093,(R Z4791 u86 86),Z1093,Z1093⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5549 u90 90),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3002,Z6435,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),Z4100,(R (R Z7236 u82 82) u92 92),(R u1 Z414 1)⟩,⟨Z1341,Z4920,Z1341,Z1341⟩,⟨(R Z2264 u42 42),Z5762,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3215,Z6666,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4364,(R Z7569 u92 92),(R u15 Z621 15)⟩,⟨Z1536,(R Z5073 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R (R Z5984 u68 68) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z6817 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),Z4576,(R Z7726 u108 108),(R u79 Z752 79)⟩,⟨Z1827,(R Z5352 u86 86),Z1827,Z1827⟩,⟨Z2753,Z6147,Z2753,Z2753⟩,⟨Z3575,(R Z6941 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3882,(R Z7114 u92 92),(R u1 Z207 1)⟩,⟨(R Z1181 u83 83),Z4827,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2115 106),Z5598,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R Z6478 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z470,Z4138,(R Z7257 u82 82),Z470⟩,⟨Z1397,(R Z4966 u90 90),Z1397,Z1397⟩,⟨Z2347,Z5786,Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z6699,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z679,(R Z4418 u90 90),Z7604,Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5114 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6023 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R Z6839 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z785 79),Z4678,(R Z7761 u108 108),(R u79 Z785 79)⟩,⟨(R Z1920 u102 102),(R Z5379 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6182 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R Z6978 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3726,Z7008,(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4724,(R Z7848 u108 108),(R Z887 u20 20)⟩,⟨(R u38 Z1943 38),(R Z5430 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2917 49),(R Z6232 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z284,Z4018,(R Z7166 u108 108),Z284⟩,⟨Z1274,Z4867,Z1274,Z1274⟩,⟨Z2189,Z5683,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6552 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4262 u86 86),(R Z7351 u83 83),(R u79 Z543 79)⟩,⟨Z1494,Z5006,Z1494,Z1494⟩,⟨Z2390,Z5858,Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R (R Z6743 u68 68) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,Z4476,(R Z7652 u92 92),Z714⟩,⟨(R Z1736 u42 42),Z5169,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2679 116),Z6072,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7042 u82 82),(R u65 Z66 65)⟩,⟨Z1065,Z4750,Z1065,Z1065⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5526 u90 90),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2965,Z6327,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4062,(R Z7218 u82 82),(R u79 Z341 79)⟩,⟨Z1299,Z4898,Z1299,Z1299⟩,⟨Z2241,Z5728,Z2241,Z2241⟩,⟨Z3198,Z6608,Z3198,Z3198⟩⟩,⟨⟨Z585,Z4322,Z7444,Z585⟩,⟨Z1511,Z5033,Z1511,Z1511⟩,⟨(R (R Z2501 u104 104) u108 108),Z5947,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4538,Z7691,(R u15 Z737 15)⟩,⟨Z1809,(R (R Z5334 u86 86) u90 90),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6118,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R Z6915 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z152,Z3863,Z7096,Z152⟩,⟨(R Z1097 u24 24),(R Z4796 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 Z2049 40),(R Z5564 u90 90),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3013 u90 90),(R Z6450 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4110,(R Z7242 u82 82),(R u65 Z434 65)⟩,⟨Z1355,(R Z4942 u86 86),Z1355,Z1355⟩,⟨Z2314,Z5766,Z2314,Z2314⟩,⟨Z3219,Z6672,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z645 79),(R Z4376 u90 90),(R Z7574 u92 92),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),(R Z5078 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2529 113),(R Z5995 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R (R (R Z6824 u68 68) u92 92) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),Z4580,Z7733,(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),(R Z5362 u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2771,Z6154,Z2771,Z2771⟩,⟨Z3591,(R Z6959 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3886,Z7120,(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),Z4836,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2167 106),Z5605,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3068,(R Z6492 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z482 u42 42),Z4152,(R Z7268 u82 82),(R Z482 u42 42)⟩,⟨Z1404,(R Z4974 u90 90),Z1404,Z1404⟩,⟨Z2352,Z5824,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z6713 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,Z4426,(R Z7626 u108 108),Z690⟩,⟨Z1629,Z5127,Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z6028 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R (R Z6851 u68 68) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z789 79),Z4686,(R Z7771 u108 108),(R u79 Z789 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5394 u86 86),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2837 127),(R Z6190 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,Z6983,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z6990,(R u1 Z9 1)⟩,⟨(R u79 Z794 79),Z4698,(R Z7787 u108 108),(R u79 Z794 79)⟩,⟨(R u38 Z1932 38),(R Z5408 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z6200 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3990,Z7128,(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),Z4851,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2172 106),Z5630,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3095 u52 52),Z6519,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u106 Z492 106),Z4176,(R Z7289 u82 82),(R u106 Z492 106)⟩,⟨Z1447,Z4980,Z1447,Z1447⟩,⟨(R u38 Z2363 38),Z5830,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3247 63),(R Z6721 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4450,(R (R Z7638 u92 92) u108 108),Z695⟩,⟨(R u88 Z1652 88),Z5144,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2572 113),Z6042,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R (R Z6869 u68 68) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7022 u108 108),Z35⟩,⟨Z936,(R Z4735 u86 86),Z936,Z936⟩,⟨Z1990,Z5503,Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R Z6254 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4034,(R Z7189 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1287,Z4881,Z1287,Z1287⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨(R u127 Z3162 127),Z6563,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4290 u86 86),Z7419,(R u79 Z555 79)⟩,⟨Z1500,Z5011,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5864,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,Z4500,(R Z7663 u92 92),Z719⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6088,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3496,(R (R Z6901 u82 82) u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R Z7051 u82 82),(R u1 Z89 1)⟩,⟨Z1075,Z4764,Z1075,Z1075⟩,⟨(R u40 Z2038 40),(R Z5538 u90 90),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2986 u42 42),(R Z6402 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z353,Z4074,(R Z7225 u82 82),Z353⟩,⟨Z1304,Z4903,Z1304,Z1304⟩,⟨Z2251,Z5741,Z2251,Z2251⟩,⟨Z3203,Z6623,Z3203,Z3203⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4346,Z7477,(R (R Z614 u92 92) u108 108)⟩,⟨Z1516,Z5047,Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z5960 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4548,Z7699,(R u79 Z745 79)⟩,⟨Z1817,(R (R Z5339 u86 86) u90 90),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6128,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,Z6933,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3874,Z7106,(R Z165 u20 20)⟩,⟨Z1142,(R Z4813 u90 90),Z1142,Z1142⟩,⟨(R Z2104 u42 42),(R Z5579 u90 90),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3035 63),(R Z6460 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4125 u86 86),(R Z7248 u82 82),(R u65 Z447 65)⟩,⟨Z1366,(R Z4949 u86 86),Z1366,Z1366⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨Z3224,(R Z6686 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),(R Z4402 u90 90),Z7586,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5086 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6008 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z6830 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z4628,Z7742,(R u15 Z762 15)⟩,⟨Z1897,(R Z5370 u86 86),Z1897,Z1897⟩,⟨(R Z2801 u86 86),Z6166,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3613,Z6970,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,Z6995,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4710,Z7807,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5414 u86 86),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6214 u82 82) u108 108),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u38 Z256 38),Z3998,Z7137,(R u38 Z256 38)⟩,⟨Z1241,Z4857,Z1241,Z1241⟩,⟨(R u106 Z2182 106),Z5649,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u116 Z3108 116),Z6539,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z506 u90 90),Z4184,(R (R Z7320 u83 83) u92 92),(R Z506 u90 90)⟩,⟨Z1470,Z4986,Z1470,Z1470⟩,⟨Z2377,Z5834,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z6733 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z703,Z4460,(R Z7643 u92 92),Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6056 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z6880 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7029 u108 108),(R u1 Z39 1)⟩,⟨Z1023,Z4741,Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z5510 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6286 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4045,(R (R Z7197 u82 82) u108 108),(R u15 Z317 15)⟩,⟨Z1292,Z4891,Z1292,Z1292⟩,⟨Z2230,Z5712,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z6572,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R Z4300 u86 86),(R (R Z7429 u92 92) u108 108),Z565⟩,⟨Z1504,Z5017,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z723,Z4510,(R (R Z7680 u92 92) u108 108),Z723⟩,⟨Z1789,Z5190,Z1789,Z1789⟩,⟨(R u116 Z2690 116),Z6098,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3521,(R Z6906 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,Z7069,(R u1 Z101 1)⟩,⟨Z1084,(R Z4787 u86 86),Z1084,Z1084⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5545 u90 90),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2992,Z6426,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z393 88),Z4084,(R (R Z7229 u82 82) u92 92),(R u88 Z393 88)⟩,⟨Z1308,Z4911,Z1308,Z1308⟩,⟨Z2261,Z5748,Z2261,Z2261⟩,⟨Z3211,(R Z6655 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4358,Z7488,Z618⟩,⟨Z1520,Z5054,Z1520,Z1520⟩,⟨(R u49 Z2515 49),(R Z5978 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3316,(R Z6807 u68 68),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z749 79),Z4568,Z7711,(R u79 Z749 79)⟩,⟨Z1822,(R Z5348 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6136,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z6937,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3879,(R Z7110 u92 92),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z4823 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R Z5585 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R (R Z6474 u92 92) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4130,(R Z7253 u82 82),Z455⟩,⟨(R Z1390 u92 92),Z4960,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,Z5783,Z2343,Z2343⟩,⟨Z3228,Z6695,Z3228,Z3228⟩⟩,⟨⟨Z669,(R Z4410 u90 90),Z7596,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5104 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z6835 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z766 15),Z4644,Z7757,(R u15 Z766 15)⟩,⟨Z1917,(R Z5376 u86 86),Z1917,Z1917⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6172 u82 82) u83 83),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3617,(R Z6974 u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7001,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4718,Z7817,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5420 u90 90),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6228 u82 82),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u38 Z267 38),Z4008,Z7162,(R u38 Z267 38)⟩,⟨Z1259,Z4864,Z1259,Z1259⟩,⟨(R (R u106 Z2186 106) u108 108),Z5662,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3127 63),Z6547,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4258 u86 86) u90 90),(R (R Z7341 u83 83) u92 92),(R u15 Z530 15)⟩,⟨Z1480,Z4992,Z1480,Z1480⟩,⟨Z2384,Z5855,Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z6738 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z709,Z4468,(R Z7648 u92 92),Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6063,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,Z6888,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R Z7038 u82 82),(R u1 Z43 1)⟩,⟨Z1048,Z4747,Z1048,Z1048⟩,⟨Z2029,(R Z5519 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6302 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4050,(R (R Z7215 u82 82) u92 92),(R u79 Z331 79)⟩,⟨Z1296,Z4895,Z1296,Z1296⟩,⟨(R Z2237 u108 108),Z5716,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,Z6588,Z3194,Z3194⟩⟩,⟨⟨Z580,(R Z4310 u86 86),(R Z7439 u108 108),Z580⟩,⟨Z1508,Z5030,Z1508,Z1508⟩,⟨(R u40 Z2465 40),(R Z5907 u92 92),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3273 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4524,(R Z7687 u92 92),(R u15 Z731 15)⟩,⟨Z1799,(R (R Z5328 u86 86) u90 90),Z1799,Z1799⟩,⟨(R u116 Z2694 116),(R Z6106 u83 83),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3531,(R Z6911 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,Z7080,(R u65 Z129 65)⟩,⟨Z1094,(R Z4793 u86 86),Z1094,Z1094⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5550 u90 90),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u106 Z3003 106),Z6442,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4104,(R (R Z7237 u82 82) u92 92),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z4938 u86 86) u90 90),Z1343,Z1343⟩,⟨(R Z2266 u42 42),Z5763,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3216,Z6667,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z622 15),Z4366,(R Z7570 u92 92),(R u15 Z622 15)⟩,⟨Z1542,(R (R Z5074 u86 86) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2526 113),(R Z5990 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R (R Z6818 u68 68) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z753 79),Z4577,Z7728,(R u79 Z753 79)⟩,⟨(R u40 Z1829 40),(R Z5353 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u38 Z2767 38),Z6148,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3578,Z6942,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3883,(R Z7116 u92 92),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4832,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2116 106),Z5600,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z6487 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,Z4142,(R Z7259 u82 82),Z471⟩,⟨Z1398,(R Z4968 u90 90),Z1398,Z1398⟩,⟨Z2348,Z5787,Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z6710,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,(R Z4419 u90 90),(R Z7607 u108 108),Z682⟩,⟨Z1606,Z5116,Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R Z6025 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R (R Z6843 u68 68) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z786 79),Z4680,(R Z7762 u108 108),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R Z5380 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2824 63),(R Z6184 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3632,(R Z6980 u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3729,Z7010,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),Z4726,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1944 38),Z5469,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),(R Z6242 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4026,Z7172,(R Z294 u86 86)⟩,⟨(R Z1282 u90 90),Z4877,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,Z5684,Z2191,Z2191⟩,⟨(R u127 Z3151 127),Z6554,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4266 u86 86),(R Z7352 u83 83),(R u79 Z544 79)⟩,⟨Z1495,Z5007,Z1495,Z1495⟩,⟨(R u106 Z2393 106),Z5859,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3259 127),(R Z6746 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,Z4490,(R (R Z7655 u92 92) u108 108),Z715⟩,⟨(R u106 Z1752 106),Z5178,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6078,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7043 u82 82),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),(R Z4752 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5528 u90 90),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2972,(R Z6330 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z343 79),Z4064,(R Z7219 u82 82),(R u79 Z343 79)⟩,⟨Z1300,Z4899,Z1300,Z1300⟩,⟨Z2247,Z5729,Z2247,Z2247⟩,⟨Z3199,(R Z6610 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z588,Z4326,Z7447,Z588⟩,⟨Z1512,Z5034,Z1512,Z1512⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5954 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R Z6782 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4540,Z7693,(R u15 Z741 15)⟩,⟨Z1812,(R (R Z5335 u86 86) u90 90),Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z6120,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z6916 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z7097,Z159⟩,⟨(R Z1098 u24 24),(R Z4797 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 Z2050 40),(R Z5573 u90 90),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3018,(R Z6452 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4114,(R (R Z7243 u82 82) u108 108),(R u65 Z437 65)⟩,⟨Z1356,(R Z4944 u86 86),Z1356,Z1356⟩,⟨Z2317,Z5774,Z2317,Z2317⟩,⟨Z3220,(R Z6674 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z646 79),(R Z4378 u90 90),(R Z7576 u92 92),(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),(R Z5080 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2530 113),(R Z5996 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R (R Z6825 u68 68) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z758,Z4582,Z7735,Z758⟩,⟨(R u116 Z1847 116),(R Z5363 u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u38 Z2773 38),Z6156,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3593,Z6960,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3911 u86 86),(R Z7123 u108 108),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),Z4837,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),Z5606,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3071,Z6494,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u42 42),Z4168,(R Z7270 u82 82),(R Z483 u42 42)⟩,⟨Z1406,(R Z4975 u90 90),Z1406,Z1406⟩,⟨(R u38 Z2356 38),Z5825,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3239 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,Z4428,Z7629,Z691⟩,⟨(R Z1630 u24 24),Z5128,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),Z6030,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R Z6854 u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z790 79),Z4688,Z7774,(R u79 Z790 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5395 u86 86),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2840 127),(R Z6192 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,Z6984,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31329 ok31329)
