import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 8560136020396645777450) (lf 57349)) (node (lf 15369281669) (lf 819738698689380376) (lf 15369281669) (lf 15369281669)) (node (lf 11658900736126696652828) (lf 1116998268757835840) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 68727060930637) (lf 8707691939896383438856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11342520455) (lf 3375485) (lf 8560235107285029503032) (lf 11342520455)) (node (lf 90067113590792198824411146) (lf 7822239228152575868956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 909832137216704520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9298276040563618513108) (lf 8707628891700623392780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 981891932425502760) (lf 1044950569250947154) (lf 1220629)) (node (lf 63225878470707) (lf 9150539916047970631720) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711868569) (lf 860290894329774122) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419804) (lf 9002812830075578630164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023607) (lf 138546787516460) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 1062977068226936936) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 846766894463025188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597575) (lf 3490135) (lf 9003074050948594499626) (lf 1597575)) (node (lf 127005875314855) (lf 7084369463003828371480) (lf 127005875314855) (lf 127005875314855)) (node (lf 516143) (lf 9150566950839874437184) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 7453376393276635529224) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 878294296514854936) (lf 8707755018878469062716) (lf 13624254603)) (node (lf 7315234859) (lf 9150449837458353291292) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 945860934504169484) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 8560136003903971360780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295441557) (lf 116561319460908) (lf 14295441557) (lf 14295441557)) (node (lf 16443187379) (lf 1135002771930857516) (lf 16443187379) (lf 16443187379)) (node (lf 137453652033690) (lf 1044940128856637490) (lf 137453652033690) (lf 137453652033690)) (node (lf 2056439) (lf 891794094777991188) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 13086867532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 101717107875993) (lf 9298023799943902789678) (lf 101717107875993) (lf 101717107875993)) (node (lf 16040927463) (lf 6936642379230459625480) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 8560181053094384680996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 9002902918560800620594) (lf 4630683653)) (node (lf 7046766631) (lf 83570400526360) (lf 7046766631) (lf 7046766631)) (node (lf 680003) (lf 136347495825486) (lf 680003) (lf 680003)) (node (lf 8255332403) (lf 6051198665889813790732) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 107212585173016) (lf 1044943972181000260) (lf 10537246853)) (node (lf 59927477723149) (lf 981877083783659560) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 1044940126843371540) (lf 1744981) (lf 1744981)) (node (lf 136905641238713) (lf 1044912086343974924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429659287) (lf 878307492130979886) (lf 14429659287) (lf 14429659287)) (node (lf 16443023509) (lf 1116994970222805036) (lf 16443023509) (lf 16443023509)) (node (lf 778319) (lf 945860937725395004) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 945837291782946836) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 116555749425219) (lf 270359) (lf 270359)) (node (lf 67624059232307) (lf 864791189248278582) (lf 67624059232307) (lf 67624059232307)) (node (lf 7584161833) (lf 738665111853760520) (lf 7584161833) (lf 7584161833)) (node (lf 3326259) (lf 801731997700866086) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 909828284765208632) (lf 9597689991)) (node (lf 101716168319113) (lf 819740897712635932) (lf 101716168319113) (lf 101716168319113)) (node (lf 4765294601) (lf 105015709261880) (lf 4765294601) (lf 4765294601)) (node (lf 13724918087124272316500) (lf 7305649320498383061004) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1155209) (lf 981891931620196380) (lf 7748542346939895201862) (lf 1155209)) (node (lf 3154485289) (lf 7084387486198430908456) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 1062954526426628132) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 6567788569145960087572) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893333) (lf 878307492667850806) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 138546787221548) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 1044943978019749958) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 6936741473815424745508) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 138551552344176) (lf 303139) (lf 303139)) (node (lf 9224227824150619963546) (lf 1135007169977909302) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8255266891) (lf 7453250292487068925960) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 8707755006783841157158) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3440975) (lf 93464662933546) (lf 90119)) (node (lf 30239321546759) (lf 83568118562840) (lf 30239321546759) (lf 30239321546759)) (node (lf 12685107357) (lf 105560633098304) (lf 12685107357) (lf 12685107357)) (node (lf 110016824881924623630630956) (lf 7748479262460251439112) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 756688309476966532) (lf 3506557) (lf 1098979471933538360) (lf 756688309476966532)) (node (lf 102816082649227) (lf 837755297698627612) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625469003) (lf 1062954524547579912) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986798647) (lf 6936804511016068513804) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 1135014319756378152) (lf 9003056058540317540434) (lf 46731190542357)) (node (lf 12550856883) (lf 1116985074618597416) (lf 12550856883) (lf 12550856883)) (node (lf 2039961) (lf 945860936517435434) (lf 2039961) (lf 2039961)) (node (lf 114852675792886373586534460) (lf 7453313349478921994260) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 954868679756505152) (lf 14698111123) (lf 14698111123)) (node (lf 35737953443865) (lf 819750797209681966) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638241445) (lf 5460866824533992112136) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 846766896073637924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3473755) (lf 846774591044419634) (lf 1335443)) (node (lf 6715398561535624495238) (lf 9150404799263056248856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564847) (lf 9298276011418640646208) (lf 1564847) (lf 1564847)) (node (lf 16040943791) (lf 9002902895471056437256) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 783715955561054232) (lf 8707773033276978577468) (lf 13624369291)) (node (lf 33538124898317) (lf 9150539909450900865052) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 1098983321835044876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950943288) (lf 909804095509397516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295408773) (lf 10939662380) (lf 14295408773) (lf 14295408773)) (node (lf 12013838485) (lf 100060793061420) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605909) (lf 105015709040696) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 1044916484390289428) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 13087146060) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 95665028448302) (lf 12953526425) (lf 12953526425)) (node (lf 16040911047) (lf 7748299118475156291592) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 8560199067492894195748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 1044932977064902706) (lf 11074084997)) (node (lf 7046766629) (lf 954846691403137048) (lf 7046766629) (lf 7046766629)) (node (lf 5704884293) (lf 1135023662652325972) (lf 5704884293) (lf 5704884293)) (node (lf 16443662547) (lf 6936642381429482881036) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 89620667007004) (lf 1044946171204288580) (lf 5301723147)) (node (lf 7449468967) (lf 6862972514117985091624) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158341) (lf 860280998322323492) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 9003074034455920082956) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 954858789453594670) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476094877844) (lf 954868679756480556) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 827459) (lf 1098983325056270396) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 1098959680724238356) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 981902379597906006) (lf 188431) (lf 188431)) (node (lf 94905178124558541550665754) (lf 9150449851752004452406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904835899561) (lf 6789149491433807593480) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 8560118003799113007142) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 1062950674377506872) (lf 11208351879)) (node (lf 828755251310133384) (lf 85767141818396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 180324605132808) (lf 860264503768612872) (lf 180324605132808) (lf 180324605132808)) (node (lf 16712114419) (lf 9002749775282748817420) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 92369915838504) (lf 945864779573641286) (lf 5570207763)) (node (lf 7583686697) (lf 864783492532666408) (lf 7583686697) (lf 7583686697)) (node (lf 14430134471) (lf 860285396503117862) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 765693305077186580) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 981891933365026870) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 138546787237932) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 945866985240674378) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 8560054952304818077732) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 35738222026781) (lf 864793390553235514) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 801715505026449416) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 9003056034351061729318) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 7453376411968333201450) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 83570400264216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980123837) (lf 954868681635692608) (lf 16980123837) (lf 16980123837)) (node (lf 110016824881924623227781164) (lf 9002857859474782650376) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2885804043) (lf 3408255) (lf 909830483788464188) (lf 2885804043)) (node (lf 837765199679471754) (lf 9150422815860589019164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458639373) (lf 860278797688422412) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130775) (lf 828739303424589836) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 102265520603180) (lf 9003074085033454960744) (lf 86321931657363)) (node (lf 16308986035) (lf 864786790262095916) (lf 16308986035) (lf 16308986035)) (node (lf 67626206978123) (lf 1098983323848310826) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105000128748) (lf 8707691946493453205524) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8043618171440365453450) (lf 105560632983587) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11511056563710617518104) (lf 837765195719196718) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1099008067021611172) (lf 6936606350433440595976) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3309861) (lf 891802890871013412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3318163) (lf 9002857882564526833714) (lf 872488965)) (node (lf 8486322024707295297670) (lf 864774696439644184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241696) (lf 1135023662652096588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8657969261) (lf 945830694713180168) (lf 8657969261) (lf 8657969261))) (node (node (lf 42333143932939) (lf 89620398833688) (lf 1062952873400959036) (lf 42333143932939)) (node (lf 3020201997) (lf 783718697226567720) (lf 3020201997) (lf 3020201997)) (node (lf 133605361361107) (lf 860285395295158292) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710125199416) (lf 1098955282677530636) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910023) (lf 136350381572140) (lf 1677910023) (lf 1677910023)) (node (lf 12685090965) (lf 100063074762796) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605853) (lf 105015709237304) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 7748524305053594992660) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 117660831105102) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 963865985285799982) (lf 16711622809) (lf 16711622809)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 1044925280483508260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3342701) (lf 9003056040948131495986) (lf 1105927)) (node (lf 7046897705) (lf 1116976278525575192) (lf 7046897705) (lf 7046897705)) (node (lf 6912860231) (lf 1135026961187209306) (lf 6912860231) (lf 6912860231)) (node (lf 16846315731) (lf 8559955859918876213260) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171595) (lf 878301993364799516) (lf 1062964968028782660) (lf 1171595)) (node (lf 96218744414351) (lf 7895990182247599030312) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 860290893927120932) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 6789140490831622602772) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796967) (lf 1116998268757737516) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 12818546756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457291) (lf 6789149506826970382372) (lf 3457291) (lf 3457291))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 1564827) (lf 1564827)) (node (lf 138001394393259) (lf 100063074943030) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117020816129425576) (lf 747672311108517896) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506491) (lf 7453331373773036159014) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 891813887463702584) (lf 13356032135)) (node (lf 1044936279962468488) (lf 85769423519772) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 58829174317131) (lf 738665112055087112) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104933028069) (lf 8707610877302113878028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 878301994170105896) (lf 1098987168514932806) (lf 12013707411)) (node (lf 7583834157) (lf 8043645199630836695080) (lf 7583834157) (lf 7583834157)) (node (lf 14430036119) (lf 909832139229970470) (lf 14430036119) (lf 14430036119)) (node (lf 68727732019293) (lf 8707628896098669903892) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 828746454143238280) (lf 878307492936286266) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 1117009263874179116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 115461539463250) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 9002812838871671652388) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 756688303235072024) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 9150539925943575281722) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 9002812823478508863496) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 828755794488393770) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 8707773023381373927466) (lf 1597573)) (node (lf 100617059377319) (lf 7084333434206809341976) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 963875880890449984) (lf 1564735) (lf 1564735)) (node (lf 16913375466) (lf 74772965261320) (lf 16913375466) (lf 16913375466))) (node (node (lf 80396297311661228071944203) (lf 3539327) (lf 1062952873400762428) (lf 80396297311661228071944203)) (node (lf 8633913991695749628042) (lf 7822284264148849655836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601103884) (lf 860290892316508172) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781943) (lf 7305757406889440149516) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 13086851116) (lf 14295408787) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 963865983540641836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 891817741525762098) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104597409980) (lf 846758099980615700) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 33537050976269) (lf 1116999922857476160) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622839) (lf 7896071250339426730030) (lf 16711622839) (lf 16711622839)) (node (lf 7449927719) (lf 8559919828922833928200) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 1044925280483311652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1044932977064706098) (lf 1409392645)) (node (lf 22542605918217) (lf 864774698855563288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 138546787516492) (lf 1597507) (lf 1597507)) (node (lf 8255348851) (lf 1098953083654471688) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887797121271134789642) (lf 963859940656201752) (lf 9003074060844199149628) (lf 9887797121271134789642)) (node (lf 7315234829) (lf 92364077367336) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 891817739512496148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 9002902897670079692812) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 5838921751) (lf 5838921751)) (node (lf 16443187349) (lf 102259682132012) (lf 16443187349) (lf 16443187349)) (node (lf 68725718491165) (lf 105015977476156) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 909808494763917332) (lf 8657969217) (lf 8657969217))) (node (node (lf 103364630364308) (lf 138551552344142) (lf 103364630364308) (lf 103364630364308)) (node (lf 136901614182553) (lf 7822257256844736544822) (lf 136901614182553) (lf 136901614182553)) (node (lf 7047274537) (lf 6789140484234552836104) (lf 7047274537) (lf 7047274537)) (node (lf 3195187) (lf 9003056033251550101540) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 846777891189915704) (lf 4764852231)) (node (lf 128104447402149) (lf 7084306414808068325404) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661100425350) (lf 105014367084580) (lf 117661100425350) (lf 117661100425350)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 107212853313564) (lf 134148203970628) (lf 11745222791)) (node (lf 855780147877691534) (lf 7084369471799921393704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916693) (lf 945860936114782244) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 738671708923527188) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 1116988376039227438) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855654) (lf 117653516156972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876163) (lf 909835989198389318) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))) (node (node (lf 104463940632718) (lf 1135026965952036954) (lf 104463940632718) (lf 104463940632718)) (node (lf 138001260044443) (lf 9150539923744552026166) (lf 138001260044443) (lf 138001260044443)) (node (lf 8255283307) (lf 6789167505832317108232) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 91265639677990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677795333) (lf 3506553) (lf 909828285973217336) (lf 1677795333)) (node (lf 32438613270539) (lf 7084333436405832597532) (lf 32438613270539) (lf 32438613270539)) (node (lf 99740291233316286277107722) (lf 860288693024784392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104664461525) (lf 765688907030675468) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013756563) (lf 107213658619944) (lf 1044946171204436042) (lf 12013756563)) (node (lf 1369155863667130408) (lf 92366493548584) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16711868629) (lf 1062954526560845862) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366109) (lf 7453286327881157722132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 1135024762163740716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 127556167467100) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 7453313358275015016484) (lf 3490077) (lf 3490077))) (node (node (lf 10773348921001831055364) (lf 7822176175558769311768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68723570745373) (lf 954868679756578880) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224444023324234301610) (lf 7453313342881852227592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490121) (lf 8560118005998136262698) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 8707709972986590625834) (lf 90117)) (node (lf 1026913085091496068) (lf 837753097467297816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953559227) (lf 1135012667535753280) (lf 12953559227) (lf 12953559227)) (node (lf 68727060930605) (lf 846751501300236296) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268778629) (lf 3391869) (lf 9002956965054864048184) (lf 10268778629)) (node (lf 90068884532267570048622626) (lf 819740901605031964) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132458688581) (lf 945860934235734024) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023543) (lf 801717704049704972) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 92369916395560) (lf 1062964968028864594) (lf 15944596496403)) (node (lf 11289668611578869858322) (lf 9298113868637915480104) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2040021) (lf 846770194809847850) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672658419772) (lf 6936804515414115024916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 105564055633984) (lf 12550643867) (lf 12550643867)) (node (lf 31339772715033) (lf 1135043453861691436) (lf 31339772715033) (lf 31339772715033)) (node (lf 6778560549) (lf 1062977062656868447) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 7305757420083579682852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3539287) (lf 828760192534904882) (lf 1204363)) (node (lf 127004935774343) (lf 819738700165857304) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581247) (lf 9298140903429819285568) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 891787499184635912) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 89620398571544) (lf 9002902924058358759484) (lf 11476787339)) (node (lf 33538124898341) (lf 9298023790048298139676) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 105012756447244) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393785) (lf 8707709956493916209164) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537312389) (lf 117660831105068) (lf 10537312389) (lf 10537312389)) (node (lf 12685041829) (lf 837769590141796396) (lf 12685041829) (lf 12685041829)) (node (lf 137453651968154) (lf 1062954527366152242) (lf 137453651968154) (lf 137453651968154)) (node (lf 2056431) (lf 909808493555908628) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 116561319460940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136901614297257) (lf 95665028431918) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577798375) (lf 666607516205088776) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 8707755005684329529380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 9002920932959310135346) (lf 4630814725)) (node (lf 57727112241161) (lf 1116976278525280280) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 138546787516494) (lf 1630403) (lf 1630403)) (node (lf 7718199347) (lf 6272559594774731063308) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 1116999920173121560) (lf 1062958370958917700) (lf 85771370446980)) (node (lf 1433647) (lf 92366493286440) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1062954525352886292) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114361) (lf 1062926485121892364) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159251) (lf 95668450983982) (lf 12282159251) (lf 12282159251)) (node (lf 846777896962130068) (lf 1135009369000722476) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 843877) (lf 105015977672764) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 116561319690324) (lf 270351) (lf 270351)) (node (lf 32439015923739) (lf 7822284278442500816950) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032745) (lf 8560027915313891016712) (lf 8121032745) (lf 8121032745)) (node (lf 3359031) (lf 9002812839971183280166) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 945857082321043512) (lf 10134560903)) (node (lf 128105521160357) (lf 837755296490553372) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047012361) (lf 12818571332) (lf 7047012361) (lf 7047012361)) (node (lf 13724936101522781798484) (lf 738667310877016076) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9530605704) (lf 107212853608476) (lf 909835982554611782) (lf 9530605704)) (node (lf 4362461229) (lf 7822257249148155150376) (lf 4362461229) (lf 4362461229)) (node (lf 12617996332616565440534) (lf 1062939679261450276) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250203) (lf 747678906567671828) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462601) (lf 107214598144054) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 116553870327852) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 1062958370958917695) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 765702101170208804) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 9224227823600260169882) (lf 864793388137316410) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266859) (lf 8560054936911655288840) (lf 8255266859) (lf 8255266859)) (node (lf 3506497) (lf 9002902911963730853926) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 1044928579018194986) (lf 155655)) (node (lf 56628540153895) (lf 954846689523761176) (lf 56628540153895) (lf 56628540153895)) (node (lf 16980091067) (lf 1116998268757852224) (lf 16980091067) (lf 16980091067)) (node (lf 110016382146554406048989228) (lf 846751502910849032) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1138699) (lf 3539325) (lf 8707908139066776682552) (lf 1138699)) (node (lf 129205167055019) (lf 837755297832845340) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688525) (lf 1098983321566609416) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 828739301813977100) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 95668450738220) (lf 1062977062656868444) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 1134999473396514856) (lf 12282388627) (lf 12282388627)) (node (lf 136353804877976) (lf 105014769713194) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067245805) (lf 7748461254658811691028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 954870336271843392) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023593) (lf 9150404811357684154414) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443613413) (lf 6051162634893771505672) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 8560136017098110894116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3490139) (lf 846774592655032370) (lf 1597587)) (node (lf 8486322024707362447522) (lf 7084387477402337886232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 7516831820) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 909801897694150664) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 8560235109484052758588) (lf 13624500363)) (node (lf 59927477723179) (lf 9298113862040845713436) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 860277698713649172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 76971988516876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7822122132367603810436) (lf 7516741676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443138213) (lf 954863182198259756) (lf 16443138213) (lf 16443138213)) (node (lf 51133398294557) (lf 891817741928415288) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 1062930883168206868) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 136352529055820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711688377) (lf 954858786031042606) (lf 16711688377) (lf 16711688377)) (node (lf 16040911015) (lf 666607517815701512) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 8707773020082839044132) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 1062947375842820146) (lf 10000375941)) (node (lf 31338833158153) (lf 9150539907251877609496) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 1117010363386036310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443662515) (lf 666609715228344332) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 107212853051420) (lf 1062960569982206020) (lf 3154239495)) (node (lf 25841409253391) (lf 7084333443002902364200) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 860285396368900132) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 6125057704176870785044) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 954858784151855150) (lf 14429905047) (lf 14429905047)) (node (lf 1098981675118133396) (lf 963875879145439276) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 876647) (lf 108864469516356) (lf 876647) (lf 876647)) (node (lf 3358983) (lf 8707908119275567382548) (lf 3358983) (lf 3358983))) (node (node (lf 86441664369572614215221262) (lf 117655261069347) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 94905178124558541550600218) (lf 9298023804341949300790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136355080093924) (lf 6936723444023752441864) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309881) (lf 8707691956389057855526) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 1098979471933341752) (lf 13355835527)) (node (lf 1044936279962468516) (lf 954848888547016732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 180326886850568) (lf 860268901815189512) (lf 180326886850568) (lf 180326886850568)) (node (lf 139104664576213) (lf 6936723446222775697420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570453523) (lf 107213658357800) (lf 8560235114981610897478) (lf 5570453523)) (node (lf 7583834159) (lf 864783492666884136) (lf 7583834159) (lf 7583834159)) (node (lf 16577650899) (lf 860288695038050342) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084845) (lf 7453250299084138692628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876937) (lf 107214598438966) (lf 10268876937) (lf 10268876937)) (node (lf 135801968418983) (lf 963886874261880876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 111063492952138) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 8707628904894762926116) (lf 3473689) (lf 3473689))) (node (node (lf 1368227) (lf 702645112269930520) (lf 1368227) (lf 1368227)) (node (lf 68723839311931) (lf 9150449853951027707962) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726091) (lf 801715506637062152) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 801734196724121642) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 8560181056392919564330) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 1116976278525018136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139101174472861) (lf 9150539929242110165056) (lf 139101174472861) (lf 139101174472861)) (node (lf 138554371817700) (lf 891787497708224520) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033287691) (lf 3441023) (lf 945859281344299068) (lf 5033287691)) (node (lf 1053944579064422562) (lf 9297996768450533867548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551661581) (lf 860280996711710732) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130743) (lf 8560117989505461846028) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 105564055535660) (lf 10268876947) (lf 10268876947)) (node (lf 102816619585683) (lf 95662612267052) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 860288695843356722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 9002839851673342902292) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1286173) (lf 105564055928896) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 864786791067549742) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 630578719186059272) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 909817289648930852) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 891810587452407858) (lf 1409359877)) (node (lf 1384489) (lf 864774696573861912) (lf 1384489) (lf 1384489)) (node (lf 106115624304824) (lf 117655261069388) (lf 106115624304824) (lf 106115624304824)) (node (lf 8657969257) (lf 9002956938666584981512) (lf 8657969257) (lf 8657969257))) (node (node (lf 42334217805837) (lf 107212584878104) (lf 1098981670956793916) (lf 42334217805837)) (node (lf 7315234853) (lf 819747494782402600) (lf 7315234853) (lf 7315234853)) (node (lf 133605361377491) (lf 860288693830090772) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 7453376395475658784780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 136352529055788) (lf 3691192343) (lf 3691192343)) (node (lf 16443220153) (lf 1116992771199516716) (lf 16443220153) (lf 16443220153)) (node (lf 68725718556749) (lf 1044940129259290680) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 891794096254402580) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 119859854393422) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288604825) (lf 1116988373153480750) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309873) (lf 1062939679261425700) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9003074055346641010738) (lf 2617319431)) (node (lf 7046766601) (lf 1134990677303492632) (lf 7046766601) (lf 7046766601)) (node (lf 5302181895) (lf 1135043453861691504) (lf 5302181895) (lf 5302181895)) (node (lf 16846315699) (lf 8707529812508821061644) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171591) (lf 837759151358033948) (lf 1098993765584617540) (lf 1171591)) (node (lf 131403384971431) (lf 783718701655769128) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 105014366863396) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266907) (lf 738671707312914452) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143619751945) (lf 981891932828155950) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 1135012667535654956) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892581) (lf 127556167467076) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 6936723459416915230756) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 102816351084699) (lf 1116992771199696950) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355080093864) (lf 8560036922513145774088) (lf 136355080093864) (lf 136355080093864)) (node (lf 3178813) (lf 8560136018197622521894) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 8560181064089500958776) (lf 7305658333200028598407)) (node (lf 1044936279962452104) (lf 1116978477548273692) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 58829979623499) (lf 860278797419986952) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980582645) (lf 9002758782482003574796) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 878304193193394216) (lf 8707908146763358076998) (lf 14161191059)) (node (lf 7583834153) (lf 864783494948585512) (lf 7583834153) (lf 7583834153)) (node (lf 16577650839) (lf 945860936248999974) (lf 16577650839) (lf 16577650839)) (node (lf 68727732019261) (lf 9002776801278559600660) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 107214866579514) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1135023662652096556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 1044950575089516626) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 6936804524210208047140) (lf 3391773) (lf 3391773))) (node (node (lf 10773096719422698307588) (lf 6420223625954293252120) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738221912093) (lf 9298140900131284402234) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250187) (lf 6936804508817045258248) (lf 16846250187) (lf 16846250187)) (node (lf 3375433) (lf 7305739408983605051434) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1062942977796309034) (lf 1138823)) (node (lf 96218610196615) (lf 7822203197156533583896) (lf 96218610196615) (lf 96218610196615)) (node (lf 532543) (lf 9150548936441364922432) (lf 532543) (lf 532543)) (node (lf 138554371817700) (lf 1044909887320522760) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9597722763) (lf 13086867491) (lf 1098981670956597308) (lf 9597722763)) (node (lf 3020251173) (lf 7896071240443822080028) (lf 3020251173) (lf 3020251173)) (node (lf 12322920488879339946054) (lf 105012756250636) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577650871) (lf 7453331359479384997900) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 10939383852) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685090995) (lf 981880382318559276) (lf 12685090995) (lf 12685090995)) (node (lf 138003407790235) (lf 909832140035276850) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 8560136008302017871892) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115288719529) (lf 8043645202929371578414) (lf 106115288719529) (lf 106115288719529)) (node (lf 7986798631) (lf 8707493781512778776584) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 1062939679261229092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 1062947375842623538) (lf 2483134469)) (node (lf 57727112241189) (lf 9150449835259330035736) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 1135043453861691468) (lf 565315) (lf 565315)) (node (lf 7852679251) (lf 8707908112678497615880) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017453136196747268) (lf 963877532842246168) (lf 909835981346619460) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 92364211585064) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929188018558074372242) (lf 909832138022010900) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456441) (lf 909804096717406220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893331) (lf 837765199141748782) (lf 10268893331) (lf 10268893331)) (node (lf 12684927125) (lf 102259816349740) (lf 12684927125) (lf 12684927125)) (node (lf 105181121517887267174711324) (lf 891817742196850748) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3162371) (lf 8560199058696801173524) (lf 3162371) (lf 3162371))) (node (node (lf 103364630364300) (lf 963886881576763476) (lf 103364630364300) (lf 103364630364300)) (node (lf 9150449853405433495704) (lf 9150422830154240180278) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8121032805) (lf 6936714436824497684488) (lf 8121032805) (lf 8121032805)) (node (lf 3227955) (lf 9003074047650059616292) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 8560136028093227171896) (lf 2617434119)) (node (lf 101716168335497) (lf 756690506821730332) (lf 101716168335497) (lf 101716168335497)) (node (lf 126457193447558) (lf 105014501302310) (lf 126457193447558) (lf 126457193447558)) (node (lf 68727597867093) (lf 6789140486433576091660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722761) (lf 107212853329948) (lf 1062977062656868420) (lf 9597722761)) (node (lf 1071961176664260774) (lf 7822239234749645635624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 105014367060004) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 8560027921910960783380) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 1135002774548742190) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 119852807847980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 945864778902454335) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 8707610890496253411364) (lf 3178773) (lf 3178773))) (node (node (lf 2214830105) (lf 136352529055856) (lf 2214830105) (lf 2214830105)) (node (lf 7010609527555859234970) (lf 9298113876334496874550) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742795) (lf 6936741458422261956616) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1044926379994939430) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751668233) (lf 3539321) (lf 8560199078488010473528) (lf 2751668233)) (node (lf 58827831877675) (lf 7822203199355556839452) (lf 58827831877675) (lf 58827831877675)) (node (lf 128657491845314) (lf 860290892048072712) (lf 128657491845314) (lf 128657491845314)) (node (lf 16980549861) (lf 7305676342096147333132) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 107213658636328) (lf 1062960569982353482) (lf 14161240211)) (node (lf 1369155863667114024) (lf 1134999473396219944) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14430150809) (lf 1098983323579875366) (lf 14430150809) (lf 14430150809)) (node (lf 68727329366077) (lf 7748434233061047418900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 1515577) (lf 119854284357676) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 129755190755420) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 8560118002699601379364) (lf 3522845) (lf 3522845))) (node (node (lf 10773348923200854310916) (lf 756688307798474776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11658630518499585654812) (lf 963875879145537600) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1941613) (lf 7748461248061741924360) (lf 1941613) (lf 1941613)) (node (lf 3539273) (lf 8707691958588081111082) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 9002857878166480322602) (lf 155653)) (node (lf 1368103) (lf 864774695634173976) (lf 1368103) (lf 1368103)) (node (lf 106115557187741) (lf 954868679756595264) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129722466349) (lf 7305757404690416893960) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11342520453) (lf 3416479) (lf 1044936275599786040) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 105012488011784) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 8707664920497642422284) (lf 8121147479) (lf 8121147479))) (node (node (lf 46730922074131) (lf 107213658914856) (lf 1098993765584699474) (lf 46730922074131)) (node (lf 11289920813158002606098) (lf 963862686750916648) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745049) (lf 105014769516586) (lf 1745049) (lf 1745049)) (node (lf 114852675792889672658288700) (lf 828743699860488212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 107215269232704) (lf 14698127515) (lf 14698127515)) (node (lf 66524279136297) (lf 7084369475098456277038) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906709733) (lf 1099005865245966440) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 7453331372673524531236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3359067) (lf 8560118010396182773810) (lf 1335435)) (node (lf 100617059360903) (lf 7822239225953552613400) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564859) (lf 1116998268758130752) (lf 1564859) (lf 1564859)) (node (lf 7449960495) (lf 8560181037701221892104) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 83567380365336) (lf 909830484996472892) (lf 13624270987)) (node (lf 24741897609229) (lf 1134992876326453276) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033483997203) (lf 1044940126306500620) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306077753) (lf 9002857861673805905932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670533) (lf 119857706909740) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685041813) (lf 864791188308672556) (lf 12685041813) (lf 12685041813)) (node (lf 1126020317460381850) (lf 1098983324385181746) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056383) (lf 945837291111743508) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 117660831105100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297241) (lf 1135002771931103278) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257863) (lf 7305577260705321746440) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 9002902910864219226148) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 8560235103986494619698) (lf 9463472261)) (node (lf 3825541157) (lf 1134990677303197720) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 963886876006727764) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 6567707499954620760076) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1098987168514752580) (lf 1171471)) (node (lf 3154468903) (lf 1116985074618040360) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045651) (lf 1098983322371915796) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712016057) (lf 8707908114877520871436) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642899) (lf 107214061273134) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520901284) (lf 105558217064492) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 876645) (lf 1044940129527726140) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1044916484390486036) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 1117009268907638868) (lf 221207) (lf 221207)) (node (lf 67623924949035) (lf 7896071254737473241142) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751488355205487820840) (lf 8707601867903835865096) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 6936804525309719674918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3228021) (lf 101161244327992) (lf 11208302727)) (node (lf 128104447385737) (lf 864776894657429532) (lf 128104447385737) (lf 128104447385737)) (node (lf 7046995977) (lf 12818571356) (lf 7046995977) (lf 7046995977)) (node (lf 13724936103172250566740) (lf 8560027917512914272268) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 8560199086184591867974) (lf 1204243)) (node (lf 7583686701) (lf 837761897184313384) (lf 7583686701) (lf 7583686701)) (node (lf 12618104422856248672278) (lf 1098983323445657636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893321) (lf 107214598160438) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 7516831788) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 1062958376529264710) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 7305676355290286866468) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 702645107706527768) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 864793388271534138) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 8707628889501600137224) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 8707773021182350671910) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 1062942977796112426) (lf 155659)) (node (lf 30239724199943) (lf 963853888912719896) (lf 30239724199943) (lf 30239724199943)) (node (lf 139100906021021) (lf 1135012667535769664) (lf 139100906021021) (lf 139100906021021)) (node (lf 110016824881924623630434348) (lf 8560136001704948105224) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 2885787659) (lf 3359103) (lf 9003056044246666379320) (lf 2885787659)) (node (lf 129204361715851) (lf 7822257242551085383708) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551710733) (lf 860268902083624972) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130803) (lf 7305739392490930634764) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 107214061027372) (lf 1099005860212703324) (lf 10182981044251920580612)) (node (lf 16308953267) (lf 819750793317302316) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 1044940128319766570) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 828743701471100948) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 963877535526600768) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023577) (lf 7084387489496965791790) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676901) (lf 6272523563778688778248) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 8707709969688055742500) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8560136024794692288562) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 837753101091291160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575929) (lf 981901273039798348) (lf 4362575929) (lf 4362575929)) (node (lf 131407344877742) (lf 8560199052099731406856) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7453250302387237781643) (lf 864780748853870616) (lf 8707809062073997606972) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1116978477548830748) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 860278798225293332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543863466164280) (lf 1044912086343778316) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 13087146028) (lf 1237015) (lf 1237015)) (node (lf 16443138197) (lf 963870381587218476) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605901) (lf 909832140437930040) (lf 68725718605901) (lf 68725718605901)) (node (lf 137455464202430) (lf 1098959680724041748) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 86322065875085) (lf 138551552344140) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416524441) (lf 9150539919346505515054) (lf 12416524441) (lf 12416524441)) (node (lf 16577781959) (lf 8559955857719852957704) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 945846087875969060) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3260781) (lf 1098976173398655026) (lf 11074117765)) (node (lf 57728185999397) (lf 963853890657894424) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 1135024762163953750) (lf 1630279) (lf 1630279)) (node (lf 16577880275) (lf 7453151215494289850380) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 783715955829489692) (lf 115454895603780) (lf 5301723143)) (node (lf 61026049810471) (lf 783718699239850024) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 860288694903832612) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 6272631656766815633428) (lf 8389615723) (lf 8389615723))) (node (node (lf 7896026202252887867526) (lf 954870335063883822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098981675520786580) (lf 981890277923356716) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 942183) (lf 111063492804676) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 117655261069379) (lf 1269911) (lf 1269911)) (node (lf 103916399648939) (lf 954863182198439990) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117020816129425576) (lf 747672309497905160) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 9002839861568947552294) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 7453376419664914595896) (lf 11208417415)) (node (lf 1044928033423917192) (lf 963856087935975452) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 180326886834184) (lf 738665109907603464) (lf 180326886834184) (lf 180326886834184)) (node (lf 16980549875) (lf 747674508521160716) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 1044943972181180486) (lf 10134659219)) (node (lf 4362444841) (lf 7822284270745919422504) (lf 4362444841) (lf 4362444841)) (node (lf 14430134423) (lf 860290894061338662) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084829) (lf 765693306687799316) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416393365) (lf 1135014320695902262) (lf 12416393365) (lf 12416393365)) (node (lf 135801968418967) (lf 981901273039798316) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929278100447367282850) (lf 1062960575552520266) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 9002776810074652622884) (lf 3490073) (lf 3490073))) (node (node (lf 1400995) (lf 9150287705672744402968) (lf 1400995) (lf 1400995)) (node (lf 33539064438813) (lf 9298023806540972556346) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726059) (lf 8560090965708674318344) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 9002812842170206535722) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 8707755008982864412714) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1134990677302935576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 9298113881832055013440) (lf 16980091037) (lf 16980091037)) (node (lf 138554371817700) (lf 909801896486141960) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885902347) (lf 3473791) (lf 103360267583548) (lf 2885902347)) (node (lf 1053937981793255562) (lf 864776895462899740) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468941) (lf 860285394758287372) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880279) (lf 8707691942095406694412) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 107215269134380) (lf 10537312403) (lf 10537312403)) (node (lf 133603213631667) (lf 95662746484780) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 860290894866645042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128700) (lf 846758098370002964) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 33537051025429) (lf 105560633008192) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416639145) (lf 864786791201767470) (lf 12416639145) (lf 12416639145)) (node (lf 7047274567) (lf 7305541231908302716936) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 945846087204765732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 909824986230325298) (lf 2483101701)) (node (lf 2751782949) (lf 7822284261949826400280) (lf 2751782949) (lf 2751782949)) (node (lf 12953567420) (lf 119854284357708) (lf 12953567420) (lf 12953567420)) (node (lf 13577380161132323242088) (lf 1044909887320719368) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 107212584894488) (lf 8707908141265799938108) (lf 9887652997285959254020)) (node (lf 4094009357) (lf 837761893560320040) (lf 4094009357) (lf 4094009357)) (node (lf 120410953375891) (lf 860290892853379092) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130805) (lf 8560181039900245147660) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838675991) (lf 138551552344108) (lf 5838675991) (lf 5838675991)) (node (lf 12416491669) (lf 1135007169977434156) (lf 12416491669) (lf 12416491669)) (node (lf 51132995575837) (lf 1062954527768805432) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 8560181044298291658772) (lf 8658034801) (lf 8658034801))) (node (node (lf 846763051944411276) (lf 13087146062) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 136902151184553) (lf 1135002771931398190) (lf 136902151184553) (lf 136902151184553)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 1098968476817260580) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 846777889579302968) (lf 4764803079)) (node (lf 101716168335525) (lf 756690502258327580) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 105012756471820) (lf 127008023044231) (lf 127008023044231)) (node (lf 16309182643) (lf 9002677717688710758412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1433743) (lf 864780749122306076) (lf 127550328897604) (lf 1433743)) (node (lf 131403384971407) (lf 9150368779262130241576) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 891817740586237988) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 7305649324896429572116) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 95668451278894) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633258023) (lf 5235114028) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 129755190755396) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 747687702660694052) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 119859854573658) (lf 1564823) (lf 1564823)) (node (lf 138001260109995) (lf 100063074959414) (lf 138001260109995) (lf 138001260109995)) (node (lf 136355080077480) (lf 8707610875103090622472) (lf 136355080077480) (lf 136355080077480)) (node (lf 3244349) (lf 891803990382641190) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8707755016679445807160) (lf 1122313)) (node (lf 1400875) (lf 1134992876326191132) (lf 1400875) (lf 1400875)) (node (lf 50032947060747) (lf 860280996443275272) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712114405) (lf 6789167508031340363788) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 9003056051943247773766) (lf 12013723795)) (node (lf 1369129474180087848) (lf 9150449844055423057960) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1108003719927611542) (lf 105014501277734) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558125) (lf 801722102096216084) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946378259) (lf 107214866595898) (lf 1946378259) (lf 1946378259)) (node (lf 9076653869361651925142) (lf 117655261069356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 1062964973599031378) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 828752495953510436) (lf 3440925) (lf 3440925))) (node (node (lf 10773348923201055662114) (lf 6715371531134182948888) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 68723839311917) (lf 1135009369001164858) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250155) (lf 828737102790721544) (lf 16846250155) (lf 16846250155)) (node (lf 3424585) (lf 7453313361573549899818) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 8707908131370195288106) (lf 1204359)) (node (lf 127005338443943) (lf 783709905562746904) (lf 127005338443943) (lf 127005338443943)) (node (lf 516155) (lf 9298122889031309770816) (lf 516155) (lf 516155)) (node (lf 16913375460) (lf 1062924286098440200) (lf 16913375460) (lf 16913375460))) (node (node (lf 10403029131) (lf 13087146019) (lf 891816086486958140) (lf 10403029131)) (node (lf 4094009387) (lf 8043645193033766928412) (lf 4094009387) (lf 4094009387)) (node (lf 12322920488879339945998) (lf 891817738975625228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9150697582724241866934) (lf 7748479264659274694668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 13086867500) (lf 10537345173) (lf 10537345173)) (node (lf 12416606373) (lf 95665028186156) (lf 12416606373) (lf 12416606373)) (node (lf 137453652033738) (lf 945860937054306354) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007735) (lf 8707709960891962720276) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 1135012667535679552) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115288719513) (lf 864786793483468846) (lf 106115288719513) (lf 106115288719513)) (node (lf 6912794663) (lf 6051198663690790535176) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1098968476817063972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 1098976173398458418) (lf 4630618117)) (node (lf 3825541159) (lf 9298023787849274884120) (lf 3825541159) (lf 3825541159)) (node (lf 581699) (lf 116555749425230) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797121271134789636) (lf 981891931351760920) (lf 945864778902454340) (lf 9887797121271134789636)) (node (lf 59927477723173) (lf 954855485616783400) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 945860935041040404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130745) (lf 8560199054298754662412) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 10268893319) (lf 10268893319)) (node (lf 16443220133) (lf 954865381221548076) (lf 16443220133) (lf 16443220133)) (node (lf 778331) (lf 909832140706365500) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 8707773011286746021908) (lf 3195139) (lf 3195139))) (node (node (lf 103364630315148) (lf 981901280086278228) (lf 103364630315148) (lf 103364630315148)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 8121098345) (lf 738665110243147784) (lf 8121098345) (lf 8121098345)) (node (lf 3277107) (lf 6936741474914936373286) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 8707709980683172020280) (lf 4765048839)) (node (lf 128105521160359) (lf 9297915703657241051164) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 105014769737770) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434676557187077582389332) (lf 6936714439023520940044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171597) (lf 954870333855924252) (lf 1099005860212703300) (lf 1171597)) (node (lf 1071961176664260750) (lf 819747498674798632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 1044940127917113380) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 8707601874500905631764) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 1135014320159031342) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407757334) (lf 7516815404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 945864786217418822) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 9002758795676143108132) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 138546787516451) (lf 4362346525) (lf 4362346525)) (node (lf 9224227824150620029098) (lf 963870383332311094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742763) (lf 765686708007419912) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 1062940778772856870) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 8707773031077955321912) (lf 9740061028098481635332)) (node (lf 32438747488267) (lf 783712104586002460) (lf 32438747488267) (lf 32438747488267)) (node (lf 119860392116362) (lf 105012487815176) (lf 119860392116362) (lf 119860392116362)) (node (lf 16980549845) (lf 765688908641288204) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161436819) (lf 954870334661230632) (lf 8707908148962381332554) (lf 14161436819)) (node (lf 1466419) (lf 92366493564968) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 860285396771553322) (lf 2040023) (lf 2040023)) (node (lf 68727329235005) (lf 801722103706828820) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 102265521045562) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558569) (lf 1117012562409111596) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 134153237332060) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8707691955289546227748) (lf 3359007) (lf 3359007))) (node (node (lf 11342749829) (lf 9150341748868272947224) (lf 11342749829) (lf 11342749829)) (node (lf 11658900736126696767532) (lf 981890277923455040) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 68726792478797) (lf 828737104401334280) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162443) (lf 846770192997908522) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 891806189405896746) (lf 286725)) (node (lf 30239724216359) (lf 83567984345112) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472891) (lf 981890277923471424) (lf 139101174472891) (lf 139101174472891)) (node (lf 68726792233005) (lf 7453331357280361742344) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342651529) (lf 3441021) (lf 1062950674377703480) (lf 11342651529)) (node (lf 90068884532266470469812234) (lf 7084387479601361141788) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 1044940126038065160) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496389) (lf 1116999921246863400) (lf 8707908153360427843666) (lf 15944596496389)) (node (lf 11289920815357025861650) (lf 981877085260431400) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711852185) (lf 891817740988891178) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672121417788) (lf 7305739396888977145876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 107215269249088) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 7822239238048180518958) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 1099008064269221996) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 7748479277853414228004) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3391835) (lf 9002839868166017318962) (lf 1597579)) (node (lf 127005875364007) (lf 819738702581776408) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564855) (lf 1135012667536048192) (lf 1564855) (lf 1564855)) (node (lf 7449731119) (lf 8707754990291166740488) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 107212584615960) (lf 8560199080687033729084) (lf 11476885643)) (node (lf 59926403964965) (lf 954848890426392604) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 1062954524816015372) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 891789696731480076) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14295474325) (lf 7516553251) (lf 14295474325) (lf 14295474325)) (node (lf 16443220147) (lf 100060658843692) (lf 16443220147) (lf 16443220147)) (node (lf 51133398294605) (lf 860290895269298232) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023663) (lf 81370035027988) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 119859854393420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526441) (lf 954858784151945262) (lf 12953526441) (lf 12953526441)) (node (lf 15638257831) (lf 7453151213295266594824) (lf 15638257831) (lf 15638257831)) (node (lf 3260715) (lf 909817290856939556) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 9002956961756329164850) (lf 10000343173)) (node (lf 2751766537) (lf 83570400542744) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 1117009263874408532) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 6789068428839538032652) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 878294296783290396) (lf 111056849027140) (lf 3154239499)) (node (lf 3154436111) (lf 1134999473395957800) (lf 3154436111) (lf 3154436111)) (node (lf 51132995624981) (lf 860278799299035172) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521933496) (lf 9003056020057410568204) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159239) (lf 107214061289518) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675520901268) (lf 105558351282220) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 942181) (lf 1062954528037240892) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 1062930883168403476) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 1135023667417153620) (lf 221199) (lf 221199)) (node (lf 94902964506261946789871642) (lf 864791191529979958) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136904835915945) (lf 9002749773083725561864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506487) (lf 7305739406784581795878) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 1044936275599589432) (lf 13355786375)) (node (lf 128105521160329) (lf 85767007600668) (lf 128105521160329) (lf 128105521160329)) (node (lf 180326886850628) (lf 134153237332063) (lf 180326886850628) (lf 180326886850628)) (node (lf 139104933028083) (lf 8707601870102859120652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 8707773038774536716358) (lf 3422724115)) (node (lf 4362461225) (lf 9297996775047603634216) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248573974) (lf 860280998456541222) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 6567806583544469602324) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393367) (lf 963877534855512118) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669479) (lf 136347495546924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925315) (lf 1098987173548294214) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 765702102780821540) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 6715317487938654404632) (lf 417827) (lf 417827)) (node (lf 35738222026797) (lf 7822284280641524072506) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040960235) (lf 9002776794681489833992) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 1098971775351947306) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 981868287690637336) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559197) (lf 7896161332227578953792) (lf 12953559197) (lf 12953559197)) (node (lf 110016824868412175078228012) (lf 8707709954294892953608) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5033271307) (lf 3383707) (lf 891816085010546748) (lf 5033271307)) (node (lf 129205167022219) (lf 837755300114546716) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468997) (lf 860277698176778252) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130791) (lf 7453313345080875483148) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 107214597963820) (lf 1099008059235991644) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 837765192095219756) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 1062954526829281322) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 8560117993903508357140) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698373275) (lf 981891934036115520) (lf 14698373275) (lf 14698373275)) (node (lf 66524279021593) (lf 7822257252446690033710) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547813) (lf 6789032397843495747592) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 9002857874867945439268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3244381) (lf 8707709977384637136946) (lf 1089541)) (node (lf 8486322021408760414342) (lf 9150422813661565763608) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8657575997) (lf 116555749425228) (lf 8657575997) (lf 8657575997)) (node (lf 7584194665) (lf 8707773004689676255240) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 878307490654584856) (lf 1044938474623041596) (lf 1155085)) (node (lf 4094009381) (lf 1134992876326748188) (lf 4094009381) (lf 4094009381)) (node (lf 120410953392339) (lf 860280997248581652) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259417144) (lf 1062926485121695756) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 136347495268387) (lf 1677910035) (lf 1677910035)) (node (lf 12685090981) (lf 981884780365135916) (lf 12685090981) (lf 12685090981)) (node (lf 51133398229021) (lf 945860937456959544) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 7453376399873705295892) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 116561319460942) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622825) (lf 9298113871936450363438) (lf 16711622825) (lf 16711622825)) (node (lf 16577781927) (lf 8707529810309797806088) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 8707809048879858073636) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 8707908135768241799218) (lf 11074183301)) (node (lf 3825541129) (lf 981868289167409176) (lf 3825541129) (lf 3825541129)) (node (lf 5839118407) (lf 1117012562409291866) (lf 5839118407) (lf 5839118407)) (node (lf 16577880243) (lf 666609716838957068) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 878297595318222876) (lf 1044950569250865220) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 7822203205952626606120) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 828752497765449764) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 6567779561946705330196) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 963865988708352046) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 105560632983596) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 115461539381316) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 9003074038853966594068) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 117660831318102) (lf 1269903) (lf 1269903)) (node (lf 103916399583387) (lf 981884780365316150) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108541542568) (lf 7453232278088559411208) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440955) (lf 846767993974652966) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 7748524324844804292664) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 981870486713892892) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033081294923) (lf 860277697908342792) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662549) (lf 8560036924712169029644) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 878297596123529256) (lf 1062958370959097926) (lf 10403094675)) (node (lf 7583670313) (lf 7896071247040891846696) (lf 7583670313) (lf 7583670313)) (node (lf 16577650887) (lf 105014501081126) (lf 16577650887) (lf 16577650887)) (node (lf 68727732084797) (lf 8560054943508725055508) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416393353) (lf 864793393975787578) (lf 12416393353) (lf 12416393353)) (node (lf 135801968320663) (lf 116555749425196) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 1098989372571549770) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8707664933691781955620) (lf 3522841) (lf 3522841))) (node (node (lf 1466531) (lf 9297861658262689251352) (lf 1466531) (lf 1466531)) (node (lf 68723570860077) (lf 1135009369000869946) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943819) (lf 8707664918298619166728) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 6936804527508742930474) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 9002902914162754109482) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 6715398552731947221016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1135012671898730652) (lf 8043744292016778559552) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906717924) (lf 945830694041976840) (lf 15906717924) (lf 15906717924))) (node (node (lf 5033517067) (lf 3506559) (lf 1044938474622844988) (lf 5033517067)) (node (lf 1053944578863022218) (lf 864776895597117468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285601153036) (lf 860288693293219852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880247) (lf 846753700323491852) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 10939367468) (lf 117108525670547) (lf 117108525670547)) (node (lf 133602945163411) (lf 954858784151683116) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 105015306387506) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105000063164) (lf 7305757411287486660628) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 33537319477269) (lf 107215269527616) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416639129) (lf 7822284274044454305838) (lf 12416639129) (lf 12416639129)) (node (lf 7047274535) (lf 630578720796672008) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 90166128050212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 97862709444658) (lf 4630585349)) (node (lf 31338833174565) (lf 7896071238244798824472) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567416) (lf 136347495825484) (lf 12953567416) (lf 12953567416)) (node (lf 1990771) (lf 1062924286098636808) (lf 1990771) (lf 1990771))) (node (node (lf 9887797121270128132100) (lf 954870333587488792) (lf 9003056046445689634876) (lf 9887797121270128132100)) (node (lf 7315365933) (lf 864783491727196200) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056162730178) (lf 105013293121556) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775554745) (lf 8707754992490189996044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691175955) (lf 819750800632234030) (lf 3691175955) (lf 3691175955)) (node (lf 16443187365) (lf 864793387331960876) (lf 16443187365) (lf 16443187365)) (node (lf 68725718556701) (lf 1098983324787834936) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321998758028) (lf 136352529055822) (lf 86321998758028) (lf 86321998758028)) (node (lf 136902151184537) (lf 7084387493895012302902) (lf 136902151184537) (lf 136902151184537)) (node (lf 8121032807) (lf 6567779555349635563528) (lf 8121032807) (lf 8121032807)) (node (lf 3162419) (lf 8707908128071660404772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 7305757431078695960632) (lf 2617368583)) (node (lf 92919941079177) (lf 6862945485923151052828) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200121538) (lf 105013293342740) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224480056519836713138) (lf 6125057699778824273932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 129749620588612) (lf 11745222795)) (node (lf 131403384938639) (lf 9297942731852075089960) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 909832139095752740) (lf 16443416787) (lf 16443416787)) (node (lf 16980599027) (lf 7748371182666264117268) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 107214061568046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 93694038668630720082395158) (lf 116553870311468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990885) (lf 134153237332036) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7453232293481722200100) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 1564815) (lf 1564815)) (node (lf 138001260109979) (lf 954863184077553718) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 909818389160558630) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677795335) (lf 3473785) (lf 9002902921859335503928) (lf 1677795335)) (node (lf 32438747504683) (lf 6862972507520915324956) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829040082955) (lf 860285394489851912) (lf 58829040082955) (lf 58829040082955)) (node (lf 16712114389) (lf 6936741460621285212172) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161207443) (lf 878307491728326696) (lf 9003074066341757288518) (lf 14161207443)) (node (lf 1369155862459154472) (lf 9298023796645367906344) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1761493) (lf 1044940128051331110) (lf 1761493) (lf 1761493)) (node (lf 70926889558077) (lf 7305712375291212873748) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1946378251) (lf 954870335869190202) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651826838) (lf 1117010363385823276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 1098993770618060882) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 7305739405685070168100) (lf 3473693) (lf 3473693))) (node (node (lf 88255274378863047984037892) (lf 7084306412609045069848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311901) (lf 105558351380544) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 7305739390291907379208) (lf 15772246187) (lf 15772246187)) (node (lf 3457353) (lf 828755796099006506) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 9003056036550084984874) (lf 1335431)) (node (lf 100616656707719) (lf 9150368770466037219352) (lf 100616656707719) (lf 100616656707719)) (node (lf 516151) (lf 981890279399964736) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 1098953083654275080) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 878287699444989976) (lf 8560181066288524214332) (lf 11476770955)) (node (lf 3020251149) (lf 864776897878818844) (lf 3020251149) (lf 3020251149)) (node (lf 12322920488879339913230) (lf 909832137485139980) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 846753701934104588) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 116559171977260) (lf 10268876933) (lf 10268876933)) (node (lf 12416606357) (lf 1116988373152940076) (lf 12416606357) (lf 12416606357)) (node (lf 120410617757850) (lf 105015306584114) (lf 120410617757850) (lf 120410617757850)) (node (lf 115457138689183988937637950) (lf 9002857866071852417044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 1135014321366990912) (lf 51131384569869) (lf 51131384569869)) (node (lf 136902151184567) (lf 9150449847353957941294) (lf 136902151184567) (lf 136902151184567)) (node (lf 108203214782563847118569510) (lf 6567707497755597504520) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326247) (lf 7748524313849688014884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 8560181060790966075442) (lf 2483200005)) (node (lf 2751782921) (lf 954846689524023320) (lf 2751782921) (lf 2751782921)) (node (lf 614467) (lf 117655261069390) (lf 614467) (lf 614467)) (node (lf 7986896947) (lf 9003074032256896827400) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246859) (lf 89620399128600) (lf 108857825738820) (lf 10537246859)) (node (lf 59926403915789) (lf 963862685005742120) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 105013293318164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 8707773006888699510796) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282175639) (lf 864786796906020910) (lf 12282175639) (lf 12282175639)) (node (lf 16443220117) (lf 102262098051116) (lf 16443220117) (lf 16443220117)) (node (lf 778327) (lf 909830485197799484) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 9002920916466635718676) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 116555749425187) (lf 270363) (lf 270363)) (node (lf 33539064487979) (lf 864791189114060854) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 7305649318299359805448) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 8707628905994274553894) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79187223900077411688054791) (lf 3539313) (lf 891813885987291192) (lf 79187223900077411688054791)) (node (lf 128104447402121) (lf 783712100156801052) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047012421) (lf 105015306608690) (lf 7047012421) (lf 7047012421)) (node (lf 13724936103172250681444) (lf 738667309266403340) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171593) (lf 963877533110681628) (lf 1099008059235991620) (lf 1171593)) (node (lf 1071961176664227982) (lf 9150404808059149271080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497172) (lf 1062939679261188132) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846315739) (lf 9002749779680795328532) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345582600) (lf 878304194132918326) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730988573316399126) (lf 136347495530540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990887) (lf 108864469696582) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 6789167521225479897124) (lf 3277077) (lf 3277077))) (node (node (lf 4362346521) (lf 138546787516483) (lf 4362346521) (lf 4362346521)) (node (lf 9224227824150620029082) (lf 1116992771199991862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449960523) (lf 7305676339897124077576) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 1098969576328691750) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10268778631) (lf 3219847) (lf 945857082992246840) (lf 10268778631)) (node (lf 58827831894059) (lf 7084369465202851627036) (lf 58827831894059) (lf 58827831894059)) (node (lf 128656485138570) (lf 891817738707189768) (lf 128656485138570) (lf 128656485138570)) (node (lf 16443547861) (lf 8560054939110678544396) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 963877533915988008) (lf 9003074068540780544074) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 954855487496159272) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761433) (lf 860288695306485802) (lf 1761433) (lf 1761433)) (node (lf 68726792364093) (lf 8560090972305744085012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 107214866874426) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558553) (lf 136347495825452) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 1062977062656868415) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9002839860469435924516) (lf 3408159) (lf 3408159))) (node (node (lf 15369314469) (lf 783709901133545496) (lf 15369314469) (lf 15369314469)) (node (lf 11658900734477227884572) (lf 105560633081920) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 59930564993069) (lf 8560117987306438590472) (lf 59930564993069) (lf 59930564993069)) (node (lf 3457357) (lf 7305757423382114566186) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7621283dc87b710941ed422f83d608ba115c1eb045508c60f58230852f07b414b512b814644aa25fc447097d12e622384b8845307ac1144371884e0dc21bac42706e944ce2129132863307bc18c429983da0a6222ec44308b9116e221845a88af110c22b44598886116223fc44508fd12062228480897b111c25e5121888a4482918c4432461489e1d29226a48716348d951e983da47a28b6c42722d918460f58610a483039c91fc3052382043a3b4c8750ed10b76114822f0b560b723bfc77f039548f63e38821906620823e2c8750f8948ee03481d8a4731fbc43452378ec221a291ac5af0b4e1b1a919c18d22b50b5e39682d703b148c603885b108b948be0f786dd0dae0c62916c0d901ae00b2915c0190ab2080a914c561004208b2913c4270d2604fc1ba52258db61c52911c1e9009248042a98202a44307741f481790349487e26690cca43b063490dc0d103b120960bc853f2432128c4128827111e22143b8881b034a0704272477b8fce1dea90cc17d0daa128c28952178dba0f727caced71f2a3b4c2638f96a42b109c09f837090e721d44395211a42248544fb838113e948561c6838715b148461c78385071628826cbcd9711420e3447b4d97871e0e2c4574d89a422365c0ce819f1b11365e6d581991b2d484e2d385cca42336846c8819b1c15483e7a490d909964412514c7210e2127f651489fc952347f45508a9107ce29ca483ca3b145e0f9c50948c3920e26641c488c2a3fb47f45a883e916810f7e21283dea41b07340b84adf8bba02342a88285107e1ea63ec87a8945328a41c4837f15bd28a657a8383179127f651489fd06fa28ea905c1cd0371482607984bca40f47fc9005205863200b4144818b07c1480e2f38716a403019411751ff8b5e16ac396430583ce0c128fec3ed07e62faa25dc44701e612ea7d6c6dd07bd3b5e7d68ed709863b627d6c4d109963eb28fdc44709751d3e418874ea3f323ec45a8389130d47de4598389130947d62b685e70e2547ce023816b011147c622185a508b547be0f585a7045510ce211841108650f8621283e0a3db109436e83e0a3d7060c0dd51e98bee02ac14b42df88520b7a8f3d1e51cee0a8475151e5856e0a747405127856a449a8f1c2db23c318ac314856c9d77079404682869d533aa475d8eab090a3b0a75dcea91d76120c7574ebb89123aa675f8ebb091e3aa28efc7a10ea547766ea82411c75476e245848721ad476601e91d4a3af079404b8286a3ab15ec22547ef90621fba3b0c8310ec1474e1c78660a3a31fc43b1c7d90ec538c67188e390992386289ac5b12269473e2c285a7235547362118432a397104c21a51c98e6610c28e3c5790df6183a8e2c57d0bba0794046917b050a1e843c451c38b1216147cd51c18f6e1d6a8dfd1ab0e5946f635d872ca377025c14247b790fa1eda1adc41f06b546e62c48202a36f110c035845c862f00b489e831706e946d62c491b3809a080a8d8c0a108f946be0c2818108f946b60a2802d02fe07623d5c88f0f551dce4428772a3571b6436b856ca35317bc316420383d2080a116c1eb0459469e050847ea26b07ac89a51a58be611fc23d80250dbe15b28d1c423086d468636d8716a33f05ec28a519d814212028cdc6df096214828ccc5850bd6185a8cbc04b108600b28cac6d502fa0f228c9c4250dce1cb28c8c0d501c545fe2a8917f0c1d463e26a80e7021d46362bb81f8a317029c2b185610aba0a640c3802c8e9b21fc3a6518983c21e240fc518790961e328c2c819111e1d928c1c5590aa6116a8c0c55122ff212443e8834a2fb1be42698662a2f7078401d82bf03f545e62ed860aa2ef064c087517583c20a8c0fd5173879e07628b8c7eb109721b4425516f8df6198a3a1c74310ce198a8b6c69b02960dd28b5c57f008213542255169899a03a408751678b0207ea8b2c78f0ebf214c3af46b38d661cb28b1c1350d0a45860ae86af22bf1db44198878a2bb107c099868706ba1abc3e1888f10dd456e36d8520a2b3456415982b11b3545666c582b91b89455e2e591558d721cb28a8c44522a118462d3825d06ca01b4117460d8c22151430651538bb6122430751518bee02ac23f4f1fa2a23c7c19b8f02a2a30cf41978f12a29b0cf41918f00800f1b941ee4005800e00148a6484381de03b40ec479590861e528a7c42905b9453631e83048f3f04fc1cb81708e931d243cf47fd90fa1ff2422c13f03b1210e43e88428fff216c3ff47a190fa1e82409c14103b11ef63a188128e7f1cfc42247b98e861ef23cbc79710fe1ee28a5c87f0f2d45262c4858d21b5451e2c38f9c85b310a416c51458f2e21fc3d151439da63dd41988f80a28321f43ca513f8f761e9643687a48c3b03040db4145828a052401646198c3a155430c513d828e050c016513b827a04ec0164435884610d289cc6db226f0614290513580e208ba899c405086944c63e6888f110144be0408085005944b615982b105363a02895c1eb05a20a42894cfbb057239a2893c2b9053e400a892c1cd0375448e8919065090e41e2891c48b09224182890c181030a120288fd11f20fa124c830511f891a121c834511d83d600842b08230a237133c2619082a2333a7c751849121613a7e249848f1d3d07de0f081f6a22f07ac2af8315046144564d384a31349444e034806d03b1) (ReplayFast.packedGroup 6 0x3eda987c3ab234549461f89250a61b09441228fb6a6174c2c12982471ef54c2e6ff82491b714c2689e802d06160dd2983c435080649b2982c30f07bd4c0e14b855d045e4c0600880c2a32f027c0f69196a5ff027c06152fd874e468a96bc42325ae0e9c21b52fb96624be61c381330d0e0d7297bc2b90566399297ac2b90566396a979ce9505623df2978cfb705623b121e5c86f02f20fc436883caa5df052c27a52ed8d0a1aaa975cea91126431c24990fa81ef03ec07b81d8a5d318143008b82a5cf28543008a10a5bf4b7c3028a52a5cb0ae47d952e3825a0572970c493140d4b7e303860314814b7688c9094a5af03548c892d7086a468c20183a907264b7416f80652402157414b801301114b7606a82d324da4b6e009801b01114b66301860116bd4b5e8a782d90c56468c1d3839324014b56208843485bb0e4c16e92d38022006c06152d1830610240da52cf884a060c0ec52cd83060f82965c5cb04dd4b2604f85d58bda0a521e5c7cd0795174e2e985530ba94b1e2fa8296a58b07141e552c38d9e1c1a957d2af03494b060a18370a57f1f2441f52bd897e137a95dd22d05bd4ae622384450a3d4ade0c181b8a4df49bc40452b58ea2203a959c18903b14ac644581a6a55f1de43e8525182f21b4492881a6a55b1da43a552ab80a6165c8cf52a9879614543fc87d0a54b086416d82d90e4e4a92953c21905be4a960e98376a5471c9438b52a181560a5294fc047253b0184016529b830a06ea94cc7790fc54a5e112831300594a56032802ca52716242e8529182fe0604897528f818246b2946c10102b149de0bc9276a51701d40ae528982fe0604016527787e249da943c13302b9201e4138806a50b05fc08b81b890a31c8438b47598eb22142941c46f0c4e1272327c64f0e594a0639f878aa4ff05e41f481a6a4fb1fd4235527b8e460f8293cc17924ef1b441e552758bda0a4a939c8530fb949c608d8111005949be40e84e6a4db0b6416f8629052d49ae3c987f0a4d3021c92c926783a605c2932c6d508de14528e2c431238a0572931d13d06ed4986067849ea4bf1b9c29243b38766468a92ec10902b1496e227868b0272139a92cc08701c5495e09f8374a4ab1804398853902f61b3c237870711121452929c7730efd4946383888b8ef6222a927c12d03b1493609f8376a497019411652498b4e08b2923c76902bd48660c2852291131fe44445207a30e183a902c18f0dce148a8f2c1090349478e3b7882ca3b703548a751d98142030a8eac779034d473e310844f093d47263f2885ea38b1db43f151bb889e11aa8d2c5a50ba1144e36785128f531ea43c1406180c2018c0ec519f8e8a1e028c7c5850b9946360e5883aa2fb1b3c436517581ae0b628b3c76902b945760f7920485af10a416b48258a56209256fc1e515bd0c5e213831685bb07ac16e514d8852478a6cbc1eb240d27f615a91e4918715e48be48998b0245ba44bc38722b9225629e9218912712348ed489189264762447cd971185223690889fc910b07ac8e748838836472243fc43b23a921f615f91c490eb17948dd486d8a7a467a433c03f22cd216e2c09174906707848c64831888a4692415c041231d1f9e19d914c8607079c18141f383c207ca141c1e505050a1e0f28286850b0794142435d883e0d7210bc1e3042d084e0f18212842b078c10a421183c608421afc41f06bd0d6620f835886af107c1ab42cf88420b3a0fcc1e103f107d60f081f48503079414041fb83c207ea183c1e7060d10c620d8430889710ec22544a9888212a2256c4410959145629e8514893b150424e47518fce1d423f2c7e70fc91f263f387c88edf1f9c3b741cb9066072a3bcc8330ef120064198800901b20cc40647f9906620aa3ecc8330ff11db6419876c801f1f6400747b58fb21ed23c9c7d90f251d663ec87588f831f643e0474590621d123abc8310ead205641888148b3f216c2cf409990b6026242cc85b10b1202e42d880a8fef216c3fb481d90ea20723fac8750fe9214e4428882904f22144134837911e20da3a3c88f0e8d017e447805e9033223c40c4805911e20123e6c88f0f991f0e44787c29083214c43347d790a61f5a417c86d105d1f5643687d48f6321b43d8475590da1d523d7c87f0f5d1e1643e87848e7721f439d481190fa204238fc8950e3d20fe44c871e907b224438f483b912e1c7a41cc8930e3d20de446871e8b3f21042cf45519076154241ac8390aa11e1e41b85508f0b20d42a84783907e15423c0c83d0aa1072e3c281ca8efb1e0c0e547518f0e072a3a5c78103951d1e3be81ca81331d4404c405f8e96017a007c747001d1d163a2800e8e831d04007473d8e7a003a39dc73b001d0f1e20e83c6879310741e443cb883a0f2a289c53d0a25139629f84e489c714fc27144e78a7e139a24dc5410935127e2a0849e88f310fc23c44ab888212aa911c2572445485e2129216a4071c8c901520183d648027d6c4251f5948262239208a48b0ea421951d78bca475a8d7c445235d46c622291b0a33b11148ce516b887645aa8bdc57d22f5460e0339182a32b10748ca51a7888a469a003c425000d451e2c4914685b710a416d429183da0a4214ac1ed05290a4e0f6829288fb111423e447b888a11ea1b9c42706e50dde213837686f3109c1bc44b7888e12da1f1c42507c5)) (q (ReplayFast.packedGroup 6 0x43c5178005198e00fc67a8539089633ba9bac005198e28bc01f81fb0f1e21043c8876126f6109c2118a7519ea134c3319375164929d631e8a7519d14dee07480e719e64dcc6745375800a331c01f85b50cc204343978896a6e71094213937181fa195418c536d8bd6184a9a5c6e9082d29d621284270c6e18ec18c80fd19e528be656934b19f200146638a75067e33ec2c0937126da324415f8a2ea6e30cfc67d86f919e94db6656934b14ea0cfc392842508464d9e0d993658e22105a9a5c005198e4d2c9b493578536339a9a5d36714ea0c94674833f19f618f40028cc70b0207ec3c788412696198453a833f26ae33ea9a5d36714ea0cfc67d934b26af33d42678ceea6970cfc67d833119d60014663858103f61e3c420832519d218f421284230cc61ba49a58127082d4d2e213842317860e141c38aed269628d253ac005198e33b49ad8a7519d20cb467d858126ce07ec3c7884126ca4d5a9b3c005198e010c67753658dfa33d29abc425084e03c418c865519e618dc0028cc7065a33ec2c08663099233ba517d33d000a331c8bd8a2f240d4cf62ee935719cd29d699e8cf919da4d6c392842314ea0ce467d87130df62d4a53ac005198e4cf467c857d19da4d6c675824503ea1e243d082a9267a33e4676935b000a331c2128423192200ec75d8b3714ea339a99ecced26b610942118b3726d24cf29adc005198e0af4151936694eb0014663857d22f64d5c3c8878d0eae212c51780bd07e2183a517c49319dd241e6128387178d0aa62128423166e4dbc99e4005884a108c154804d26de339c00291b904ca241c9b88cad06520cec6748ced077e0a7459b4907800a0aa402691b904ca31cc9b28ceb085a33b4191833b067a29d46748cad19f600cc9b69362800b0aa49b78ce726ca33ac21284270e52108c67b8005195a0d04194833b19f61b1c6748ced0d4a2a441df8bbb023a2fac1bf8906800b4d946759373000a0cf450fc42d19d900169b9810119ee0aa49b78ce726ca33ac0ea84250e5210a467d86c70ae61a949ba800518e605c40aa8a1f142609dc5174005a6ca33ac214935b085a33b41918ce90c7a4d8c33088610f6e00149bcc37f26ee0b8c0438a1ea6ef021c509537599f60aa49b78ce726ca33ac392924319de33e402084d526c633a41918ced0e260aac37d8b82a6e74dc407082a894571094214842314554dc608082a926de339c9b28ceb03aa1094214842318e605c40aa8a2b9456286413b8a04a6df1094214935085534d9467584250e5210a42118c9105520cf467d937126e64dbc67b86c70d4a2fac5cf827719ce4da415c8cf8a6df4dcc64882a9067632b401c833d19f60c8c674936519d607542118a7526de46e467780490afe31cc0b891d302aa27da9b7c1d726dd4dce9b88c9105520cec6568039067a33ec1918ce926ca33ac53a93630af233e49b4829f19cd4dc6154937126e6324419d8cad00720cf467d832319d24d94675936d26b64d8a9b9c33d19f60cec9b28ceb03aa109c2118b51164a0e1c3528385140a33dc55b826502e14dc664882a9067632b401c832319d2039c19e8cfb0c7a4d94675872908461a7c3638a7526da19849b191d310d22adc3b08265021a0554639536d867a33ec2bf8cee94eb0cf467d833b26b632b2154cc9126ca33ac21281d1084e108c67682a926da0d0465681b5033229845318a6507020fac548867314e94db66488ced05524d9467581d108464db465681b5033210b4532536d99f63244154936519d61ca4027937119ee1b1c352936ca6e3075c8dc936f84ca038a9b6c42508462a449b6811d14250aa616082a926cd4db6213842326d72d441bf8b32a6cb0cbc19b831d066a33b467d8ce9195a4d946488cef033218f4073843b09aa20ac3ad875f0f6e1fb41838891077e4d9e67c936919cd4d9618e8ce9065e33b419b84250852108c9b3826326ca4da4673829d077e2c3c59b82eb167d4da6212842924e94d9667b8cfb19da1c949b25367809a0cdc67d832f19da1c948dc924319ee4d9667c87130c5e1bec15b8b80a6c718f40739361060a1efc3db876110c204341c68660a6c30e041bf9360a3a718f40739363060a1efc3db876110c2474c086536387060e149b0c10d246e19829afc57126bb18bc305535b89aa33ba9acc08d01754d5e21284290bae176c14c80ab19e13aee1df85dd1d754d563aa878ca6a7002403e5343a68607e291ed23d26354d4604f8290a2cb04348b28832a69f00fc086934da2ca07e29a5c16b04d14d2627484baa68f169422e53458c8603ac25453438cc24d06420878ea67f33e415f8c90a67b0efc673533b8c7a198299cc64924114cde2138429266b01941145333883a1b4441b53318f861f6a41fc7e5107d4cbe93581f6a65b3d8c22f8f64a65707b40f582da8c9f194c32753298da21c1a993c03f03e519ae335867923c14c962f68612a6471a1409a84e6a643063c3738520a63f0344069802ca63b06040bf8177810601fc01640b1816205dc0d343c982f21b441e4531b8d1604e41ae52d7876a468a21bc3f904ee49e216ec42301aa4b5c21b82d9086a468c20783a705b94c6609a868509c94c5e7c682471c1d4c5629c9250a60f4b3c0615303881e10d221bc0d525ae027c98392fd084610d421b840f08060e4c9815313880610d2988ce3b048e) (q (ReplayFast.packedGroup 6 0x462612b933699cf339c8c485770aea334a8c4cd530b063372673c00519ce46246a98c911ac24dec9c0c461190d4dee213842926f531fe648845f08ca31fa8c4c00519ce4e042329188a70b202c40f518999ce109c214937b192246229c0c0051922352c213842908c64dec63e537f9a0a0a8c69c537b80ca08c49adc55326b3157430b5281884a109c8b2c0f10631447609a92ed1a77457c0ac4d0789a2336a67cc55d0c3533de64586a518f1339e67b8c9119ce352c6a98cd31aaa33e467dc46318f933e66488d4b0b2a4cdc12d82331a520acc31786a503ea4a042e24ce799ee3244673863d19f234ec66a84651922359467d935926b6177467a8d069a77117c67c4ce7887633dc6488d3b1ac233746c08d2100864dcc6738d73046613240fc87910fde2244230911c9a7710ec648845f19aa34646b281e100864dcc6738d5d046618ec26481f90f121e443c787ef1082119443f866322ca17f43c24ce7884a109c2148229045600746734cf799ee4dec69d8c9126fe117c66a82b31ac94dfe6ab8cd31aaa345c15e83271a7134ee2118d3b1aae355468b8321064e34a469c842d0c5e2d3a69dcc910846117c2328c7f1a32359c6b2933704b634ac193862f1a764df62168b4ea6f710942138d5319ba36146c08d210876010c9b9864b06320cb46b98321064e03946608d331a8a132c15e81fb0f221d843f7810d1122055488ecca501c2321a67bccf71aa633e666e8cf9223a321a9bac09f0531447664884611ac133e60218d81266e08cc15981f70f221d5c3f78cf90982109c21480650462157c88e81eb0e4a07442248d7909a2130c6608d73008e4824079816b0256148c0168193014202f4652534b811a02da67cc87f091e35e267bc427085233dc67c91652696355c63e8d55266e096c03282331a5208c4159862f0aa615742af81f50f121e343c587b710961cfc2e2869f26ea130426b84dd1a9e32dc32180eb007e32b41c38304a6eb355434086e926ea18242ee8d04a69732449a5845f1ac94dd6212842905254d2e6488cfb26b633d49a585dd08be341a9a5d3590c6e190c9a5535b9922117c6ac534ba6b608cc9a5535b9922462402191651922109c21480650462154c15981f70f1a1e2c425873f0c5e1714304845f0d3e1ba46b38d5d09ae1a029acc043087645940f387830f264d2c1198832a697324499b918988be31fa67dc2b319f5459664884270852164c2ca823100ca31fa67dc5db090a010c0fd878d10964d7267ccc9119a6117c66a4cf79922118c2328d4a99eb10942148cf38bee02ac14c4cf1904220ea677c78903e9290e5218ce999d22f4a676c73b231133ae41084e699d30dfc1c38c0099cf157c18c4cc78a82033c0e54cad81ce4592648c427085231ce2d88071046129d62ae8a2f803608c250fc5eb233926262be81fb230e454a002ccef19ea00142418cf1092232442478cf9019717ac8d3400599ea262465680cb000a133c50f4005800a331c0218583131232b4065844b0fe21fb43c9884103f207ec9ad8ced06620cfc6758cfb071629d43304a1f99f60ce419f8a1f19d52626517898898b7019c22e4989931233d24cec637060d26260028cc7007e032c0f0899d19f616044c48c5b10cd26264ce8cfb14ea0014663858126f600fc3c8878f0ec221044c4499d800a331c01f80cb19de160c4ce879103f6316e17681f8933b0014663858326f600fc3b087ef021e112c0ce848f19da33e4387899c945f33d42688cee9313043c33186e91339032e065898919ee33bc23280e118e5032e6778c910196124467a40cb800a331c4c48cf70aee316c517803f03f61e443ab878d1096032c6768ce919ce10942118b3708522c4413f8cf319f21fbc8b5935919f6064c387841699e7109421184930c1e0aa49ac4ce9819633b40028cc7131233dc2bb8c5b145e00fc0fd878d10961e443ab84250852108c9b48293052233e42eb808b092602ec30782a983264d2a065c423145e04040e883e5019606d4648819918b62992065c0cb19d2316c15440cba6ea33ec4c48cf7000a331c212842306424dcc6758cf3049a4df40028cc7131233dc2bb8c5b145e00fc0fd87910ec24dec065937f021d032e9ba8cfb000a331c4c48cf70aee316c517803f03f61e441f8937f01954df61358ae0a6eb0f940028cc7131233dc2bb8c5b145e00fc0fd878f10821e443b08101084a108c32c8a7506964dcc6799169099a198c9abc3f1166d4cfe3e3876d02b14cf6213842908462e141c38a1898b7001462d8cc693130014663898918b74d5c0028cc726de4da499f4989800a331c4c4858319dd26760c984250846067420b8cec931300146638a2f007e108c0fd87910f1e1f5c9ba8cfb26fa032c9c08989080233b420a8a6493130014663803f03f61e34425898919da067467a49898e1e33e467a933d0a6a183a065c76126f60014663803f03c2316c2128419084e10a4211810d021e076c4ce8c1517ce2e5c5e189890ce605e40998c1301964be24cec761000a331c01f937b021e04340ed81e118b6109420c84270852108c33b867d185226745f68bcb17424be40bc813301971f1c0e580cb018e1d129bec6e926fa4e065179375270233ea9c1c6490d014e0626085870d7e1a043248cf326ff132c677537d800a331c517803f03f61e443f7876126f6) (ReplayFast.packedGroup 6 0x32e4635939384ce109c211816f0d8a0eea65cd373197a0c84662863b0992010c2308cb90d8a16949c88cc3056607dc3c7884111320c6c65a53918b0a172a9c5c235000911061fd847326e600146318c9b1a9e32dc01f93912716216c049c63b099a03a4220800503c610643c487910f1e20443b08841095212ac8b4810d0cc2198c34281350d9e14c40bd81db0e5e1abc8b1887900a61fe40e5873b012614529c5c03f19364e2c0025391807e00146ab83211a524e2e11b81f90f221d3c9c591ef80a6055403e516f899a18ec8b743fb88e64a042b2831f064a0fec64d8d291a7235bc68282a323dd4dd6162842d05e947be6b78d051a720014214842319ef0b142168b1087f7001402183fb10d61e4c42dc23503f10fee19292810aae159431b832d26e60fec6508ca91932132433188990dd2186c65343fb864a0c7c94085570aca18dc2af80f1065a4dcc0f78cf723de0fec34f8d6f26ea198c42d8d010dfa342a42dc69f0aae157c42d85cb1a89216e34f80430ad6155c2af800503c6216c15187890f420b149bf88751a6634b42e880a1225d4dfe0028429084610b4162933d02422e5a9bac5cb1b0935be212842926e90fee9b9832d23de010c94085650c6e001439281d107f608dc0fc87910fde112c33085211afa46742418d6ea3df4e549c84cf7863e4a042ab86370abe0cb49b9937f23de33dc9c993958992133c6b8539399ee4e466bb84c31af933de0f88005040a19846c282690b9d0fee18f92810c6e0bf41fd8cf70cc14dfe0028237047231e28f7c69f064a0c7c94085570c6e157c19681f126e64dfc8f7538d84d222328f7c005040a109421384231ae636146998d4504de1324331921123de04841f58ae2a6ff001410281f123c547be21384232422048457651e384d2174267bc31f26e60bf41fd84c91a5d11ce9b98005047647bc0218473065a4a0431b831f10661e3c42091e301c211946418c8b19ee132433051e3994232a464b84c90d4a1982239d1ef08e63234634c0e110db11946354473a3de010c21d80050b2e08ec9b981e310661e243c8878f0ec21fbc420937f09aa45ac232845f18d211cc0708c8288e72044074863b22d204343c284a90956198433181db026a11cc367852f10da1a948f1815c98d320446508c69193a03a431d80670952138422c537f8086001411d88330f221d842da81f126e60814212842726fe328465480e90996192c232810d063231a40a78015003a0c841358088a6ff4dfc9b7846501c231d29bfc043000a08ec41981f126e64dfc070846519054dfe3c88761000a165c2da8425084e03a4265810d08ca053c9bf8319271e0c9c190938ca71f0384645538d803a005400282050852108c135808918f231ec21682c515954dfe31b864b087600140f1878910221e1425585dd0bca14346c38a1f1add47be64d8005047647bc41981f5007e32dc9b7832526fd47be64d91ef2717038463e51ef8f12450464d80050b2e08ec029821523de35549c39389858a34129c3c425085217b49ba51ef800a08ec2cb80750f161cfc3c78841190a16d40f88005040a0754213842323de355c196832104de05c49088d28a3df4dcc6a786a50c7634a418d831f1a7232dc26688989ac30afc0fb4d4b80460c62648c1f5230e182a642c62f0b8931fe37c9152979f0dfc58643fb9a6e0cb46894005800a31fc5e783fb084e10a48f7825f192232146454c91992232142308d66990b169c6b243fb990a2f3c6a584270852169c118801d0036014400891ef0466097c12c842519a631f46ab80350b0e0cb468b8d6103e61e443c7874f0fae01f40a784dd0d7e04ac0c9833f1a7210b41fd8401077e1ba468286810aca0a62642cbcf1a96169c6428d651aad358614d8a751a0935660748d60990b109c21491ef04be169c118801d00a208cc6488d59190a4e1c6354c858086160c0fc87910ec21d3c6429389021a039c0748d6100fa31da9c4c155191635962c38ce69ac3109421393730632192c6bb4c8589a232126acc427085247bc12f825919223582644c0e701d2332c9b98cd8979f352c21384290b4e08c402891ef0466097c12c8c91179e35646b08d65191205549c3c461197135962bf804303f21e443a7876100fa31ac26a810d01ce03a463b93731905322663584d5191135666698c7d196e160401a815503f21e443a7807c979f352c21384290b4e08c48f7823304be09646ac8cd30b0231f401a81f90f1e1f5c42087910e9e00740288011231201f46a88581179e4e1c0d98d39055e35929c3c14f025613040a78427084604ac26c8d4f0c7619841c3838d14fd2f3e0a78d510e4a074421381930256130426c8d4f0a4218ec3308663070e14e42988bce9abf02340478d0519ea35326acc427085247bc119825f04b232446ac84cf190b32142308d5e9ab335646444d65885a1bf42004d59806e15fc2308cd51abe07e43c887ef0896120c2478d5923323592644c57f18de321402181f90f221fbc2258483091e32048cc8c88a703161430b518983ae038a6b0ccd508c231ba6a5c427085247bc12e825f192234a463c84611a55339e35f85ca98ff001463f8ce699f7135c8fd47a98bca1ea48eb4c7f9ac231fc6488d4b231233ea63fd18918fd4dee1c3838d164929d6212842708520a4c53a82909ac3354c6488d612702)))) (q (q (ReplayFast.packedGroup 6 0x218425586630cc20e340938c8914fd27d6655800506a2323c1bd8005040a109c0708269047a27d40908ada98d71094213842309b62f0c5128bb9067e047466883e9150128ae6478101199600141a8837b040a075421380e118de05c4134823d02aa27d22a4c2130a9a0c12254c67d082d0fee9b983fb0952334c6478cd90a9233941968321064e32ac6668cd109964dbc6648a2b000a10942148423058a10b45c68b9714f20fc433e8ba0945707440dc454987f612a464785490cbb4dbc66445e58fde45aa2a4c3fb26e612a466c863b0a92323c66984c90cba4a046558425084e0c6400a80e50046010401581ef0bca31ac6708a1f0a1a12ac40b8763145531ae1fd93730952336431d8549191e334c32e9281195610942138319002a03940118c6b1186336a2f2ccd9099218ec63586610d3e198c13a843b000a078c392872b19ae179465c8551190e164c2cb85f92722337265cc0410ebe1ef408784ab191314c466d4c87887600140f187ed0aa245ac2c98597090a15b466e858519c131ae02084c910d21d84515c10f0f03064c061465da6e63364264863b0aca197467087811456198c4308811095614348ce8cd70a1e336a515c5650aae1ba430d4781a6e63224655831f064a333466885651ade332466c84c90c760a743c0937f0cc11e0643587b51ade3324002823d26e919762b28d6f19924dcc66c84c90c7600142ee865d001a3224655832519a21bec155866310c21e8416282848cbb15946b78cc90bba155c2af937319b2132431d878119560c9466886fb0556198c32e8865102a212c2558a2b238d1e062b2937319b2132431d8c6b10d21e043314c6b8c7631aa3c0c6f919b5197621d800503c621a43c0865d0b2e1a7c2e58cdc98d7132c40a87ef095645ac515c50d090a467466b44a994560ca42a49373000a078c191831d18d6321c6948cb31a5e325c693843b09aa18ec074936f22de33fc43085dd10221e1425485930b3a138422b8d2a990f31ac1918a2b06560ca42a49373190e326c69c936f18aa3412643cc87191a32d49b78c55195d321e2fd87250e26321c65c8041193245bc434876122d233de0ce8ca29973108c9b78cb91a021bec21682b716a532e6074863b09aa0104002842908460a841628cb926c22c4265cc42708522c32643cca11a824dbc62a8d0898d70c74191832b1952352469b936f18aa3442515c32b07f631ac6438a2b194e0c7469a83231a8e4dbc62a8d0e945715245158cb9063a325a66ad141042932e61918c9926d231546494a918d4a2a42515d3690cb24dcc21287290846490c1948323063a28ac6578d0919fe340402084d501d232e48b4810d02aa31d413286c71a1a1a948fe4cb98c7613543b088691917198c3748618945719640028429145632cc69384d5053a0b1426f8b169457490c62a8cb51a82010426a863b01d232d400281d5084e10a41628c8b02e231ec0aa8a2b26c2285a645c659084e1ca4214842304ca1b1c6a286a5173e4de45c54c879aaa4da46828323063a34e46948c55800a10a42118c608a930fec0028429084615242bf857919a63554191831d26d234e46948c611a0915261fd9373084a109c62a857b18d6192c18c832b065a039466c8549195531ae0028429084633946c38323063a4da46a48d371a22318614e8cf68a93132c02085750af6151c2a4800503c61094213864b06320074193832b19a233746478ce1270e3324630875b102212a425584e10a1a287c66b80970e7601749a38cd498c3043c0ce8cda98ab334c1958d5687f74dcc00283fb0b0616042be8c9b1a9e355c6aa8321064e0cb49c38d291a7232dc6828237007e321c15193270f221d8458d84c71aa12c6e087819d1aa122660218473a71607e2220c44b22e2182a1fdc44100860fec9b98005113208dc2398cbd191a315466284c90c7607e43c8878f0fde21042258663000a1c940e8842926de148465f8caf0a5a0b1414d8b1a98ab4dcc65e8005046e010c19381f9196a1e443c687ef0f62315422582af26ea32bc67a9387197612146614c55898632fa239c005113208dc220804307f611cc9b981f90f221e3c3b0874f108247bc62a8c6118d6132c2688d7098d7321c0028043046e07e43c8874f23de1d84635810c990f03946ac4c6b808607c4212842718d6322c18c8c8701ca45da645c64b271d321e0228425084e0c64641c023018531ae0a7837b000a08142138423190e322c35f938c98c34dcc26a80e1190603a431d810d0cc219649b9842708460e1c1c684df178531560028043046e07e43c8878f10821d843c4881126e6329465080e909960434087819318aa32a431d84ab0cc614c46514c55884a109c21186bf064e32641578a91085a0e1c59248998882010c1fd847326e64e2c44c8c551942323464b8093064232a244cc04326e6001463580e118c232e426a81f90f121e443c791410fde21048b58d671ae6320c02984611aba1b142d29391063635d46a08899090a15346b4821519ea0b146844d6783f21e2440880e9012618ec29f84a899730c84021843b26e600140f18d851aee322c07484cb00a611846b386c50b4a4e446c382b303ee1e243c8873b0ec2022c087845b03264c02630c04303e200141028d3318c234bc63c80931a6e11842c38d2b0d7e16948f14093812607e2635ccc11966) (ReplayFast.packedGroup 6 0x21cc3e7409384fa001416687751a42267463b82391962349462f8583008610a42308d19058a2b3c1a4837b075e0eb4049850b09d234724cec005085208d41628acf04ce0d223bac46501c231da1e1c305060e0d441e181a72532220a360c0e70b06010c21d800503c61094214863d0c7e219c0fc877d0412082c1038b8f04f209ec8cf463f8c7a039c3c487910f1e1edc3b087ef10820c14183882b021a112c331866106a20d541e181db0a721cbc0d386af05ff21cc3ba427d85361df4002842508522cf458b82ff04fa2672166c2cd0c7e32c4002877d06a20ccc659463f8b06010c0028425084618fc36080e70efa0d441998d350e1e105c0c9810f1a621d7c24187ed089526762c180430876078c103820d19d91df6212842708522ee45c3827716551b062c18043000a0ccc6898d1f046e120c51581f88c7f160c02182a714c512ae22587f10f2607ea166c2cd0b06010c68d8cbb01ce12ac6b682a703f61e443b08333021a34b40aa80e1190112ae2c18043000a1094211870f082e0ccc0c984ab1a590b3616684771a4600142138429058a2e1c19983511a6912ae0878237269911de387877c859703ac16542cd854e160c021833303f61e443f7844b091e001421384291a3e34c41a882c5170d0b2e32184aa8133015c04c8d391932010c2c184730f221fbc1668d47059621fc2478d4285970b2c65a4353998e20ea166c0430b0611cc3c493871a021e8400281e305360b1443a80cb1a790b2e2688d428133015c1fd80991936325464680430b0606540fd87910ec2039c67b810f05031344651420f890a176c30741cb800a078c2128429041e08343c1873b0bae022c14c419585460af46499369194d026602b83fb013206520cbd36f1a09065665b803f1a2e00141a1834b032a065c6aa857d057a11cc3c4878b0f421cfc0e58d051ade15542b28681046a1a7c3608d530b2e32120e5c005077e17740e54197a70e162c68282a3077e039c0028425085208d4162932715921e241d787b7133a1a020caccb7000a10940e884290dd219ec33981951aaa4e1c6828d5103720efc0ce82c514ed065601f8c630afa0af423987890f1e1e343d087b70fae212c0ca8d051ade175c2ae86090c5e172c6a9419581ce001420c83bf0bba0a0c143830707fa0ffc1818609059a0b2c04a863f0c821ce40cb8353231902661a1834b013232c4140819508ee2fc62688d1e88ef001421482c5162d0656021858308e61e443f78cfd032a33d49c3844b1a361214691428185464dbc67e40998086160c239878d10961e243db87a10cb2026423b828105464dbc6574281850232bc67a93871ade32ec66185d70aaa1594242860f26ba1ba466086c10d010a061df8bbb05060a042a78bbd801a0c1a5ddc2c500091df62c5936c88ef010c2c184730f121edc3d0800501ce065415183bf060e153c0e5c2c5050506569b780c789a2342a04cc583008600145de8bbb10b6039c21d800503c61064213842908461e243c887610fde043c2258197032a06740e583e917862e5c1a98301041e08343c2873b0bae11dc0638d6f013231743be41cb86f600140f184250832109c214842317722e3c5f3835306aa0834103873b15c6031c1d78bf10e6e1aac43c8c6503952eee002842508522eea5dec005084a10a49b78caf17770efc5de4a6383f61214515c7910fde112a40ac6c50b9519763f2887a80af0fec6698c8f102a015c6658a6319561974666833919ca28ac2bf8cd1177603ac66c8cd1077e1364002842508522ef61628b8e97770efc31e83070f6e218433186fd19b5298e66581d102020d2c0dc8a6296870c1c3e087828fa71edc3e94a639a0e3344212842326de33241df8a63168619f454683f317cd2d0e212842316862a4c1fa8a869687109421183f307f22fb2531c42508462cf45318b370cfa27d61fb8b4280af0fec6698815199a332c4fa842508460cc41998cab19ca039c020863d177621a43b0810f0326015c20b4bbb8afe198c3748cdb11861864670405799ca18f42bf804101ce0f9421d8c8f18b2001439284190dd2198c9b7886110d221ac66487b70ec21fbc1828307021e043422581330786076c02b87470ee2069c24187110196335a56dc5eb08fd015e0f1809100ae003a4fac331066632ac26a8ce4902b323c40a8bbb13ea332c002835115b62ef466c84c319b52f6e2aa85650d012ef667084c10e4a07440798649097a336c2918cf519922ef419f8716977b1094213833f19a21bfc1df8bbc93eb27d45ddcd07195527d666589f515b73394515c4cf19b527d69c38cc9000a0d44212842708460cfc66883bf085a2eda40acccb000a0d44647872503a227d42a3857b0afe33846728a2b15b62eec6558c6b19b203ac66d8521060a287c3df8cd7102a143c2554bbb81ce010408691c106092b6e9c38cc9000a0d4421284270846053c1c6933d176e09dc5924a2ba70e3324212842314560efc668870f082e0cfc0c98cab01ce010491f4a2b884a109c5dd8677177127d6665800506a2323c2128427084628ac65589f5029e2b6c5e18bb9071a2f64643833f0ce633441f58bda990f332c002835100960dec67283450c7a19840d9886102561edc072830495b7332c5158cab13ea13746728adb09b2336256dc63d000a0d44213842301d60c143df87b7102a)) (q (ReplayFast.packedGroup 6 0x20ce023816904b6143e0328088849b093441942cb8a1e0b2a5dcc6a7165f21cc41c4b1b8c7626748b447bd8f7a1d023a1c7430fd92b262a98cf8847308e43f840cd8192033439d4a7790e61aba531c043265e112a515c4910895267691b8662929708842b64899882a1c52433c2c504291f3e07984b88efb17ac23d477580ce116239ec4e70d83118c357463f8dce063c1f044418bb615ec220459b8c821b4418343b7876e468a2a4c1eb03d209aa2a3c40b1f59135e1d0837689534704183447781ee33ea239c05d042910663c4917a87871b6c28e43558a1e30b2181c5ed0c2d0c062fb8480859b023c24680b68553059c0ec42a3830a149214cc4631f450a061b0822e84ff1d243c1427da2961cf213dc077021908e63b1810c846f19ec3894213815202ac1f042098d364bba0e5c5550aa6116c0cac01b08fd026610a82f70f621e62049c23503ed02468a5878a80a3015c1fd80510982024c021858301220d2c04c8c95191a32640ca80e703f61e443b08cf7021d026610485830086130404c8cb508e6039c3c4879110221d843f7810f0896130426b8d410426350a04cc0430b06130423987910fde112c3b087890f421e4c10481cb26de32bc15183bf23ae32ec39281d109ae148450f8098839719f43db843b098210a421180e7021e067426b8d710c860c1c18283bf07e20fa468581cb174108262c180431962345423987910ec208e40ce8d1e818f0c1c41583f10cc50246049805100ae0fec04883490b06010c06385830086130411b87910fde112c1048cbf0132120c23b8cba8413010c11b87910ec24dbc2128423041208e40c984a88473130408780e909ae347211bc5831131082607385830086130400287890f221edc40887610fde043c225823906a208dc10483048473130426b8d2f1a62084e29782ca8413190c073800504260c0c39281d1084e135c2908d711a1214bc13b8b2e818f001464a8c8d192e039c1a8823703f21e243db83050c86135c650409180ae014426083fb0122325464680c704fd024602b80930b06010c02884c107f600140488333041209ec68f87751a424e4c63b823903f21e443f7844b0906466468d427b86664dbc1bd83e50b06010c00284290846039c0638d11046a0a6c16281f904262c44558879106aa0eb41d7876113fe2c7c08781db04f31cdc218865d0d55031e07380c7000908269b78583008632c46578cc50c7a082414d81fa84131e3c4208c8a81234dbc1bd8583008610ec260800503c6106419980911962315c6578cc3198a0a9c2ee863d03f631a43c4878f0f0a21042cd85990cc6198437586f502a320dc04ac86f0d5d0246199936f07ca160c021843b098200140f184190412039c13c8d1118ce361c15381fb0f121e443b087ef021e043422581db091e4e3c02981510e76024404a9253016109e62c180430c7a09e413d81fb0f221e3c3b087ef108220ac22586630a7235ea13dd36f0536343a13cc3e50b06010c0028279056607ea13cc63d01ce10ec0f187890f221e3c3db87610fde2104415844b0cc617f43c285970c7e09f2104c5830086130400281e319fa348c69282a710ce1e443f7844b091e347a04cccbf091e330a049c0510982015c1fd80051a2e326c65b809306a234a404c80e7000a0ccc6ab80c78c7a08d406340999a2e001465b809301ce00fc69c809908e615142a3857d1aaa4e1c68282a3077e4c9c18382070f761e9414140999a72345c65b80e7007e13043c887611635024e0028235007e039c00282090425014602b83fb000a02640288d17193632dc9b7803f01ce3414049938b058a084e13c878903f2151c2a183050f2e084a13cd1410f6e1522049c05701260fec68b800506a234a413c83331aad09e62698d5084134dbc9c4409399360a041fd8d17000a326c04983511a524dbc68280e7084a10a45c783330602355c2c08429129610945c7803f000a2c5c063827b04f20822140d36f04172eec68240c7807e160415481f881274dbc3be8d0480a3026402b83fb000a010c2c18093192a323407380c71926082c64b8351046e07e43c491410f6e0c142a686370c86085c650805100ba3274212842909d211748fd855d00460a62105c20b09aa09fa105c20b04ff0ccc654420b87f63254073858300861f3c002420983c60824105919e8477121465340c781ce160c021843b07ca00140f1842908460a040638c97066632a431e86c10476165c65681f90f121e443c787b70f0a1d843f78841060e043c225866304fe076c29c83c3172d031e00283510ef9024e04980c717e232c2063c0930b06010c00280c7059a267426884cf098633046628cbd0b0e192435f868106661ba43878cb3198608dc15385dd091e481c0fc499d8126031c1668005084e10a465f84cb09aa35f46bc8d710b0e192435f868106661c3c6988d7b06a20a9c42dc2c516190b3642d8cbf000a165c11d85830086133c662833319660d440fc878922820b3242dc0050476160c02184d109aa07e43c491411afa0ccc00285971a620d44166c2c50425031e9b780c7195d024e9b78093195e4dbc67e80e70b06010c00282cd19fe0ccc68887cf8c7a216c154c42508461e443c787611082043c1548662859b0014213842908460d445c38bc305c62caa13ec63d060a0c1c331866106a20d5493c86f50d5e) (q (ReplayFast.packedGroup 6 0x10b455b82731ae3460c1f0cfa308be3e6a165c1ff0b6a1c9c2c786c70e461c4c8e682cb1ae20f8474d8fcb958616f45624ed785a64b3275dc2d30c593a6e12082511f950f862c785b50e4e1b1c16587230e2615646be83e10316061c91f825104a6380402492949ae337f459185bf05e62d42591cab7158e0fac55a42cba172417435282511589084e2da855504260b2c6b882b705423a6c8e08b231ec13a6e0ff82129cd73a6c2428e969ae318bc2aa8b5d03fe39ac7c2867b23c50b2e10985b50aaa0b2c8ba858f1f1a470414e8f6b1647027c14a82d301c209b24fec4871d450b2e109917503fe3e6c32c8f8d0b6a155c2aa8723075e0e541d683a7067219fc33d83211dba478c7b780410c6627f46bb8cf907be3d6c1368fab031e061c8c180e1097a3e8c7338faf1f663b5c02e808f059527f62aa8b2304da27f47d580e11cce121c5b08b3907d62d12591c37b040a35c47b583bf1682280c59192f90d0e1f0c75d5175842607fc7354f5794be0bac5324d73839e038a4fec5550aa647a4316917508fd0a061f092cd0316030a109c9fd050218bc739824104a6372c10982b705423d4c6be8f60842715549418d730aaa19ec8ee8dfd1eaa12141098f569ae71c8c3898b811bfa1bec7ae8dc71ae635da941c5551f0b3e0424984851cba469c7c24e738aaa2b0c57c91c1056e0a847c08f61090a32d41098f84850327f41408e72a47b45447d542819f1a1c8c12082531eb635f47b5829d050139ce4fe8e73231b47047cd80e108ca37128b4c18306420f7a739c723046e39ca109c723042611fa739c9fd1f1a1c8c563923f247a2ad41ef832113fa39ae2da85909b972d74176843517fd2b7e7e88ac293fb1c8c2c7871313fa18bc56f82b724a62d745c08dfd04821bec8f78fdf092645a47394adf93fa18bc391858f0e262b7c15c82a11fa20904129918d1b960384735518d9afa479c7f2c0e11bb53f4657c860716152b7e317855516ba2b0c120825315be3f3c24284931fa2469c7354adf92562d746be91ef1ade163c2b785531fca426c7fe90291c0618f48c1924b01c2423c1618e970b2a2b7a7f2c555090a124c7f28d912306117c74c4fe581c2469c70349fd8e46163c38985551fca463415a829d24f20bbc1208253063a48ec4fe8e71196a3efa4fec29d1afa27f493fc0e11bc949e693c927f25030c7491d527f8e4645ec8bbc18322ed49e69328b0b07de2b92932c2f1086a2bdc1f78ae09fcb1c8c2c78713231a494c120926516ba37f48f78fdd22d239c4243831d19f23f92932c7230b1e1c4c8c685c124a71c8c563923d156a45dc91fcac7247a2ad40c18435214948f61f58435156d463684c846508be4634707517180ce116a140d171050219c4389523b8e460f7c0c18435246e0bb461383f9153d48de58583f515e547f631e80e7060d47be2aa831d1aed478e3918dfd17020e9c1908b4f07be0fdc0c18a70a3bb37f41908d76a383470415b82b51ccd470672e82b91f19467e62b8cc71c1e01748c6d183214135f62aa85531af945ee178843515ee0fe452c5177863a0f7a140c5550aa63714032924b05020b4c6bb8f6f1ed60efc59f85bf168145c62aa85531b8a0194925828105a635dc7b78f6b1bfa10d41df82f3166d45be0738c8aa2d316d4391858f063a0f7c0c1843501c24294120825323ba375c3178d86a14b2b1c52a83f7156d3aee43786aa9bfb2e0459f83eb1b2f10d45a74d878df62e0267cc72304260f7c0c78cf89afb0b4c116801b052935de39183dd07be0b4c6bac0a7052935ce1b08d609ae30b4c1494d6f8aae154c1b08281003a0c62165c1e7059532462be8c908f5310fc3d44d6983de4a5a56fc2ad15bd0c5e2b58316990304e46404b1b898e2c6a2dcc0430b71110624284409acf4bdc9784d61a66e365a67bc5a119ed12ae2c184aa9abb00ec6b04a2b807a28aa107c57b041d35661558eba9aa3033c9414d4f82fa4992691c2ad1a4533960a38ce489af04fc26b43c987e20f226a4c4d92691224621d889090eb079443a4cbd809232f226dc4db267123d647a82e305ce23a247ac8f505c2244a6a0cdfd091e37d269ec62f158534be22f8dfe9a5b4c2c12282511b85348e0468d1f8bba0a1268ed26d0521346e2d085a30e593466343835a9a2309a42c482709a13027c04d914e9a0f15842ac85ca99f701bc22c4cf98bde120267bc5e70b0a15b267ac5a908b533b603581d899cb087c1bb4cdb80ea1b1c2c78cd9849e4c2a66bc0d303b1332e26784d51e89331e2cb82149987430c86286f9217d32fe18f831b037132f613291b8997747fc117813d247518760e6861c9177077c0ac48b9917222ec2b64cb99972123c24290a49973425424490908c3b06dc30e80bf2275192e32586808957010c2554cb5813e0a5a656c7230e2132ae90e92b302ed32761ef81cd06e132569348087018202fc647d13b02e132360ee927e991718f41824c89903221ba643c58f236532161308088990348f4271466189aa1982635d14f04612c6e0ce86fd163516e62a1854d0b6e16e49a14c69a68207e2633c4830895319612d920098c7027c14a43558986120c1aa4c5f858a026262ec03b0aee0ac412481f698b3128c5bd4c578b2e014c1218214985b15dc0fb4bf18d0e20da5ddc5ed052d1ef640c84e6859710fc16580eb0f79) (ReplayFast.packedGroup 6 0x423267cc58920b60e2c0ff8ac28ddf10b45a242d5a39a0b540ff8f8485ab18040ff8bf0817b02f42c3858f1f160adc16a8d970b1e161c7c586ef0cf62e02377c7230dd20fdc6fe916914e10b5605e82d519f21bba76bc75705991bbe2c785871f323e2c15b867b0dde399267cc0bd05aa161c2c78f8b056e3e642aa91a71f52121433d8b608eab124c5f845e58aaa154c07180d50c590b5616a83a705aa08cc2c785871f16180415b85e504b6460c7ac8fa100ba16740708e65168a0bac1fb821500061d543cc45e58b1e161c7c58601056e09b43918b4505d60fdc1f58b1314ce3b5c59c42d58b1e161c7c58601056e10d45f840bd8e461c4c2f282d5056e02f45c086ff0df63ed205ec4350e461c4c2f282d519f20adc7dc86fb16a60bac59080d50b22099c05e80e29f271a1c35740bd856e15548d38b61017302e47cb84891f2502e6242848f1f4d000e05e800301713ee63188cf9056e0dec30f8fb9228e099c2e48dc71fa22e0c23086b110f22da4406849b090a2d827e8c6ff1f6933e615b8cf9170237f437d8d97158615642ab872b0e460fdc1738a71163a4b340c180d51afa07641ef8f5d06c603d418f823f036a371c060806122b933e621a82b71b063e1216ac5e50e461c4c2aa8f8b1f1e3e0467c82a123823d8465a809f052a0b547e882671b7611847c18fe9a3e2004403793069fa310d47c38fd116160bb46134fd19f0e181c5ff82ed15bd3f1603391f09f0f0bc430182ef086a2bda67ccf8119f2099c6dd85531f1211847c1845709d23e1c26484f716e53e2637c8f8899f333e45c08f85958e0bcc21a8b5299f333e42aa8f8516b933e63008cf89b0718045f84cf997e20eac2e94bf1968a0bcc55c45e58e461c4c0ff85e48ddf124c5b045e58b12155419a86ef05720adc1508ea1216e425c78d9001196a0c741de902d19f218f407390a7060e12142f246ef866a16242aa8723086a1bbc5f8925305e62e046fe83f722ee29c26bfc18307bd2fc685b90971e36010426a8bf10882429c8d38ea109262d725f8c2f30e3f2b1c3008ab88def3fa411f8e3c8ddf2d3c5a982cb8c022d12109c0630ab21554391821317961c4c16591cd0dde3df4216871f0dee0a748e08f6b013e0a541698af59a220d341a280f1225d1bde37b8fba8e3f018c1098bcb05961bbc7be842d1f76473439187130e3e0a747b58d7d1eb608f48028af28e3f3df47dd842d239a1c8c38986f79fa22d4a377c58903fe422c21687270d8e44446bf8d83239a1c8c389861f17e20a7480e8d7d1fce08f457b8af515e61bdc37786a31f8a1c7a5f8d08b085a1c9c363911116a62d4455b865b071e2d242828a049797161c2c78fb68597018c10985590aae155439587230e260b2c0ff8fb71f763e6c1338dc517e20a748e08f6b013e32d414a82d5074e2f2c17883f307ea2abc1ca8183018211841ef81d91f460c3c037915c9797084c5e58fd1184d2f2e1098fb70b920dec1ca861f1fa230a45e5918d8e6a48ea5f8c06304260b2c0ff8fbb0e461c4c5f88fd117012fc603182130c3e1c8c38982cb03fe337c6718fbb1f6e17241d38bf1085e3edc2e48395231949962aa85530c5946361bd861f231a2e0c59a923b8d0e484631a86af23df21cc42b518d9fa2084a85cc44f1f453f3606a82d897e32d3c5a98b510dee1bbc31a839510aa2fc459242cb8e461c4c03182130ab21554165829d1f9a47047dd8f6b013e32d46be82951eb6401491d83d3061e0b7491b82ed0e562bcc11f8dc5008a4a72802c2f105de10d457b8fd18dfa3eca7e6c29d056a15542c492791d8a4074177928119690b2e0318213059635bc7db4fc590b218d26b7c6c50ba50b2e391871305962e046fe831d07be060c21a8a7107ee2d3a165c58924a6452417982e905963f9c11f8e3b086a2c4406a82d901c23b145a29151090e43f22f2c5e50f7d0b2e2c48d7d23de40746b78435166e0efc8274213a16a16247c640638aaa16d410980630c5e0b2c15b82a11f8a163c8e08f731ec2027c128829505a609ac7394fc580c6084c16582a1056e18bc2da85550e461c9c38986c71f8a47047c78f731ec2027c3528251052a2c24169826a9f8b07fc2da87270d8e0a8415b862f239a3f141288af316120e041c686a515ba27ec802813f1afa0dda7e2c2a1056e18bc7f78d7d1f8a09047e842cb8c5e47342da8b4f0596163c7e68f73231a09cc13580650aa61c8c33d90b9170237f411883f705a64b34538518d8b1e47345a78fcd1ee616d43918ac304824c2c7a88d612173155433d8dfd061235da7e6c58f0b6a094456182730cea2dfc1c68e9b810e2842165c62f239a2d3c2da87230e4e1c4c3638b8116fe0b2c2168dfd0df60fdc7bf8a7103fe4b345618d7d04823f32165c62f0b862b0c0ff8f8f0d4a3dca031c2cb00c6163c8c640638596084c8e685b50e4e1b1c0318f8d1efa3eec14e8251085a1a947b58af5184a09ac16991dc80c707fc85c829d0e461c4c8e68063246e094474d8d7d1ff5018e2da87270d8e1c8c38991cd0ab21cac17882e505de49948bd8acb15ea060c96680d507be0a240ec80f504020c24016913b00c6484491fd06908ca380285cc5b50e4e1b1c8e690b920ba1a9412881ff22e9478e61282e31765477617882e5173d45d658482f115e90b2e10991cd0b6a0b2c7c68f7d04a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4438f474d993a47247be862f0ba63dea27cc5570aa619d427c91d30a0e140422b86ed1f4a3e443a28abd05e62d223a2c4d509923b5425d8f9e8ddb1aa41798b47089e2d2a354ca77157513e633a8fb90aaa1cac39184f9064a1bb48b383050d520bcc4618db91ac247cc7878fcc8ddb1c8c393837306ea35f411281cd07c647cc9b385e48d533dd4354844917e113e639386750d8e3ee416185530dda459c3a2875d0e9a0bcc4618b4709f208f43cb8ed31b3a3b2c0708d7d1c823b3401e87548f2f230c33a82c318da140c3cb8b4898db451c6e38f5d008203846be8e691eda1d562498d2323be4d2a27ccf751efe3b447bb84d5089e2d2427c8b4a8e9b1d143a687551dbe3b4c2818abd099e3b623aed1f108ae13c411283768eab154c0aa875d0eaa140c55e879789aa134c7cb47558e4e1b1c8a380e10eaa39a23aecabb1b8e36f426a8abd09f22afc22b844f1b7d1d367ba8f7f1da2135435447459f363df47dd8edd09aa05546e2874505e608f45a38b491eb613e491890b916951d1655e8abb09f21dd485c8abe8ddb0c147ba8f7f1da2135435482f30a062d22354c50315790c161bf8383156d04be02c8063066604bc1d383ab0ba61642097c06306360cc4199837b00b20f942aa861f0e8a49e436292810466099c12e8395075a1d34318812f14262814500841b05d61a1c4ff8fcd1412150418284310fbe1f6c43988370d5217943758cb508162852182c55503ba17944f28409196904be30f83e506f60ccc198831b0e8a49e4362874d0c621bb48a18edf1d9e3674765863d0eba0bac0ef84310fbe1da445d812f06091d7630f8b51164a118434381330d5e21e45a3876d101a127c0e181588ddb187c1f2837b06660cc418d874524f21b143a686310eba371c6db8db301ce18f437682eb03be10c43ef876902ba0c160998131060a1e5c10846ed9b8e31b4638861f16a22c9434386af10de32b46e088370dda2d4a3aec63107ca0ccc93c86c50e8a0dec2aa81530eba0bac21887df10e640943578687161a3f342f28b27196a18042058b348ebb15542f28b45234e02e23a6cf9b1f763b747b78dc51eb6010426a80e700a64634086875d0e9a01f28c6c1531ea7463439c8f52a31b2d448c68b24a503018c02c8d6f24f1416e82d8bf0a4f30ccc2c85177a6a60a12853c86f10f61f0c3f2835d038210c2812d2d9195a2e0a7bcc3cf014e49b2787c01b00c233e61e7829694ef113c55f48c380f62ada3a2c5530e8a16f4317863306f632745a88395075a0bac5998a13163e04cc0ef84310fbe1da494585b504da371410d8cf505311d16317863306f61c8c1d783990762474c3a28dc5214e358455b82411eb51d162318fa309fa115a02cc06300b2080619791a280b3080467c8f7900c601645a74441886229dc3ef40598b12163c1f2872703fe0cbc19d832315861b1c5bf87371f1242348338f0f204a2d9426a8b6f00b210c40ef80c98a0a284202cc04109aa1104493892b0c3e1f8c406877901ce18f426a8041093a126c02c80c9019a1d143ad87e910c21efc087889111863234183420195ea468c57a8f7919f2018c2c4858f0e4e1b1c31883e503fe080419d8323193a45dc93c91c923a6495c8b3838507022ada93cd0670eaa3a4a8bbcfb90e4e1b1c64e855922ee474c92b80e124a71cac3918171241a32ec8a451d393e20bcc5025177a39245dc0708dfea3930e341c78ab6a2ef419c787815322ee459c1b9916d2462118483951778d0e225c357823f10f62adc8b4c7e50861459e59282f31565429e0ef84310fbe429c8b3514983a644ec87dc09f05b1429e09a813309fa2cb282dc60116a540163458fd1889e139a7dccfb905d60bcc5584fb9956e0ba45884fb582ba04b4099837716613e9e102821925f53e3e97183749ef3018c67c8f789f130e2c7c3d1a3169d3de62c4832f0b1e44448a4856f03fe422c8d1833b06463d2c827804109aa474c9b18ab69ea718d48e4843099f333e457a81ff0b12163c39386c716fe39ce2e18ac29b2f074c0714d8788c611948614cf98b12163c3938af50d8e468c0ff85bd193b2d441798ac495eb0cbc03142d5826622ea165c0f7097d084e5a38b4d168a14b405ec46f21f5018e2ac85550e46018c10980bd05960adc1508c9d23823e2c7b98f610b0e027c389829505a60b5457a82b705423d842aa91c1013e0a541698f53047a39ca64ec2a1056e0ae48e685550e461c9c2c785890e261b1c82d8ea1200232d404f829505a63f4c11e8cf91b0e07fc8ba838115ba0c2464e4d8783fe2bca67cc2b705723a8416acf8701c23442165c063042602f48e6872305aa0b2c5a78cf9085a3dec2c387131b0e3dfa67cd1cd169e1c8c7c58f730b0e1c4c7c78b8119f22b0c2e48b7f071a196c5088b6f02420d3267ccf73239a2d3c12783891b7628440b5834c859702f48e685550e4633e416585870e26365c5a9842d1eea2d8424984851cb6469c7bc4d978b0e180437d86ef1efd0b2e67c80bd239a1c8c7bd842d059608dc5a942cb9ef610b48e682ca8ea72adc166823d05d21d4c7ac87a11afa348c7b44cf9817a473439187271f163dcc2c3871319f23e145a985c905d62e0c5908381071a2cd450a84d78432135a67cc5871f123e3a16ad1cd0e461c9c2c785890e261b1c16a8b4f17022dfc67c842d0df6) (ReplayFast.packedGroup 6 0x30d641f8f9a985715542a98af585ba18b2565c2e505de16f456a47a98f52359c22f83e1107f0ae472f47a99cc20ae47d1416381aa1ea40b1439b8aaa154c1cd862c8a030bc41728500880b0a847b1439b9f12018c01b8af51ade09742aa872b01aa337c7e6883f07660e6c8c881d91b6e32d404f8407080a454406180b900220054025814d09ee13b47ca8c2f0c0630c241fc06315ea3e246b7825d1f9a337c2e4858706f60f94391861f072a0eb45659151195a02e42918c371856290461c8bd117fe30d439b854103be220c20f86870d9e20fa565c063006e3f342c382f11b6e454465680b90c06300a3a2c74505e20b941778aca9f4b063c1f14ad38cb2164205cc0b91f563e6c2418fb28e8b1d1457982e315a53e7e038822c9f2f36cc1208dc28f3301b43cc4f8f88ca3e6a7c4caf524f2018a7bfc6030c0a2bea7bcc5531afa1d4c097cf0f025e0a847b484631ec9399e7b5829f1ccd3dbe06b90fa9e1f371476ac2a11b693a6e15c82a11cb131c639b81df18e138f60ef844099c704d40998bdc99bf073c7bc82d899b738a471e845f1c3d333e03784f108b91eae22790ee8c7318e4350474585da0b845ce46a18e5611748db801b19c518e639584f119ea006c06c8cde8a0318145c942cf889e181422490c280b33ca46658f4c806f018c02c80371daa3e1c2808cdb00ea0f94393874d16fe0b3c12f8e9b0e6e077c1c684310fbe1da47da42cf99b614043a68b7f00ea09ac0328e9b040a1cdc20d892712560f942b785530c3e1c9c0ef838d08623df46678f7b0fbe1f6c2db87690f8a1eac0ae8fa703922c7411882cf1f1e17741938f7f0d4220dc375863923021822283c44916b914068d18ac319b614045bf8f8916fe2b0c2e985c31ef514065a785571eda161c5b28fc51e1e284428085070e8a2dd2787c3891eee113c7874f6d8e4e19d43634cdb8aa61c9c66d827304d217245bf8f6d1f0e0d7e1c6838114220d7c5984f6d8ea629da66dcf871586336c5bf8f890ba64c2a66dccdb0b0e2d942ab85531eda2844280850716ea115c3a2cb6f089e3e443a28fa499b71c9c66d8d2c9edb0e2403d8db89dab00dc0318ed525020e9c1f28b4f075e2dfc03a8f6d02de28427b6c73706f6077c21887df0ed205740998f5d872a2cc276ac03700b2018c7ae83a71ade0e9c1d58b7f1daa28441ce85e51586154c2e18dc3047e2f2c7ac4ed596fe3b545614f5d806e016403183e5169e3b649404f0f89fa2dd276cc37b075e0e541d68b7f1662284439b868703be10c43ef87c510e64be4102826d0b6a1aba76ac07b0b86370a53bcf7514ee36e21f0c3e11f6d3b4e1e68cb499774ba45af4bcb8e561c8c65d8bcb045d3b461338d6e9d9f27fc17489f09b6f470c6e284611b6e3e8a765d33310dd36de39591f100360364671c06f19bf49b48b982d89797004427c492fa28a08520b1c72b1f9a0a6404481631ef2076214cc72b00360a6403047a98e463584032839d01110a6614c8fcc8f330d94117475380e2116a27cc09d0362030a14cc3cf24d904be7db82991b8900de09791a3025e0164031872709f21d343a985b50f322f2c01b825f26ee1ea442ac0750702021c5048a0106ee04b40a58a0d0f671a146e347a9810e2812351d27d1011167e39a85871f763d6c351859e8bc7021c2f0ca0505d627fa2cfc5871f763e6c2da82c303c610ec6718cdf0ade187c31a918310aa3e8c41b859d00ba18e410a914b0f0e178c2f0923d1ed500de0318059025e13e43a98799179615542a98db7006e18b21afc13f24ae0c940b840378c6209a42c385b505860864169821b23e20d7c01b859f07022804594844f09fe2cb22cfca05168e113c27f8b4a806f08cc2ab8f651f4a3e442ee80370702280427f85050e8a2caa01bcdbf006e0bd43d687b30f421d3c8bb435f84d208143a68b5114262ccc20d8b670a8224bc2b7861f09fe2ddc3458139089e139c7b28fa5103e208c40e880b0b3e1f2441c849b06be18e41e287a89b6f36dc7cd4bcb9efa3dd45e5808701c24b8472d47998ea616d43a683e50f323b2c03a825f0e4e0f1c1c68387164a0ddc096814b16961a145a38dc7889e46ec27388190fe50f1e30f872716a237046e3837f1f9a11ac5998b6704ea1fcc1b987cd100a0bf4184849f1682071c1e34ecb8e9a15542a982690f2e0e34720c387164a08643164dc78e4e2d441bf8b3316ce0ddc227814b16ed37063aa8b509b6f09a46e284611f4601c48f847998b0e08cc7ba8bcb04be460c7a88f770b3a01743cc92649b3b2d146b8c2eb16251e6603a8f7d0c623dfc16182150f3a1e643f787b101c20bd472d81df0862124c3ef916b248d31c697c8c6da66210c25e5cdb904d23dd42aa85530c5a086c8f88a7788c23dda3a9c75304e61d342c8833f064e19fc53b93770b7a3e640438a051416142c1c0844922da2c9a53bca770c5e3b6c7cc8fb109a22dc41c68b4894ef35c45e5479796a20bac1bf8b1f04322cca3aec38114011d561758b1e8ea73df43178f7a8e9b1c9c33a85c90d8d13e67dc875505e6018c02c812f09f232742df874d23a6156439187270ba63dec7db8385049e08f48b38dc31eb204fc92b830b02d603840bb82d71db6399405480390ea63ea23aacab700b204bc03184f90e9a474c64e87230e4e174c2de8f7b1f6e0e048b39257064e)) (q (ReplayFast.packedGroup 6 0xbc48d38ae90cf2038452c8ae90aaa469c575872303f6337c2918af10d9714bc05e42139fba084c6ea46a1a02a118c80e467995d603542ac85530e561c8c05f80c1046e02c40d88af703b2148c6d9814515e21a84577852d0f5519862aa8723200632d43308afd234e2be4854846f0d962c1a330c5550e460bc457591a715d242a423786cb15e10c166f28d7d1ba9084e2308fe083f7154c6be81bf8ea606ae6f2900d08c2405202fc5550aa62bd401b81bf048e091402f81ab16ba05d40708d408357017c01b81bf048e09241798fb903560c145f8867914c906ae01b81bf048a091c02f82f320b605d60708e00816303542ac85530e5602fc06081b1081a076411b81aa80bf00dc0df8247046a09141098b4f05ce2c7465f8b230cc22d3c53881dd07ca2d9449580af03c215bc5c088830fc61f6c3bc8b5d0a7202c40d481a7007e071c0e2817503f61e2439d845300bd32fe0af8213037e2d3c1738b1d01aa00dc11a8245015e1cac3918b81197e29c40ee83f711061f7c3f187c50ef2372c29c8c8d034e2cfc0e2817307be076417e836306ae2cc265fc213037e00dc12381f10aaa372c8d3872301c2360c65f8dfc9b074c5c70384891c15084e01b81bf048e08d41798fb904262c8c3308d828cf31c8c38885870cf203845a485351c69360e53283e51f722d1c2a98b53082e2fc43009255169a063c16b80e11ba9084e109815f1f09084e01b81bf04920bcc1238235048a07c41098a6505e62d1c2aa8d8307e22cdc07091a717e218046ea8e2f1afa11bc31f8b4c9b0703846c1931684271cc47dc80d50ab21554395861f017e030411b8bf1234e459c300863510ae1f1498d8b4b028a07640c282129647154c7dd41bf837e198633d8cac860b03542ac872b0e4602fc06082370e2e1c4407081b1036619e433881d924a6051428541bf958619848d18abb0aaa1c8c56381bf14aa4294182841717e2469c92a8ac10d97063c291430595861b2c5f88601216106fe56391a31f7203542ac85530e5602fc060823717e2459c3008b23037e06c40ec8db3229205148e986a10dda0c1483a4b239f72035455b85590aa610b459192cf028a115c3769074837f468c7dc80d5018202fc11b916720ba0c1407091d3023a494a0d5cdb324d906a60d481bf03551b2e29c8ab88cc330ac5618fb9156e1ce41bd80af006e15bc2a9861f03ea1e3c4208fab07ca0ccc7dd8a5503ba10c43f187dd0fc21de4400885310b22fc47e28ab508162b1c30085390c6a1c1c38481ab093216f436586609f8b1c8c1de93649f77035405f81b108120b5c9364fab806e15bc0fa878922822b0c55b873905d63ee41bd855502be3e147d582051f9a32d47dd8a55214a077421887e110b23f14317919e9f771c8c65fc183197e0f7a7d5cac302be3e1455b873906f63eac52a90a503ba10c43f088591f7632742de8fc5956e1ce430f8d830c693eee1bd8ab703ba1ce421887df0f8a0e648b3931b09fa2afa7d5cac302be3e147dc80d5006e07c42ac80bf01822fc43008237038232741dd913b259e174c5918f798b7a42d211bc72b227a4b3c0ec926d02fe089401641c18cea1b142c8415f8e4608da0adc15f0382056a6e4c45f1d6d1e6627b8abe8b3f07140d24405855e0acc1588ea285af1c8c393879905ad0e6e22d80d905b1018e0388cf4806f0e6c8d185550aa618b401b84051ef20e6c03181ff1b92021c7d585c904be399c11991510b0e32b405c859f17fe30dc1c68a408b3f0bc46018c010c06167a7d5ce670aaa154c75d826a8c730a847af4299830e44ba031c405073600dc0318f7923461cac3a280d50c72161c2c48e671afa337c14c81d902ca47cc044801324da2b661e683488c733eac3a280d500ea1cac393858f00921b1c1918e9b0c723eec66f8373111a204c0ec812d15b22b741768385178d2b76579838115b92b6617882ef0b7a2bac56c8aef0d0e371a7ddc7270e4635840329257011118e6024874501aa1cac31c8d7d19be0a640ec816501113de607084049e1f094411e8f589da71cdc7d84405880a179231cc6391d2a0a7c7fd4dc9a5ea3df231cc2b9054239d2202c39b23460e6c01b85550aa618e46888dc90b121d4c7698c6308093b4e2a987530b120b4c2024dc983fe09ca6dccdb705da0e3c51c4db793f60e345794db380da08ba53bca771bfe09046e44a7784a608fc7e44639806e0e6c0318db90ba629dc284863894ef1c9c2c487450aaa3c3c7e68ed306e518e62c487450aa63c3c31c8db714ee3de46d98fa793f62bcc1bf8adc9ef30bc4177860515d13c3e2a98d7d0ea61016787840508c23e9a6d9c24f047a36ca6dcc0370e8a03541cd80630ab2155c2aa872b1f7636e47bc8cdf102607648a4804b234e164428280b908ee3e547b6cc2f05e22fe26dcc063006e0e6c7dd8f6d0e4e16446dc888d1ef20c9c1b94f8f9f6e3e3c6e24db99eea36e42328f7a9f771d142ac8727009a0cec1918fbb24ae494a7ddc7270b1e1b1c191804d0ab21c8c7dd888d06ea44f40e680bf013e0f8c65684169f7701342aa8dd91f6b32d404f8f898812030a74dd17505da0bbc6124dd99d360a847fc8dd908ca3fc274dd23f2115399e74d8e6687370e6c7688f889f6729342278a469f63077c8e24faba3061ea27d4cbff05c62e8a202c4051f353e9e7b282a11f45) (q (ReplayFast.packedGroup 6 0x124c7544d1f96f218045ac47e183be1ce4395861f0e4e10c476987df0fc204b409987f510b20ddc0ec846d0c6a2c9c66f8e9e90ab156c02f8233006e15542b7855303ea1e343d8914305e90f1e12f85b500ea10b442a83c726ed215612f85b50e4e0e3442a42d585aa33be2ad805f046600dc2aa856f0aa618b416182f70f5e1e2c0fa4b079c7638b42468d9885ab2c1c2ad926501aa0b540714c679cda11cc7534b078bca154c2ad803703e2017c134875304e617242c391a3046615542b791a724ca0b0c169821918ce2c1c70a8cef1bb92c1e16982c30aa615bc02181f70f121e443c687a10fde1ec442582f51a3e2c1c43a8e2e9a3f347c242820f10ea379c5af4d1f8e4637e43888e2b1976123c1c08b2698cf08cc01a81f70f121e443c687a10e9e1fbc3d8884b05ea319c63f805500fa1a8483088751fe131fe85d8875200d319e119846118ce31fc43a8d1f20da0024350807c98ff404480b8485041e37545af479796220e344ff46a1871a1e5a318c3e50e250b562aa803700be469c06e86a104ba161c119856f05863f347b78cb51a8218c416a8fe918fe37347dd8e1298ff010c0fb87890f1a45044258c7e9b9f121443f4c7f9bfa11cc6eb8dcf18fe37426fece291c42388c63fc6f9041d0b562aa805f04ba3f3465a8f6f0586469c06e85c90b0e16d41bd8233006e15bc01a81f70f121e443c691410e9e1fbc3d8884b05ea3fa416a914b08e631fa16ac46105aa121424790e285ab2d7c43f84610e461c445b08dfd0cb621e47f190f10eda014c10884d105aa01f23fdc76f0ff531fe7ef8fd718fe3f628a5d0bf1986454c85d5149831e061c25e4d418aaa1a8412e8fcd196a09d47b782c301ba08cc2b791491a82387402181f70f1245042398fe91c4d45262aa8fcd196a3dbc16191a701ba161c2b7803503ee1e243c891410fde3fa4109914598ce11cc8614c6788c2439c8778c6721de133c87b46a18aaa154c3509143858618b2350c1f104da08cc2aa856f0aa61d4c8d3914318c61a8431791450ade4522350c56f0d42389c71d845f1c39450e2aa91a70aa61d4c102856f05a6450c3179145229300d40fb87890f42452480984612015452643a90e5228f118486451459bc638b443a87a10f1207dc0218e1aa28715548d3856f0d4235047178cef90ea1e8467746a1806a07dc3c487a1228621d43505143a1fa118c87350fb82ba457c35550b9808600ec75750a5874e2d3a82dd2fd169d0246239809103f140960a583768fe7127c40287f29f773eec239501b9b1a39ec2318e7e9fc31cd444b4fc5808607e27c2ce6f1f0a3ad27ddd14119dd3eae7388f851d6d335666a87889f4f1f6442e4f8588a6114410a4e07a03a403422f90149b933b146e48eae8c8319043c24dfd8cb61ac26f3cde71bba196c43f4dd58cb6112a6e5c483203535066f282d31ba932fe2de923a985738ec86d846121e52c1e16981be95e340746f28465201911ce2ce847280bf30ac02f461d9d52224c87e8405a192123c87c405f80be00dc391861d056644b415884050e8a35f466f8e7122a208d475f8af115f22bf42378523160d2bc615882b3225a454475f82350e460bc45758ae908de148c578461d80be00dc30e8b4f15860b9c1228249046a091c58e80d516ca2d742ac80e3230632fc50884fb16ea113c6a087f308d5360e0ee83f711053506395861f0f86201498d849b166211bc09f8cab16f532fe5ae8af50e6e1ccc5bf8b810ce232b257ac1df15ea2dbc28184f716fe458c5ba4af583be112423687fb0fca1dbc218815b07ca040408481bd14e118767dc861d05e62d1c01b82470492091406a8bf100be07c430f80e3197e474c03f8cf509f61bb45a5846b0fe62bd440288190e36473c0e484e6997f3ee406a80e30e4632fc39a8731193a2d4c3388710997f460c5f8861f197e29945a38b230ff62bd43b786ed02b613dc0848b48997f460c5f88b470c3e2c8c3fd8af50ede1bb40ad84f702022d2422484fd0ba606f493c9066964711ac23686ed08921b2e27b8b488c3b3ee406a8bf100be187c55b8abb0e72179403a91830c3a1b2c8e984fb0d522c8c2de850919391b2e1bd8abb156e1ce430f87272392327433a86c709fa16d455f86a915ea46ea30ec03703e2017c7dc80d50bca460c03a8bf115762adc39c861f0c3a474c27d86a90d962c8e2358af58fe61fd44028857093618d424684851d4d1b2e317816f20e918768c1807517e22aec55b85550c3e1b2c57a861d03be1ce45914af5956e077c03a8bf115761ce430f8af507ca2c8e2188fb10fbe1f8c3f081c90fea203442c846d093a121431a4af595762fc4391929b08f62b042378af50c021c5c7c24af5a1ce43f437684fd0ba51b2e5f8862f0b7a32742818abd08920704834461d87ca187233cc8270fb913ee2ac85570e561c9c0a08cab09ea13ec07b84bc8cc31d147dc8ac28c3b057c8524237807608dc9a543058076000c11bd35503ed017e615805e83f7113c2de90f280bf00dc02f829b056607ec11a824701c20c120fdc05f0e8a00dc14d82b3055e155439186610cf22bf48d38af9046e296c07081fb19be148c3658b06846f03542ac872b0e4602fc0608237164602c40d881b316160764291861d160e3e9c29690868f5705ec95892c28cf3017c01b82af05660a6c33087450aaa) (ReplayFast.packedGroup 6 0x47ea058c0b10e2904de01b85850b161c9c0818d7d0aa6018c09b86c724ca1c8c2f282d70c321c5427c8011073208ba09bc103006e16142c585fb0c3e04dc17882f30e7232742de863510be1f9430c8bf10342474c28283591579068639191c903be1d4a09bc10324ca00dc2c685850bf6187c2f28619026e0bbc74d8ae90e6a16f431a885710ba1fd44398779100206844fb85050fb22bb20d0cae90aaa469c05785850b1617ec2ad87230e2a02c452c81a10d5e1a1457784f715da12662248535093106860ed83e508162b840bc81a1034e055423683c5890638b209bc61f156e32745f885c10e6a18d442b87f5026e474c2828b4906b3112486084ff0dd904de55b85c111862c8a081c0370b1a161413983af24ca00dc2c6858504da086c67a866104320b4c10282730466162c2b781030bca186405783ad15060dec391861f0e2a0f9420a840b066204dc5288c41155a30dc44c8c4709ee137c4528c4a826f106c39b8687214e1abc63889eb148e290451681dd0a8205e421887df0fc61f6c3e28779106e0d741ac81a7034204dc1e28535269e4cb2569c1df18d92a0e5ef8a2717aa2f440ef873706f61c8c38a83e5082a0cc42188a8311321f7c5eb881d09ee2f746718107889e1a142734103a4ca00dc2c6858504da198410c820504e608cc161858b05f230243d68619075a2f1c20f8c2506f61c8c51c813325f21f1c3e2876d0e2a15044ca8991082a102c54f8be903b605e40ac874b020e040c0664a2190a621c250cc13302b1198601b858d0b0a19841d782728cc300dc2c6858504e60eb433048558e6a48423ecc44920160a6c7cc4661806e16342c2827304da198417882050b161f6442a8a3b18161864600837b0e461c5420a83311542226460984f709be306c452c4a1089e320244cc4490a6a042479348558b1a1614139837b0bf6187c3fdc735197d1f6693280370b1a1614136827304320dec33082f10b1617ec391861f14422f242de87350c6a215c42e88730ef2179430c8bbf0e2a1abc05783e5082a102c3428a7f176e2f140ed817909ee069c29a8bc28ea71d342184661806e16342c282730b1619845a786190e463b643a6c3e50e2907260e4849e8cc300dc2c6858504e60eb401b858524ca16341368219040a09cc1bd858b0bf6179430c80af0cc21ce43a68a010ea60ebc50947538c3e32fa3a6c3af03be0dec39188990e721c8c30f871507ca102c2188f530fbe1f8c2de87c50ef22d7c5998a7316824c6c6468b770a6a13dc5b84661940a2c9432083af16a119062de8fe0842719843a28fb9169e0b9c58e421188ca118c7c841bf940a27fc1758a1081234bf402fc05f05ca0bc450c405f94720b8c50e403f8086112a01bc55324ca156c01b805f007e0acc14d82b1037e02448b882671b92096c7e6808501aa156c2ac85550e561c8c04f8cb5225e061c0ec80f507be15547da409183e2024413682d30421024606a80e30aaa469c12e8fcd196a027c2c380d5058608cc2b78fe9012108462a98de5203a118c10941bf8ab600dc01f82b105360acc0f8805f24ca06fc108826b05a6038489642118aa607c40df9171058608cc2b7825f042207c40df825f1f9a161c04080d50ab615642aa872b1ede32d48cb912f030e076407a8348837f09a41698553037d084e3a9901483f3210c0a64091842607e470e8e27008602420fcc03503f21e243c891410fde45122ecc3d303b10f1e2de8c1a85ab1a1c1c386ae842339c475b90b9012107d617882e50b7a2e7a0f0c5330e11057e9568158807f00fc677413181f2076201fc55b078e00dc0f881c10ab600dc02f82d5078e00fc39c82eb0836021c09893771412021c03a856f0c3e15042de88a506f608cc0f0839503ea28043c4868722821abc43c886f10ee1f643e1883710b211ac31a847308a2176432083588263156c01b805f05aa0f1c01f82eb04b6099c1bd823303e215bc932839503ea1e248a08fcd01aa1ce4042808100ea08cc2ad85590e4604c459981331f620f940af8b8307ee0fac5398b410512060c982912e8263077c39c855b0ab21cac2de916302620f940af821102ba04b409981d9166a029c1fb8b2d235a2982108c76d10f22b4c35841318e563b4c0968133026207641088cdf1fa51a863fd815c876b1a1c0999160807f0b542ad805f078e096c1338233006e00fc1da92650ade154c16182f522e22d1c3d687af22821e2c0fb803b01c23e143178faa807f156c16a83c7007e0e9c02f403f8ab6017c1bd808700ea08cc01b856f140a2d442de926505860bd43d7878b03ee010c01f846d0ff6056a1e3c55b00be1d342ad805f006e07c41e3826b05aa08cc2aa85530d4203848c1862d058621546a0c62f20ea117c83448558aaa15bc8458e931aba00ec3c487910f421d5c69182cd1ff241ec16992a08d43156c02f803703e20f1c13591a305aa021c2aa85530bc628147208b508bc71a842f1937704321d723f0d15113110f1e2ad805f05aa468c42a83c705d6097c3f08b1f1f9a03848a8898916bd1f862ad805f05aa097c2c385b5010e01d4119803724ca03547e680e122a21f845038989a23e3a5474584851d1d1f862b787230e221f846a08e8b20c241ac834906500761bec4c44d41808607dc3c887571a823a54843911f033e000a6a0cd4116c21bfc37d90889a83)))) (q (q (ReplayFast.packedGroup 6 0x2c409b9171020600dc2c68585169e2bcc60481c30a0613f46088c1917fe113c229c449114a09247c841c395e6053c03a861f1d36170c6dc8bff114a2f042248c1909ee304209bc0370b0a162c393813703851146937849e838700dc058810310021144229858d0b0a021c51c8a510ade02c40438451020600dc400845314721cdc2f18a270d0e02c42288103010e291c01b86191472162c30f874d0ef63ecc526813909ce207c411880b0fca127c0e184308ef702c40438451020600dc400845301aa2904523855322e216342c2872309ee211c52481cd09da1124541825b1f9a45442928a4f0bcb149c23790c68adf29441c08359144d114e043805e88a300dc3bd88010f6a040c0588075006e16342c2858b0e46499406a861908a2114c38a81df07ca15bc6208c4b026a113c0ae8fb10eca1c6c3de456f87ca1cdc76985e50432338a229c359168111462c685850b16178c27b8b410aa645c406a81df05c608cc03a856f108e04b43a68fb11da6057438d8c41186e2f7c62387650ed611243e187f7114a11a41ae845108a608543ca85c496830e341bf8bde908f156c2ac85570e561c9c27a80f7225e487425e474d8e461d323dac103100208cc05880370b1a16142c585550ade154c393862d22e2302416182f90f6a2ffc4238b410d3e1b1c28184fd04b6304460c8449089e22947ea85970b892d060818037016201d42c685850c3e30945a08bc1176e30625e0c44f0fb22c8c40f81c31016127a5dbc23302060b0c17c87ad228200dc5ff8619016220042c685850b161c8c27b8c1108922a0c12d80e118ce1c540598415153d2d061bd838704d608645e3480182062d3c0588801006d2c8e09a87d9145b46140ae485f88be3cda400c0750b0a162c39380871422077c4008b7f0d8e0e8c1bd8b31026605743b2881909fa2dd48028b649003021c50880750b1615542a9862d0c3220040438a110266178c5984801871a1c8c3a68ed28d970e541a641038d960bc408182f3016201d401b85850b161c9c40086c706f605bc8e981df0a0613f45f88abd0d522afc22481350d431a8423448018d960bc408182f3157602c439c8075006e17ec30f8c9d0b7a217c31a8abf10ae2fc43fa846d089213dc55e46cb8206084c06a80b1006e1b2c1778aeb0b1a16142a991711001217e39a85bd0c6a3e9c8dd480185de200474d850309fa2ba45768aef100711242278f9105620384753480185de01d42fd861f0e6a16f431a88a510ae1fd48dd8ae915de112427b8aec8d972adc2c285fb0aa645c42e086cb0a0613f45f88b490dda0b5a365cb47156e17042a9917100ea156c30f8c9d0e6a18d442b87f50d96474c27d86ed08d51b2e2e087350c6a215c439881d0fea1da41c787d90d62056c2368b4b09aa1b2a17ac3811f25040e05880370b0a162c2aa85530e4e18b430c813705ea0bc4043858d0b0a040c39c80870bf6187c4008a130b7a18d442b8873010e3e4c2f18a00900301d42c585fb1002077c39c87230c3e200c59981330e9a3ec2401c5bd10aa458c31a8687165a215c59384f70fea2cac224846c90031ce406a80750b161c8c10c87150bcb1cac1f28cdf249e3ec217ac5850b16179417a808700ea16342c285fb0c3e20045198a3b14621cd42de88a50c6a112442b8a350fea13dc8dd8a369003200417a855322e201d42c685850b1617ec2f18a2d100616f45e48b41078e2c8c42f4b418266113c34584e7103e208c405876f239e070c0ae4b2398021c8c2248a830e2a0cc420a889915412a0e1358f7505a60a6c7f8480380ea2294401871b0e6a2f2460081330892371c60984f7183522967cc80e105623ab2401c61f0c6a215c3fa887308da46ec4018f93114928b603a837b04d60b4c5918a2d0e6a2a0a591c5bd1507300407087230e2a105455080b31506304c27b8c1b089e39ec14d8e609507112429a8eaa945b187c31a88570fea11b48dd8803070e22966008c1b0892217e27b8c1290072efc5e2844909ee2f0a400c58d0b0a17ec30f8c0b0e6a16f431a885710e6200435786870bc62f02400c37b070e09ac10c8bc085eb0b0c11985850b161c9c17a87ad2282200409b8b509003021c50282c3046601d42fd861f0e6a16f431a88570fea11ac23986410bc62c923bdc5850b16179639381368bc716342c2835984320e541354137875e1b1a081c37b0bc609aa058c0370b1a16142c585fb0aaa154c932810301aa04dc42f85e50c3202bc8d3835905da2bf457c80b114b61dec74d850309fa2bfc5828457089214d422790be8ef70fcc0ee82ed0e561cdc400850515fe14d424c88030ef61f940d38a2d0861200617689fb13ee2002058c55b0e4602c2400c1df0e6e0fcc21887df0fc6207440087d9160a126427b8afe8fb304d4083435995862d945ae835916fe140c27e850916de115c5ba88a514210d662e18359142214143ec8b6e945b05cc4228adc93ef1c9c1bd8db70d8e3a6a461c3090a8d217e09b8103006e16342c285550aa62d3c6048af30bca2ffc8d3885f1d36140c27e85091822115c60c8a39114b1124227807b1c25217e2e183591472141460887d988921d4e7cc82471c350d662e1807b1c3638b42418e34826f499401b858b0aaa1c8c09b83591f9919860998d1886b3179430c8cb508161c5216bc44921810686291851d0312) (q (ReplayFast.packedGroup 6 0x285427b860108ae31b450644b38c52185c315872316ce24cc3548b5f0cd62e0c65d84b309ee115c5bb844f21de14b45be8631896244da259cb8316a229cc1fb92550a7212cc5be415b8c52185c260862b0b961ac406a87350b7a1bcc27b891d0e6a16f4498861f02b618c410c8fcd22a218a430b8d1f21fa442c675848b01c23b12498cb55012a2d62379c72706f64dec10c893106e518c634280951afa215226bcb47012a2d2a259d19b2162063c20b43c18c5600dc2e5862907822d9c5b884b3142613fc30b8b5f08ae2ddc2248dc7089e330a259c3c116e200dc31586290d52172c391814f0c2e2d7c2248dc70c5e142c86b85350a4e29cc5be84b3226d0f0616e862b006e0b5c2e586290782185c39a86290e4e16f43798dc7168a281c5aa84d709fe2c9c3188b588de71cd43938a0b16922d8c26b84ff16562dac318c68717be247a1e0c73505ba18ac01b82d70b9618a4391861f0e4e185c6dc85bd0c62371c5a28b550836077c1c68541012a2d641bc8b270ff61a1c099891f10de21ec3e188370fca346421882fd07821bcc59c8d5116c1373620a87169b7300dc16b86290c2e0b7431585cb0e46187c39385bd0c62371c5a2838d1b71371e22490db21aa12542448ead234e43226dcc5bd0e6a18a43158727168a2d54533809502122d641bc8b270266247c8af88ba8c6316f439a8b49062a2d8c5ab81df071a02545b5837916561fec48f860110f62dcc3f2866d0c6210c2401c8030e2536de93984308cd719ac656491d995a19ac48e80951245056e2de873502b61a1404a885516aa35f63008b6882b7056c68f87fa9aef04e47e84d518306151a04ac0950fb10c361ca82190619247e2de82f486f30864675814b22e20de448f82089a8308641d1830c9a5b0eb41384ceb84320e541384cc38c5e430a186c30d06e5327639383af1a592f069bd936a95830c446bb4931861a0c248f0802724d9247e0f784470caa15b2451c3a708651bb645188a70ad91aa649889330ad915be48d891d0ad90c5648f89210ad90b5e18a82d70ade14245bf456f85ae2d9416e8315006e2d3c27f8b75089e18ac22b8ac30b9e03543148cef071641cc0b780e31c4a469c8d982470c2e02e45ae42d785ba0c5401b862b0b9e13fc22b856f0dda0bcc2e08bf10a0a0b5c5a4456f8c560b7418a84ff08ae00dc2e785090d5232746778505157a0b5c5f84507861a0dd218ac03705ba0c545088b6515862d3c03d81df071215bc27e8b75026a05743b587f70a0e140c5b74507889e141c234456f94222d3c561838903be01ec5b28b7f19de1cdc5918b7509ee2dbc31585cf14222b0c1c4807b16ba11242b78e1a957f01140444315806e18ac2e782dd0d622afc17985c1122a478418a8d5109fa115c37690730a061b0c5a490f521da133c860431585ba2afc1798b47006e1ac448a91e123a601ec2e0862b0b9e187c3938c9d23922f045a584f7169236dc1dd814b062a13d42598d7d16992afe01b862b0b9e33ac55f84fd08ae1aa46a8850305ba00dc31585cf157a18a456086c30c2e2fc4656844919862b1a560c6171a8236da55fc2dd156e1ce48e98c9d19de472456084f7157d2b0616e91d3193a472467780370c56173c55e8db707762b042854db797e211248334ac1957a33bc16e803719d618ac2e7872702960c5427a84b3158235f65f884490a4e43526a8c72706f634b633486c6862b18a4315872700c6116c7e6837900360c5414b4bb79f4211847cc4abf957e2edc04ac68510320252677c5bd1ce52f2e5e58cdf05511ac60f681eb1f9914962928b7a8d5b1ac438d86ac99d723a447591e099b300dc30b4cbf99b234b2646ce2121ca119485d4c818566430a636c44f21e5319e1f586d10cb61c125efc879089e04e46754bc581460a52403cd4f100e35425dbcabb158a1f6455f4af5819e114609c84509117222c0d247098e5e1c243584a83840a09aa526c3f5071a220a523c6871d963e4a228c44f0d161142510cc63052a028c0714a1d849208d46e949f784a608fc1238f5893e70a6c6f241e18e5e196c0f041a981660fe408481a8914b0f948b44847a25a399a401c76907ca1f7c218470994421c22400cd3b0d5506a630385390352222c38447bd861245b23dac14b06f11e5650e82e113f51dee1d491a28e9b3b3c17782e513e51a8609c84e48bc73dbc93644fb80ea09b2229c29f1cbd02c631a91ef0d6100de01b80b103874b5430c415b965613dc5964137a3961862081c3a704e503ee20f868b257e4c6a058c0fb026e084c06a8103016200dc2c6855b0aa645c40ad81c305da2bf44fd8af909f61414582880315fd070e01b8137042603542a980b122e203ec081858d0b0a156c5618b6514222d7427d85050ef5056e2a980b1026e084c8b880fb01aa040c01b858d0b0a156c5a78af31472302427d8c19089e2ffc2828453182103ee0a781370426035408180b100ea00dc2c685850b16154c8b881c303be178c1768afd13ee186457c80fb0a0613f457f8b05089204d422786a081f7053c17689f703be155c74d8b23160a1cdc17681df0e561c9c27b874d15fe3b4c218812d0fbe076427a876901f6056c25e8109030a296a2f1cac316ca2d742f1850309fa1dee5b78b750892113c7c882492181178e5ae838916fe170c39b856f80ea038457a41c38aa6) (ReplayFast.packedGroup 6 0x10b41af909c9b6f044c0b84d7583d607a413448718ef61bca401c3ad023a3252379c0c9142203245bf80c90132187c37984f7163a2dd45b287d9089e207c40592608de7032437988711005319e1628b1290e3032404c80370e462dbc9818b4f16ba04144388dcd170121c60ef87370e4614cc4388b3119d62cfc1f58db718cd21c632d81df0e6e1a1c40086ab020221c45b4885318ce2cfa401c0c91aea200c3798db89ba320743ec4db9819200dc5a78a71020a330c5c08d1f0e7b04d434281df0e6e0fdc4418fb10fbe2074439873c900735d4401483d8a82353c36a883c8b3f076c2cf84309b3b2d1c5a2846f169924ce5b18b5708de2db2401c0c9013200dc1098b4f14e21bcc5b7873703be04246be8b8116ba041429a880316620e546ce83e5081610c44998b3e9b3b077c39b87230e26196488e8b7522da0c241968b3f07d23c0a401c1df0e6e1c8c0998801117619644014d7d8212077c1fb85371106167e3ef87e30ed21de42cf4d75886a10448d180c901320e9c1c98b1d17022b0c598872f040e33bc44b4d1f89ee2dd2400c1330d0e20025efc44f09c51f4e3e983fe96d3060c68f4b1586ea0dcc0a3822c94130f746ba83de8bc3062c14a40c98132032450485e10a12026450480c90bc2141401b8099019228242f089271b8216f416b8d9d020a112427f8b69162a371c227855d08ae4302504c0990192468c1d383a90e99032606485030192282401b8673020a32b2504c09917be0b5c01b8a09093e36746bbc6011a83112429990d6962b2c545a346a98d52012c04280e29a3f1c8c20492cd18fe06d25efd30f0193026406480cd8abe159431640c9806e1c8c5ef81051b9a02640648dc1019a2f0426b8d9d0c3e34645044bdf813203246e080cd1782135c3438133006e3d5c5ef8a09020a330c01b81050132076c39a82d70212200432c8cac97bf026430f8d191b392df62de86ae89af2c341758b24819302648d180c925aa468c1bd80cd0132187c1d38b7d09ae2f7c68cc6010ff503261d380c889af2c341748ab2893f179c30a40cd8132127c0668dc109ee2da426b838d16222d1c06787d9270a473a26bc5bd16d21cd404a84d7162b0bac58a4ceb8306102418483de998719f46564cbb83d607bc1b94c7f8be2318a5efcab905d22c4a2cfc59f02b12df656382e9164120f6413883c96d32c641758b4a893f127c2cd492b8b42173224fc099006e1cac3918727019a084c6e082d7072a40948b691ff1256127c3408327240618b224fc0991b3a127c374865b0a66180430c910e893f026424f841514132d4c4fec2eb164124ae04c80cd04260e548b6830905fa1cac3918727204a47fc0f582d71b8200dc7ab810912561a0419683271b3a14d4786838d122a480c2b6492b813228247ab81db021227f4395872323fe07ac495849e93fb14dc4fe4a09966e0bac58749fd87920fc40bc92ae925702647ab810903b61cd401b83e5082e367429a892b05d60e342188b0f12671f8c3bc922092571c8c48a856d0bce1c42493c5a10b951e1e2de86ac893f1cac39191ff03d6026401b849f05d624548fa8b52893f1cac39191ff03d624348fa8b2088e30bac52f42d7962e056e1758b48820b179c30b40cd8726468a064cb1f05d22b1204cc03705860b5c119815b05ee1ebc04c8503125224b48f0863716ca18a430f8b7f0c2e2d743358b810e5e13dc5ba80c9089e24ac49386f30fb2025440f85bb0b6e202c3c384710935026616b823302b60b0c17b87ad006e24a449691e116ca187c393809909fa2dd40668509142103365b7844f25ae2d3c4958927026a077c6a08b3106fe1a2c6bb881f1046202c3b7815d117601e408280cd093d02660ad8b6f05ae08cc16182f70f5a1e8406a803716ca18a4315809916ea166c5089259010e469c2e5845716ba113c696844905a631fa2cdc14f0a1502660ad809909fe284204cc15b16fe0b5c01b86290c561c9c2e583791662166c04c81df05ba2d3a2cdcb7f0e6e416a04cc13302b60b5c3798b6f04660b0c17b87ad0f6e2d942a08037125224b48f086290e46187c16e8b4f0b362e04336861716ba1c4c6e383e50b6e31c476980530131166e0998687083e232c43c886f0eda1f0c41b81591a3204142cd493186220f7a48eca7107ee2e02465c72f0cb61aaa379c37b062b0e347c3415b82b6140c18a43c1a15227f484c431582b600dc18a83c08adf006401380c2878318a431587230a1213f450486ed1416115c506844f140e11241e086170cce1c421e0c615123a285218ac6b102b618a401b87230782185c4988dcd0c52185c31584fd08ae1ac406a86f3029e18a4315856f062a15b4227801911962464354810908923c82498c6290c2e13f449191e10de7199c65643c1806e0b5c0ad862b09fa115c35892d70c521c9c30a86f3075e0f0449a8b5316d22dcc5b091e1089e1124186905f06fe2cd21e0c3af12662df4334830d0782113c5b18b5516521124300837f20d10f061e0837f165624c45934b7d8ade0c542b6844f12622462499cb4716922d1422789318892247630090c28de718a430a86b10e4e2dac5a5892323c20ebc1868b2d06fe2d6468f844920d11aa639584b3908604aa1e0d07520ee1be4838415b85ba18ac01b82d70b961ac431483c10c2e12cc0ad85bd0a0a229c5048a070cd6))) (q (ReplayFast.packedGroup 6 0x32b43249139186e3104627847b0bc9167e62380d5155a1aa444c40bd835200dc493835b020a1ac416e8099017a1cdc1c68ac10e4647844e189a905f2373447142f987e6042429a859e817b1ac406a8629058626544c8899718222ffc8f086371b8e170c2db85bb15e60be43d687850bfe02f43548899153d0de61f981090a56167a1afc01b01b249b205ecbff181232b43249139183e11ec05e435b83520b743158099006e1c8c24f86b106b614946208c5323c20d7c27b8c371896115c303844f21de14e42968aad0c62313a1afcc470ff630da1adc03701320b740d4849f0d9a077c358862b0e6e0e341af837906b6310c27b8457189a1f642278b23012a208c23287e508620adc861435b871a077c1fa88830fbe207438e91e109ee0e341fa81df11061f7c439881d0e6e187c393835b0d0a04d427386af08c63ec21adc637071a0fd40ef88830fbe21cc3e287690fb61cdc20d89cb187e27342a0830d17ba338c343835a8e3b26d43ec84f7139d0de61c681df05da2c2c57e9237110613dc3ef8dd116090d7e01b809905ba06a424f86cd05da249c35886290e4e301c1bc835f189230e48f084491b8e16ec31b85b70e3a0c345f0471d987227744ef838d0e6e0b0c099871d056e17fc6388fb10f061d2462b471d98720e3439190691bce435c7e685350a4e4544557921918a10de61c6873703be18a4315872707ea220c3ef87dd10e6214c407865b11964bb438e86870e0a14cc5e883791865203e1c683f503be220c3ef88730f8a20743b487db0e6e106c35886290c56187c39389c3138230f44df87d923c21504622863706f22f5c343813306b70bd41ad8837266622ec2db85bb101d301e1c681df16162bfc91b88830fba214c57c8adf03c11b36358862b0586187c6128995181226444cb8c270a8247843978637124e301c27b8bff1832115c30386850fb2113c40e90f31ac620e42e185b70b761b3417c87b11069301e6088bff0ff7181c6a041a9806e06a40828cc3006e06a408286b101320b743fd852523c22b063368cac8ff700dc16e81a9020a249c3918dcd013218a401b810515821ac406a82f10d521fec603809905e20adc15982b9054218bc3028a9502123c6c76d8e511dde01347da4c079c262a5408485bd1e951fee5fc86050ff52b0617882ef15822ba205ec527017912c601b810483f71a1409a8d3b0d5d06a604c82f105ba18ac01b849f03521ac425884f7124e115c6038c29181a300c60e860503f5301e31584f708ae249c17887230c06301c2928c0b1802306c8f0844f0c6243bc2968c20980f18ac27b84570e462fac60b89870b7a478488586310a5a301a60bc4f70c56115c5f587230b7a43cc885844f0a5a263460b863123c12fae5fb81fb17f512c601b809905ba0bc424f8629096230a460a8c03124e384a258c03701320b74178849f0c0612c46098d41180112c601b809905ba0bc4314849f0c06249c35884b11582127c3588927096218a42de8dc70ff52b0617882ef1c262bb2258cbf9130a196c8f085bd2222436c32491070986442a0d4c09905e20b7401b86b10352249c2588525181630a45508c0123c2180c39881db07f202cc29c925524a230847118bea896300dc24f809905e218ac2588c0d180616f430284f7183a2a6e22b8c6c89631ac401b849f01320bc431587230e4e180c56091e109ee115c2588a9b03f62a5a258c60307f23de420b866f0622195c25885bd221614e45fec53117f92b06222856f130a16f430e41a981aa00dc24f809905e20b740d48e9b18522a8460986030d5238a20d4c09905ba0bbc17880d503522bdc5518c150d52226460141a9806e026416e82ef05e21ac406a849f0e4e180c56081a9124e1aa43fd865b1c52235c2de91e122220c341998a7f070e422a714c1090a6e3d1a3fdc61f0e4e262c8f0830d17860e1c3fd41a98e6a2964576865b03522ba2560c2dd006e127c04c82ef05e2180c35886291c520abc15a917b07f20fbc46b8a99150e249c2de91e10cb62b0476291111f6e038419b82709c53249c7bc47a98f520ac46e44cf199e21f62712c65b1001388e25893209c2716f46e34dfd8cb606a26fcc1db24b9379e10282d304aa31c415b82af053a3daa6ead12723cd35fe97a92f296870acc14d8ef092c310244b0499986360c8c1394961862235fa407c0e70d9a2d0a3fac8af070e2582292c99905e2276a228c451132e0bb4482445185de0bc447b435f933e0bc44f0409986be142404c40c989b20d2204cc0990a060d7a04cc0c901322c741af861f0a4a2cc45b280cf09fa11445ba452581922844064835f16de02646ea84fd16ea2d3c0ef8b1d0c3e2d94292807508d3113c09a926110121da43fa881d02ae11a426584e28a4b03241af8b6f0132375410983a309fa2dd45b2844f163a033c3938ce519ea04d45a781df08421c8c30f8de70b4246a4930853f1012203c40e875109c605cc25084a30a49379e0648dd5169e0264109835f0e4e1b1c13983411bce10b419e8e0502aa3c5a6f3cdf720e6119482f4dd5a61e0d7a379c5a10b9d0d7e1af85050de536e609f83a124ae05c4194827290e3113c4fb85c31c490d7e0648b7f0de6032404c80370e561c8c3938b6f10e2084c5a78087124e0eb427f827116ea47fc9188b5d020a2d948d48449089e42ec82f90c30912) (q (ReplayFast.packedGroup 6 0x3caa220c73708811e0e06980728eef289c1c08a388e7b2d0448344e78e6e38f224dcce526110f1e2d48456862f007c00d8011043e44f40394163a1fa120c86d41398bde11fa097d0d9221a117c878409b813a026c0ec406b80d6116a048c13901220264097842b02c60c5c74d8037013210ac17882ed0106080c0708105078d0726342844f0392139a1e3c727108e0b4c0b781651afe0ddc56e4317827204bc215821282c704bc0488139093603540718629234e00dc30b8099078e0bb41788afd0c5613fc22b8b0515f2113c17882ed0a0a2bfc05c8449190104be0488139013200dc39587230e4e04bc041807f04061cf406a86b109fe058c67a892b1d3611448f0877702de05940ec809d005a0c5c0c38d6124d91dde04c8037020a359c3ca85c315e51cf609c80910e7a04be0488139006e1cac24d862b0c52035427f83c701c6185c3c1862b08ae00dc09c892b01323a6c3ca812f15e6302460c82d310e1126e0488139013200dc3bb91b3125613fc082849b0aba16a4510812e8eef026401b80e301a20f1c3bb47838f06468a3d5c9f31b891e561778aeb15de16f42278fa1056643ca3c1c435073a2f2a3bbc105108e1d262f8829482c7468c0b184348e7b084c380c16f2345126e04c862d08ae17c42f3812f825e0a6c159901d202a118c6f243c7a3660d6e3bd82cf81c6035410941a9814e076209cc091013200dc3938087124e36e409c82f105c60eb428284ff06b609c491881a90c520b4c30b82cf078e310461b8c47089e112486182a1200d0f1e04383ad09fe09c491882730a0a0bc46ec8381085a2f545eb8bd1089e371c22486a5218a0cf484742cf85e2312c5ee83811bb106a604383ad04e607f4138854912ae08c4401801b01a6030c92c41398122141401b8099035213fc31480d524b2469c09c86170c56115c49383b3078e126c6058c01059e304a24dc0871a5a0b4c27f862b08ae18a41d980990b7a141424d8bf717d6113c1509012893718146e390f3089e30121e3c4ff0c520ecc28283c68273249c04383ad04e607f406a92591a5a086c35887271b720ecc391861f184a265c5e38c1918122ffc21b844f0d0e04e404e84e7103e202c24d846f0a46307a1e3cbfb181e0f1c6e341a98e4e00dc0488087124e36e41d6835b04e209cc11881fd003604f4069817103524962280d1ff046110de89d8db700590d6e2d085ab04e10be6159900283531cac06e81d9017b06b40614091813202f40d480910e9a1e52048c099017a02440d4c0bd013206a417c82e106b6084c58484350a02100c96a83e503b62b94585872f086e14e457c435b806e1c8c1ad8701082a041438b470186b6026417c82e303524bf46128421017a00dc613872f0e02049c5b48be90da2187c27b8c190a7e1a146788c088e034bf424f8c25184e304432d872f0e46187c5ff86070a661d2460f853d0d9e1c04440873d106e0fbc3438be919d62f1a3a4d1372706443a39ec7cd0e5e1c8c30f853d0d9e20dc342868718322f1c675839522da2fa417e919486b7026417c82e303524bf461280bd06b51c261848547039a0dd21adc09905c64bf454f81db006e1c8c1ad810517fe330c0598c270e5e0fe429c86070f5610dc60f8be9031e3b0c29185258bde469a1adc09905c64bf454f80370e4630443848c27020a1c5c04c82e3153e30445ff85350212102c1ad8be904ee149438e8eec8e131c245ff471d8096030c318c023025510de21b81790c621f4415c91d485f306a405e80370e460be453e81051b9a02f40d48ba305f229f45d98099176a4c0c3038b9d03be0fd452687df0fba207442981e1175613dc5d887d917510be60d480bd006e1c745da82f9020a330a17cc1a9017a1c745da8bb301322eac5d182f925aa2e7217cc737071a0be238ec1db035202f45d980990e5e2e8c3038539016649445c8870917561c749898b9c8e3b0e3439e84f717611c263978dfc8d9b196435646a9871a1cf2335c38d1af918c61fc84370bff44c49944525816614d473e4501a6064bf452d44999d9a0a8476e41a9817a026401b872305e20b940d48525173e041431884991b9a29e224cc09905e20b9401b810519862e5c1c38b85172614040ed8109016614d42ff81a30eee1ffc24c46318a4a026405e81a9006e041417282f10a022e7c39a861f195a07d432c80b08bff05cc0bc88c31719167e1508e7e8a4b4b540d4c0bd01320b9417781a915aa4bf48ee41a98352026417280bd05e22e8430187350c3e14940fa863509ee215c5cc8dd1172914960d4809905ca02f41788b931742180c01b849f172e249c0fa844921b506a605e91a301320e9c0d4435b8be20a4a0d4d1a306f60b94177861f15ae2b347bf81a9159e2b2c42a868509ee2b420d4c43507ca468c1bd85330cb62b2c38440bd813200dc05e81a9118222fc8f0835b020a2b021adc8bf118247843158723093e294c1ad84f714823ecc22b860721de14e429689eb0c62293a1adca490ff629020d4c0bd05ba18a43158099006e0bc445788ad1476249c2de835b020a19ac0d4435b946616f424f8a3d0c0606a427b8a9b146d06a65188dc7146902f616e80370e4606a41ad86b1020a02f4335899713b61c7438b81df0e6e0e344528822817b00dc1ad81050d6206a416e8629013202f42928e9b186e311c8f084490b3e) (ReplayFast.packedGroup 6 0x108c588872507ca0fac1df8b21144e345a02dc42503a210a4211805b07ca4da4682820b053a31545888b0f1a520efc1f48d1714be150e18f87eb07f5016e02d8c7d1a724da41058d05000a075421384290a860a7c14d83fb19a6345c19d832f196e05c4694815506a2285a2a1c00500b631f411f80531a724da41058d050a860cbc6698035066215140284543884e10a469c936904162c342118b11000a016c63e823f156208140ea8d2904d20dfc19d817113fd016e9b4820b1a0a001421384290846016c65e8cd3046a0a6c5588b11161a099c694837f010e27fa02dcd3b00ea34e49b4820b1a0a0014213842917160a7c586805b065e34a41918c6880b74da410584290846341414f8b111abe34ec002820519a609ac01d837b0a86016c1d683af13fe3b4c58f4b8b800a08145c58051066209aa5c5c3fb1a2e354c00284270e5210a4197833d1a521b1c6ab83510d4a2e2a69dc0051aa609049b4820b1a0a10a469d8c9b2486334c14d8ab09a7700146a9824126d2082c6828429053e2ac22a1cd05000a082c11a854298d30d4468b475d88561d7257ac62715e924be2ee860e8b03013c8dc41e583ca023439d454b8b0231a451d4545811a150e2a585450a8624bc142454b83ee33543c4854b0f420a1266accd503ed34b60c281b899e314a444a481b904e206a671c3a72399330e193916c831b169422b4189831a0622382c70524e61f92443c88710e6232a0c7c18f0dce0f7a642c5870d0106260c4802c9907169427a46e3831e497a36fc6df0dc615b2640c0a9090131b600b8029025518c600986308d2b168c34a856c98af17a42f5851c98a305bc627c0491909313600e812a9897177490340938b06024a622c6fb0af21822621c4270d261cb2180c0ab060130f60388c3c9883105438c4c3f8d221b1a61bd11304612ede803900b08c63772108cc3704222eda61ec5b108b530de6e18dbd08be36fa619c55d0aaa1742614cf471e56120c79e464d8ca219343964c279e56435c26390d098430f449634c1f95b6454406b914e8c8f1b148d246458c8e19143964b7d8d0a2df2272c10902b24614272468d8d1e1a342b64c1d87620eb42e947eb815e06d2001c60d0eb2000a29dc4d322d61fac29d4c178afe20ac31e899c878f115c1e38c0f8b5a1cb2606cd1b0b952f765ee85d2980f48c41e382de980b130c267910897fb4cac016922d00ca0b7a122c235048a3f225fdc529094644125fbc13f02e12fae84990ab08ca38225f1cf3121d2134485e4be183d6158c2ad81e925952f7613485a70b952f562af85ca97a316942e54bcb8abe01aa5dac5f308f52bde2f4861490bb16942e747f98b0a15742f491bd0b99145612e8d6e893b176c159935e838f11bc31087310c0214b4367863510ba1fe44068515038e127252bc3eb14ad2b8652c8af707e22b82557c3eb155d16ae2f885aa955b160c5564bb38db6148a186c697061919861c386609763189c9304ba98afa35724b0c6e112c12e8e36d921897431a6c8124b958b623e7a5c8c3430e1e0d225c4c3890716292a582c015003a02224eec2a713b90af64e789d50946270a153c2bd054d27365a289cd14cd0af616082ab057a3962153cb051cba0a9c73b4b05857e2c1200fc017003e02225b4c049168120be10386408fd720bc3f54b418b1a080a2d5c5ab1d752c8e22485bd08de432215dc2bb1d012c2e55b8ac507022aca584cab713e20e3456242ed85da0bbc5ff4b05855a0b047b04afd89d203fa579c5a90c592bbe6ca845f1b312bae232846121e92b9645f8b4e95bb2d2453583e916792b5e9198ada95ab133c2618e3295a31cac50ec0f723f527de4fb8a1d1f2d2b365678aed05d62bfa565cf051e261324785438587160e145924ac1869a0d841a54aad8af615d47db4a9b8aee15f42c190da950b0da41a14a5b89b21f72529ca5309aa132c8414a53a0d613348314a4f949e368c6d484c91b61293e52784d5099638ca527ce1f099a385a526c015190528ee31d8662947316842c285ce91ef23dc51c899705d2250251cc2f305ce255a47bc90511de0bac47b4a3785a61d22452c1ef114928ce0aa805e944f0c8438946558c76197a07ec65501f907ce9aa81f29447383c4f9d0b508ca42624f6c67b0b2127ae25880910ce632b24f3c8470131277e5e08a04915f07a40fe802c8ebb2f043ae8a12900304240ed8387100121c643888ae93bb3a8c80182a51f1927361f483f31671272e1f68be2897303dc25c48bf917e29c41f38a8e93831a145964871871a21c2012c017004a030a4dfcf4109923c9a4cac2e306fe2e224c8c32f04e1252e0ff861690af0e041c68a228feb215c1c687f480f301e40ae492b8bce499430b492788c23ad2483c6730d8d22fe1f983e9167d141e1ca8cbb02964094283894a846f0a9411b45e1a42e17847d6488b91161c1a457ca8506fe27b2407c80f0631224e75492eb1126125424890ca91131ccc1f58d4f11124ca2456c53723c917fe2ff927691572ff460148a5901e00b207ec0fd0979220e08e817088831a1c1c0844090e327a41c089e690af1fd41c088aa90ab120c411c4911d79207e2c58612901f1cac405c0f502610a660c5829890071ce421847fb83de03e489747e58e6e10c23eec0f302551f4633e8714816316f439a80b08f5b16a422e4795890e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147633e871888a343bc22f90d685470a8c22882dd130e235c4cf89970e6222cc3028971130a14e430092550bfe263c13a851c8c0b22cc22882a305ba267c4cb898711ae00ac01080270032111422386e30c0a263a459c2a308a20b744cf88d707f22452302d2551165114616e82a311ae261c2218445078626144c7846f0a5e2632151c2a301aa009c22882191a9a49b43918cea88a30b7422889148547262c16e8915130e15642b389970546261430b8605088a2e8c4c78915130a11bc85484452196110c87382b51d7e03842308e2e85470b744cb898b0ab2159c4cf861505ba261c48a86030886111422382a307de25c4371898f130a11bc0e390e708be432a151c2dd130e009c2b38445088e42a4754829723b61c8c1518eb49d530b744c3802b0042009c00c8445088e1b8c754898e9d6b3ad44c7498b81aa00840138561131608bc74fc40924d9262e01385671316309e204829693170b74222844723b61c8c151898f0e4e265c48a89870ab2159c4f5899f0c2a180c6138091075e262c3634c278056008401380190b6a3a7a4c5c443088e19dc19f898b0a52309c35f8ecda1de117c8854ecb86ce08ba761c20912c53af622288929d77110c22390ed2182130c87544138826473228ec445088e4ae428e81cf0e46453a1e1c445088e0f0a4c6d0c721c61124227898b09ee263275bc12709bd3ad60158021004e0064754c46f11653a7e0e388b29d37111c832907f099242225f1c44717c643342668f2697c7110c2238be308be43a42658f3297c744042658f448bcb111c5f184491d3617944d989b10a4e128c86645e58892111422785e513913a6e2218447217e42f42638f2097c7110c22389a713422694251844f17c53a060c292b89cfb11247374e738a66149c4ec4e6f8886399e86a8e1908c642fa72bc9c31ca324841788435131509f6184827c9c7b05fc08a81b899131a141c6931919121aaa57cc40f03712ba656c834c889b2be457482f11571019e2268067187a035467a82de9bfb1cb428b8c5a9aaf162c6fe4c5b8c9a12f2380c3770b5a1a6c62d444d80ce1c04044804925b62afc6ab8b9500ea024471e845b0aa615742d682951c12108c21a872d089a3904423444d889a11fc58986a38c2e224a226c44d05d22d945bf85c30d4539063868ac89c7b1c0496d806708b6157414a85531aae02240248abf172a01d42268e0925aa18544238ac3158a2ac455d85bd0d451c066ab8b950e0238221cec39d24291a8e3518bb09c6705bc1224d819b02124c6524e2b96262ae41748b5c9adb124c2438d6c9c5316b43488c5a9aaf4c3c1094245848a3c3c6ab4d959c5208d46ca4e299cde092472b4d6b8922121c6b54e238a2e137a709c5e70bd21cb2704c213012235326fed1e10ada17b48a74bf586d21762557c5e70bda476a547caaf151e0fdc5fa4aaf87d22aba6ecc1391bb1379e610872c851b0a3431491da9bb3454416d4aad9096183254dca9b155a3e6c2b88f988ce3199c338856c9ba310a406b8dcd815207626e3c5f507bd36fe15082c50bba331c00482849b7336e412082491eb536e67db82351fcd354e2f68d529b6f023c05b4da99b523d541208f989b53092411a8fda9b2b09047324d63881e47326afc0d108fd35762bf85752119355e1228f5104823dea122c24904892ef668480c2946b095c9214a1b943628d2143c3bf177a0a1a6aac3bf161d354e5dd829301460b7a516c135145a4c8a6a6c0d505bd352e2f68cb48f6b04fc6d947af87ca0abc8e047a38d361ed217bc7a30f5e0bda6a0cc3d206534ee052847c9a73157c2ab85ca9a53124c24a90369a2f086416f4d05a166135484a4cd382f20fc40d346138b0a184a515c4cf145510666ac87a10831193e3278318996f155c3094a518e7a29423a8c41f02661d42637c005047e31ba498c6e11261326e564918e9437282c52482e505ba286a648c40319c531f61488acb814606a2529d2c506b9260e5298aca916726144c1802c916322cc458802c98d3175c4494c538bd61202617c5c70b9215b20fcc1f903b1277e2b1855b0b951d763ae89de971707b44238916967315ec2ba857f2221289e3018c2e942f4ba45bf860718a517362b1855b0b9921f62b4855b0c25175e2b385590c250c2e2ae85550b9504c62138143026209f63498374842b0c2c1b8420ba51206d2103c27d042902ee01c81990175065e76b879080b7016c6aa820705720a840cb8c9a840f00141038d29047a016c6aa842910fa285c10585d71561285e21291e926de35342468c9a90fb081c6948005047a2ae443e85d7840e34a42eb800503ae109c2148b0d06a20dfc68b89ff07f602bc92c487d840e34a42eb81d7084e082c175936f166249643f5c37f1421175e0028425084e10a42118b11164a082c1a882930522345c2b28d4a85cf2c9c5a2838116bd081e212805b1aaa1fac8f4936f19363534246887d040e285c69c82e705d610a414982b90bae0cbc6488cd2840f21f402d8d550fd64dbc64d82b9000a075c2138423164a081c55b8a270c5e354c13380e2944f108c02d8d550fd64dbc64d82b9169d285e15c82eb16720fa41f5800290fb016c6aa87eb26de326c15c842523d23534246842916251fae02d8d551a0a082c15087eb1a720cc43f58d391aaa0cbc669887d00a11fae2148425161e) (ReplayFast.packedGroup 6 0x101c34085d718d207842ff82f109161b8c4c0865b0a661072245c56b0ab20564340816b094e39cc49a865b083b180488741e182d601e42538027003210d48d183e506f607844c0913301850786300888703c1101e03c83c3080e25ec0b58079094e11146838b2312e9101e36e8407083910e686a8ead0916432220ec5590ace185c38b44078ab2159c222840d0c2e15ba0b5c07902b225dc0b589c71386394420385ff05e224820b5c16b0dd23b5a0b5c15900f225dc46e84091cad01e60ac8439083a01e424b841d087201e40ac816b11ba3a044de852d1cae103c2ff8889135d125e303892080f3107421c8533094e196c2b5855902b201e43408496894b11bc75f44978892436220ec4a7087215ac2ac815900f21a042218447094a3a044d189a70cb610741048bfb134910760ac89a3087212942538e81134e258c3438497134a13fc29e872f0da210744cf8387119621bc41b88d7135112960b588d8892f170c40d8cf088eb3a04739443982d601e44738159138e3a044d68e7300f205ac4738e8113b2129c4dc89ad0c0a278420e87350c490d4e2a08352858f0b1c29c8535138d0b1e4d68537134505ae0c9856b0ab2056403c86811a0e0b1c0c989ad02d6268a163c0791d9d081e65c90a92132120c85840798786107425385df0a7a1b5403c8207039300ac01080270032110c22389a90e6a235c36085bd104220340e489a5041213fc4b188b10d0e2cbc16a4207934201e62ef80790a5e081c25381591a0e26d44d785bd08924352103c5df00f214bc0c9844508de353c41487ff040e125c2fd856e840f15642b38445015e1a8a03cc5df02b201e4293820680f3177c1638079054617fc8e588cf100e236a163c159040f237420a8e5680f3177c0be8079105a21ec6a78895094e1cdc75f891f136901e6369876f0f92129c215853d02b210e42218445088e142c27082090fea11240d190c7219a42fc832889b116a3afc23a84a50776077c97c81330ea208cc2ce805d00f20b1c10346d389fe111c22481a3219a128c4d846c18e6a110c22388d710761a143438ec313491896310883c8bbf269c2ef862513aa05644de84a7088a341c22485bd21921a8624490d48c4b27540ac89bd094e341c22485bd21b5177e2ac85670c2d170e25186a08b2b110c22386850d0e2612253c159138a15ac2ac8d070b2a1a044f184a713ae3a04472816b8a6e00ac00c8443088e04bc5f1812b02d638c4737846508c23aea253c159138a129c4db4595936e0f0c4eb8159138a129e4d581a3888a149c2378449218d058e4f58d4c82b305640b183c313ae110c22284f71a0e26ac4db89d108de113c85d88c521c603842488eb282b305640b184f7078627244e78d070b7a068c22280e1134a26c423790f9104643220d1c16309ee341c1e189c9088a26944d8846f118a451c71641598a0a056449e889f0346206440288c1116a18840e441a382c60f0c45e817b0cfa00ac01080270032111c3b884df020222c429781a303ba2ee20d1c56b0ab2159c2b081a311c61bb20acc93d02c60f0c22381350cfa129c47081db0b2a1d9426f81010b8605622cac1630786129c40c85948b870e3c1c689db120116563ec89b2894f1b040b189dd1a2e04d4342853f0dd2130421c841b0e6e077c0ae90fb145a458c3b287690ae6165440c9319094e28ec4308841228216f42e1845f0bbe22742a845df8042006422286d31072177c3128e1520c211cc044825b1fad1b06342816311761d943b6881910f24c8c4ee8d170e6e1b0245dc1630cfa04d422389dd1a2e22ec08084de9a2f058c5dcd2d50bfd27761bd838d086617fa4edc8a30bfd24f60b184470cfa3ada471c02b0042009c00c80b311611b3e4ab896b15ea26d2302c443088e1a1430246a781aa345a0b1c50502c51146043817082c727743538d0709ee114447288e30b7a238c22285d711b218040b1910a88a3341c4ed8567088e3a0409384df127a3aa432c881f0d9e11446468bb90c023b3486d90d70b7a14b44eb4ecd88863b647664bb99356269446b85bd0d0a2ee276cc4450a5a120c4eb85bd21f91146740844313aa26a4296892d0c0e114488549db8e621cbc4ed4ea988124ada49ec41b083a108415185ff1d5224f2646c53f0a7a2722462c443088a3232353c9dd088e23144f188e7024e137c32c84f713a6278434287350b7a1a9c43c88210fb226e24eec19313ba3b3c4d64c69888a31a24eec193004e00640618ed70ab2159c30d84f7005600840138567003226ac45889a512321cbc0ed853f026a1a1435483f9054617fc14a89450842277420189730da205e41a989a093bb47344ee83a724553b5e0c98ecf8ab2159c222861b0adf15bc4494ebf8886111c4b2820913613ad623190bc8c0b1a1c30249518886111c49c820912a10d4e31383529d53060c57c4985939208244b446438c862612367c6d10d9e25ea531c44f1761267e0158021004e0064458499788de45f24c7c9790dc627220d2c1dd02f606924c6d1a30bfd223e1bd9215130e223a4c5c5831f89261e3498372930b03ac183c3bf060e44fc8eb497183060f6a477c2a311dd25b62c18a62928300ec16645458076151248ac9eb23b523fe47f844f11f5182e2ed84850c15235e31089a0916747dc47c460592da08244e945ff854625044cb82e51229)) (q (ReplayFast.packedGroup 6 0x23ec4d98449075e128c831416b84fa05d4740807909fa05cc04482f302d60b1c15e83af11d50b1e0b5844f12450af603c8503018a110c222844720da41bc82f835520e109f603c850309fa05cc04482f3018a110c22289bb135e23f422783af20da268c82f848320e105d6015814f00f2140c00c812b09fa05cc04482f3018a110c223817511be236c463844f075e3c1c83784cb20bd05d60b980c51afa042403c84fd02ea0f0c2f2417580f213f40b9808905e6031422189b913a6242422783af1e0d05ce0b985fe82d705d40b541c9889e417a0bac08900f20bc413e416b81120b9417782f111dd0576231905e81130af40b5807901120ebc06285590ace11140ae86e9039224b430a89a91312181c0ba41e19d26117c746415d857a01e40ae86730cee271c22489ac82bb01e404483af02d607840ae8c3f0d9e273a0f0c2bd02d601e404483af018a1a7c22382c7065a0de484081e11aba4234206865483c301e404483af018a05ac222837920f619cc0f0440d858608cc062886110d645043c984731f8a3f247bd8257039237fa1bcc32d08be0af2196c2bd02d601e404483af0466031434f8443088e41cc8378575065a19cc83b863b0cbe218c39f84651bee171422180c5088e41bc26485970b723f1c12b8f76865b110c062807901120ebc222906d03c307844d642c78786278215ec0c5088601e404483af20be26d422784fd139d05ae03c816b00f202241d780c5088e0b1c83186bf0982260c28480790056006409584fd1d020af2163c07901121afc1d780c5088e0b1c88d8e9a858f01e40b5c5031385022603c80890a1205aa044c15d120a00842b0822f0ab2173c00c82c70112314471942c782ba24140108561045e05cc47b80d50ab2173c4fb91b301c505ce987807882bb01e41cc815c82d7241446080c5004215642b08019088602242e7807b054637d20aec98d02d6110c22382091182057422184470412273c0b580c500f200ac00c8503138626d40b9844f057a417c74084cb09860b1a0aec9cf026a077c062807908861114223807502ba1d9440c8503136a113c7e8906f0e360af47d886e31d020f0c54742c782563c32151cd2f1bed07260628443038f1184232907282e70314221844720de418c2308dfa818b0dec4c680c502d7142403c40c5818a229c17888c0818b03140e380790a06053c1bd85590ac2173c0b586932346072448388b3071223f41638e7c82d703141bd81731319031603c80c506f64b5c2ff837f054625ac0b5895700f24b5c2ff82e312590a8e03c92d70bfe0dfc062837b054605ac178890e854701e496b85ff05e20bac486427da5ae17fa0e4c0790d26158415185ff25ae473436383271629071e1bd8567234617fc2ac80e10c2e3af44d482f1123105ce1bf838911e105ae03c8027043205640e9926c82bf1c8c38a412f88ca404a062c447088a1b8c097837f02be25a429e80c503be106c212814f00f200ac010896502d603544b584fd029a259c0ec8135239e05cc95a416b92720b8c487415f825e0e240a7815f02d601e41bd8309130e08640e4894682d70c241bd80790d261c2413e81cd029e04bc1c480c502be261c10c85030886111c104832d02d6073422384450dc6053c0158019038e04ac2f2416b804e159c0b588dc865b04b422384450dc632340ef841b065a05ec3a5881d081a14c41bc440d93a6271c2518bde86f3077c20d812d02f61dfc41387470ee20fdc4cb88ad13450cb6015814f0032064c0958447088a1b8c1de844313b215bc4de85370212113c79941c7804e159c0b5415f80f20dec18489870886111c104842b088a1b8c1de84a51202057c2ac85610032143c2e788ff118a11bc459416b88120a541ed415f80f223ec10c8309130d03160af812f06fe053c4b28447088a1b8c4b480c500f200ac010844309fa05344b392cf089e23444b1846f0a5e438a0afc14f025e0dfc1c4815f08560dec03c8309130e08648fc8443088e082403c8309130e086422286e312021a4c3848909029e00640b5850f11fe231423788f882d724142da81c711f1057e1bd807902be1a4c384816b00f2111c22286e308860cb44a3895312a2140c4a6844f0a52128c874432d819e072617589b482d7257406789b882bf24e4067896482b31a4c1bb412f86f617fc20191cc80f305ac0158021004e00640e484ff1162110c22381c9041204bc0b58079094e05644b989a3092e258c196853d083e04cc1c388d903b604240bd815f1342033c4a282a30e6e0de448c432d8dba10346a881830e2a0cb40dc41c982d626840e4816b02b211d44d141c982d6072422789a4839304bc1e18c8d02d6129c2218445088e43846ad90e9092e14440e4412f82d626b4097848b0a52125a2b7c445088e263a097c48b094e196c2b5855902b21a042218d07025d129691488f30612223a24bc16b00f2111422389730dc6269a23ac4752229122e0b58159134511d60b58079088a111c371897283c3276423789b883471a1c1c086aa82d707844da81e1088e111403c897f0dc627540d1816a858f0b1c299847511cd101e8918e9083c305ac03c84a702b215ac2ac8445088e0784342868709161b8c2ca84070d02175c302865b0c02129487f448b8886111c4bc820912bd1076390871483c305ac03c84a702b215ac2ac8445088e) (q (ReplayFast.packedGroup 6 0x20b62c2885c8c4b1cb40378cf4807f160c01f43a5874a18947a184cf1e49189626184c51e590e964df8f488263037c09f83a5244e0764312813117ea179405381908353108c1b383650352379a24dc395093520a623f847d0be614822b3c5850ace2bda413cbd50d010b2e32682ca90470f341848c6a9037151c340481980ca097c924480da30e45e2403c59d0f092016498852a8ff7162c3fd47ff8b4e173a3fdc5ed0e1e18523fac03f24d6262a11cd16b008208e23e4c98b0b0649ac01f47a38aca155c30b44fb897a192436b871485f3077c15e8441026608142da84fb05f10d661998cc2842b0d6410c830d03fa07fc10a85b90e0d19a633a86690a551e4e31e85790df6177433188610f421edc14347438afe133c24786f90e8621fa3bfcd2918962ea2005c531001511d6449847480df01bc67643c59b3238d471d80cb07891dc636981b68edf02ac2fb82948cf3287c24085f30e2d144e06081b482f74b4c071410d839a06d405f80c10a7d002e0bd85130cf2360a000c0010016043217bc29f05ee348a2b1c5630b4e1694039802c8ed3012c05e42bb8e6e0aec1c08687214d02f604e80bc8ea31c9c363474b8b4e07ac2c386b30c8a17d429547478b52303a38dc4a31911006600c8d568ce30064338470780324aea381c019185d1b7e00c86de8d2b006434a418980320622105c01904151bb600c8bfc8dc7006494746d380324a22346c0190d191b3e00c92628d83006464746ab80322292283c0190a0d1a8e00c88ae8533006414c468f80324a4218bc019062d126e00c849a886f006421b465580321fea312c0191955181600c8c948bff006467b4177803205da2f2c0192639177e00c931e8baf006498445cd803249c22e1c019232d16e600c91e08b2b00646b4456f80324a7a2b6c01922b915ae00c914c8acf00644424561803246fa2adc0192355156600c913c8a7f006489d41458032051229ec019225d00b600c802c8a5700642b644a7894e44a2294c6f90c19144616989e689cf0ac41598eae894f0ac41598ec8894b12342498fd6892f07bc0f58399130d122e35f834888ef074439640218102008223ac1e9171511be39a8b7c88d31b6c38840938086024a223d38b18dd11162bf8a2a842b050c10a444391ea048220dc09f1841103600c82c3024248b21e1c62708d10de6215887086ab0e3427340fb8a7e03ea17cc38d1da50bd63248476857b0dfc63842bb8e6e0bd213bc127036d00961e1802503da048415d827703d23d842ad85690c2e0be215dc12103de07b41bc921712fa10d4175896e854f34a4741402586f20aec15380250242472c175891285770a9c1728120854f07bc0f68379242e10d41aa4025804a0af420688c8804b07bc0f68379242e0af4469812103d2156c2b488c9004a185c153827705750f262ad85630b9d0af615e891b122e07bc0f68379242e2444090855b0ad2185c8d08925073b14bc40342bd86f2009421a81ef03da485c1e4896f073a0af2206c02505790aee0f481ed05763daa1e4c3ed05790de609083c3079209dc1bc81ed10fa103480143c987920f0c21a812105c625ba206c1ed03d20f0c1bc812104ee0acc7b043c9879207bc0f683db030600921e4c379057a0f0a1bcc3c9078610d40f781ed07ea0fe41bc897111a90f261e18121086a0b8c4cd41a58a5606921e1c3c302420bac49443c3886a244a1dbc4891c310e761ce88c907d224421cec3e707e6234a1bcc91313360fbc4b743559252264c1f3897c82431ac4090432d83d2156c0f585630b9e0bbe3628268858f156c2b486168243048449f890b05e2255215ec1e903da09f4156ce5d053e3d8213ec29b056239da090c90b02424bf44764121a61e08cc15e8121055a048415e81eb03da0a6c11a8fbc8243048419982c68243048445482bd0822103c4ad827d119904860f781eb02420e7449b4121876e0ea419688cd262624ec922895b0da225644aa8735057a04840f4855b0ad207ac48586150c061c0c44087cd07920bbc7ad83511ef90bbe15e89590752255439a8121262624ec922895b0da2242c301870311021f34177832d83de07a408e840f06850bbe48593131276233414d9276858f07a40f582330b9a0912090c121057b4c4c49d890b07de0fb44ad91cb1199048609088cd0cb207bc0f4930f081e25641a581271292196c8e5895a8243048496a895a855b23b44ac81e912aa17342df8f8a8243064c09082ad057a140c4a442bd8cb207bc0f484c118da0eac1a442ad876e048632c81ef03d2256432d894904fa22a409083a9069109f613e8539128509f60ed89590e5e4c4c49d86d102f207bc0f4827d11da0e9c1a481011216222c303894284fb076c4ac872f262624ec0f781e903d60e3c485827d055a24dc3d18393129e0d2409a928c855b4c4c49d89590e5e076c485827d071e01ec943427d8da205e43b287670f9a1dcc4299277034e0ab438341c9a2a23f320bac019010e323a0b9c4e9246105ae1ef83db018b17d463140898d6a1cb203cc2a118bd00ae34785b2804f009c7018463212d009e230845f1c19008610d87828033110c00c85610ace009c2ac8021005615ac03c80c5011205cc179816b0a12140c45a88a1116e0ebc458844909fa072445c416b84fa05d4740807909fa05cc04482f3018a111c0b589b11342) (ReplayFast.packedGroup 6 0x3984033877509e20abc0ec44cb803247041568025000203542a5803504fa0ad426588b28a9712c416f44cb80320ad48e08f81000203541568429004a117c3e58f8303b2019c157c0a705322eea074c9eb05bd00d62c285ed0069006600082af05360acc15880191d46400c04f854b01aa03a416f8d1d006e024437982ef0e460094022808105321aac1ef40e98a960acc157829b0032400c1588ea30002426406a84290b060384707931708c2428403881730a2a170c856905d1e3a03a40aa84cb269d152e15982af00320ac475190b5213211940708e0e849b012c2e180bd2225091e0a681d8805f427c2328e04803300bc2f68001004a035445a80190b0a00d61268614803300640178d4b000203542f682af0852038430c8617048e1ba42a9858b0aee086c2e18665212e380c84d8f15006a118c847923109d2424c266854a8bb3333c2ec46658dd20abc1238043004e199423290b7213e3c6c26a854b246213a48554665804e010c6d08e111c0a13542a5923109d22faa2bbc8a1039a36cc1b48fac8acf03540328abf24021bb40c38844803300bc2f693810031093621482d30b4e205200cc00101aa00bc2f688b5055e0ac475088b9000203542b3821d0aee0ac4157802504b63a2474b80430c321ba43d180191d4a1a94126845f0f1e3a64420865f0cca18ec26a8e9d1a9239222b3c2b1055e159c45ccd91116f119474b4567855e0ac42b348b599b20b7a450c09f000210a496781d901860f4c025834a848f09241238e0c902b172c1c8c68d0ac100be017800080c72abc30b402f955e33648ed4001800210d440a400180c600bc00091c111420a7415b8f6b19c20e42450c02f2382018c0008cd11f1a0a841c88f60902b018c000874504ce00bc2c288b7053a22d49648db51142118440a8f64916f018c2c280010e8a099c0178dbb116a4b2445084611f0620562d28814916b00bc031858506060ab2456cfa905e20b945c94063805e018c45688b5056e3e3a45ac02f115a22ce4538f80915b00bc03180e1238122a61188c3703064b4a031c8ad005e018c96488a1115222b401780632592229c45048b184b6492a456c0e100c700bc13e802f115a0ad415685d51cbe4da405180a703b217b422f80631cc122be2788458915b00bc15685d51f024da405180a703b217b422f80631f050ab6156829d056a3962454c29d1ed211946da48a19f020a747b1427d9f160ad4732402f80020abc14d82b3056200bc13e90031a8e3a8c1c8cc7f18c615742aa85f5237a172a13ec435005e0a6c157800104fa4b247fe874504ce376c2308fff0d8a16949c8427d8b0a0abc181827c805f0acc157839101c2288c14d82af07224b240174391855e0ac41c88ea0903313c43ba4391855e0ac41598ea304fa175474b80a7014617b464c845f1d320764031cccf0aa6185a000c819000222841c8806318c617d42aa855d18fe33448ab48a1903200044548f808723228440c91cd00c600048e08f81072222a640c80011142229e6dd84651f1522860708063103247042f6938100c620648e085d5014e028c0008cd11f16228413581d91f021f2e22f87cb1f05228640c800100ce3e0c22f8f809033018c450936f18fe318c2ae85550bea455c03188a100020acc40c92c91445228640c82b10566473403180011d4622841c8c39104d21d12450c0010562206474b8d9108ca3a8240cc0e1056600041588ea300c620642c2830290330acc00082b11d46000403185d501463a842b3826b014e32640ec8e9708be3a643e5c5b1199d159e0338e9908be3a5a1c8c5a7004a17542f685850036029c149852b222e1b841ef40638002229c1c88f6105423e347c087cb04e609a46dd85a70b0a33442b3846100c63e0a3e5c39100023d8414f80e11cb90e46453800105360acc80183911ffa1f2c1348ddb0b4e1614680856708c23ffc031c06322ad1f2e00080e104f90e46000829b04fa00be8008ffd08ca3f92000c2af053a0adc15a80011ed639644538391199200bc2c285c70c2e179c3d7c5e922ad0e4614e82af00020adc7b583910e9f16149ac85ca8723229c14e82af00020ad472c802f81c209ca000d1cd000217b414985d500361d1401786190dba185c2a985c9006e09ac6218230805f473400092c90bda0ad4450842d055e0c4c017861686272e7c1728c2480fb05940ec402f8b0a162c73286a51cd1000645387af013e0a44631855d11420abc15b8819085a22a41348dc506260044017804b04623b747cd834f02aa0e443e587610e9e01f402a80011f46132c0b98fae86271ebc18980d300da4c1a189c025005a08c40c3831302d522a604f8291004a0114040829902d60c3c01648a7a39a1d1240cc23d049e4c347ad88191b89228645082af053a0adc15a8f5f1efa4b2472d48a581e200b2450cf7305360acc1588fef20ba4b24744489fa5ca398a44ec14509e9226e0c48520912b1c3468d4655814e195207ac0f502991dde39e877714a105660ac83770b46172a447c2b305423d9a445c0f503b1222601d8db6910f0c44442c9eb082d09de13b84169103146c2f984808a33146423b487f8dbe148a43dc5090ba521c636f82ca90d7062c431c187005921761bf838d17a5214e0a180fe908b109c422483d8c7e03f241dc0d503b120e61cb8882906f0a240c5927b229d)))) (q (q (ReplayFast.packedGroup 6 0xa0614080e10e790a0614e82b7203a4034232927e83570a7415b8af0817b10a429f883a806b0fe451e402f8c5216e44b0829680430c4c000802f04c6096465e81ff19c6008401a88b91b2e056405e87011ba902f66cb82b7056a10b47388d9b108a0ca47428351178e0b945c2403580420c4c000802f197a00d42ae85a518c602f414088d908c2235a05ec001197a0a7415b81aa806b00846718313000200bc0fe81ff0b9602f43128c7f006918964078001197a236446b84610502037466786251159203e68082a11a8d189604d81d9018646bc103428191aa3ffa05ec00103fe00bc2e580210626098c65e81fd053a0adc06e88bd0e4e1c8c3958c7f1bca403423090150d7e33d4579862519ca159414080bd101e0d1a45ec0dd005e0adc14e800103fe172c189826304b232f40fe88bd1a1e37948068461202a1afc66781590136076406180bd259e05fc3278346917b00bc0108035a6de318c2fa9154804300040178259197a07fc0128d4d1f9a03543938723012218ac31485b90cd2008465a80e28043035445e80350622073432b802111b713a422b48c19be641542309056916b363c74584611d19209604d80c28b6329e45cd8b8d172e20945cc44b18aba17a48aa93908783384c30a89eb11810c4e000802f03fe185c30c855d0bd24e4435f8714805f12c418985b1005e338c1e0470191b622b21e0cdd50ede0f0445645b1805e16c42588313056a0adc65380011baa372406f808103fa1c02457c1cd053231f2380c45922e213c48c581d889630c4c47184b111de00042d8825704c222d40178ce3010e0204478845f11da22bc38088a11c52241c30c48eb8a7a177c05644b186260a7447182b51cfe324c00085b104c222d4216802f004a338c04080df1cf2117c73d88af03b21a3c14c84b105ca237654f83ed17d123361718a7c8b630c4c2d888b711930adc15a88ea8b630c4c6b9802f000223cc01385b1119223bc23288f08b6317542f6829311ba16c4138831d119923ce189829d056a238c6c68e7908ca39fa478ce97053e3ff2477cea1053e4002476ce99053e3ffa46ac2a121410c4e07088d5062600bc00081fd11da027439e88ef05211cf646c88d713e6119439e48ed8626037401388ed00df01bc45781d891ab0c4c00081fd03fe009407080dd004e23b447881d90136030c369807111a923c62788cfa91db016c469cc7b08ca3512450c8a100bd0c4e18982b7053a00bc00081fd11da0384138831d15e2027c14888d311df060c06148ed862600040ff80e111ab09c419b85d69167267408745d78c2e18642f4871486270c4c000825704aa0adc01781fd004a081400285d70daf30ac6c38e1d08be389a097cbb70dae04bc6ef46d788be11846f1461b8c361b5c2954313800209548e6802f11aa0c4a2ebcc73246201c42eb4313800207f4964894b0bd20a042f5855d0c321e8c4568205000a095c12a829d1c262394036821f25a622cc441867300be0c4c40a48e5840a0014351823106de026a46ace3d149900be000802f004a07fc13e8d4c805f00bc472800104ae23b445bc8d513e60ae445b8ea091db000401788e5056e0ad412b88ea91cf239c76248eb9d8a366c473c4651d5d2396000821b004a07fc13e8d090d4607f45de81150436009436981b89197009c14e82b5203500be012800103fe09f40fe88cb004a000412a84cb11c6476a013c027005e423a471c00103fe0c0a470c02501aa0b7c01b85b90406004c024926d1ae624c239ec2a120010c4e21683130e79237e6b981b491bb0a3c00c48db8ede0c0c1e048d99c1e0a846ed48d79ffa0a8484c48d59c1e0ae46c848d3813e05ac14848d181522b6a467c5470c3523362a38ac891970b7c38381cf05b6231c6a9830f0a8d132e31584ca9193376c14f8d90918f163499248c58b5e3b2a45ec837117a1a8a45cc8b9056e0ad474a48c18722185245ac8b5053a0ad473a48bd830e00d245dc3a502aa293a226cee91dda120c77542ed85da113245cce89057241721e0c3c1057239aa45ace89053e3fba459c205000a08c461b801d017a0c641a348a7814211fc061855d235e20122ebc69b0296026c2eb48a18eee0bc41894845856e0ad474a87451ca6114451944b1971a0fb453c431386260b9425848159fee3fc42418ff4900b081400281d90ab230da3e5c6730e251ba602680d5040a00148d985530aaa00dc68491db01860a5c374806d259d1e3e01b827c8bb3163403144b1870e2e1213ec091193a16e201ac28b003300940ff8804800309f400c800101aa03842ec82df006e024401a82b71f0212c4453403584fa000406a85d905be00dc04880e1006a00642588f8e8dd308bc369855903b1176613e80e1003217646dd8f8108c230f47c146ab94620bc452045d984fa038401a8019056e37147cd8461187a3e8a2a5c01d0dd912c617786f2806b00042a5827d0002009401a80e1096100d62c28035020a476a258c27d000212c400c842901aa2abc8ed824d0c2e352c2a9858b042217641a546658e421b1a2bbc57707ea0fcc555454b81aa152a2bbcc1507f22a62265c727006e02442f3849f0ce21b1a157c34d0cd20ab62fa808884fb000406a801923820ab4012854b006a09f42658e5f055e11946c542af8032470415684cb1cbe009400080d50a9600d413e842908be) (ReplayFast.packedGroup 6 0xade01091350586048437488ff108903a601082ed11fe0f3439e86570042035407483cd01c60bb447f82c3024210a400082d3120e07341b4814306ca22e496d82b7184215bc45e48b9800210a447f802101aa0bb407483cd01c6241c32b92db184222e2483d2cf1211195e01083cd05da23fc32b873d8392224a32bc021079a035407480e3000248042ae92db184d0f3604f80e901aa000474f809f004203a406082c3024210a406a8001036207642ac8db30aba309a074c02101aa23fc00083cd120e03a496d8c210cae0b4c6218d608caf0b0c09082df0c5618a439e40e9920e008447f80e905da035421480010cae4b6c61088b903b20f3c484d1e91125241e8c880e9879a4b4c074890500420f34969809f0186013402280e91c12089c47f845b108903a6000841b0042035421488fd01d122e60488e0906de1cb21e6c02111fe0f34176888da2a2224a32bce09077622349118d7e879b000420b83d1079e0a2414583cd01aa23fc2148a4d01864b4c02680450096195c0ec89070d260e641b982271171241e0a580211c1248c44224657804203541618121085207640a6890705be382439380370c5616e43348656920f008489a8844920b1a4c1cc890692030ae436b48ff80421864000840b1776035c00d83130e1a10a44f58d530e5a47fc117836f03b123f68ff822e8b2b165472f48fb9d4e3ab42318d9288a7114c7b148f99cc20a7c7b2488f911e134c26890df05663e72447c88f0996443a47bc4d1074923d61d284d5241d222e24c8f9505360acc26590208a9700442a5478f90460e422cace6108be399214ec46508c642f486284c5217d09f627b859482eb142c27981d8804300840ba878f11160b0c090800106760c8c0ff81fd04fa0b6c8a7821d053a23ce09782a10dad1e3e161812104ae1e3c16d48f18dca14aa477c04d177905d697e817490bb119488845679e963cac2328dae82eb0084161812103fe09f42b381748d57193450e460790ba181a0bac02102ea07fc161812100020cbc138827d05a2105435580e28f2b1e5479e48e19c96394c2428e4c8d5707f45de4607870e2efa0bac021058604840ff827d02ea159e12b8d4c82eb0004010832f04e20b44071800100420cbc13882d104360b0c090833d03fe09f40fe833b111610a468486a302ea159c00088ed065e0cf4168833b08520f94477923101ee1aac45d86d711c2181c51348e198920bc460a48bb91762382355c6ab25be1b5a477c2c3024210a40a281d891db0f3c0d8841691c73044524837f17ad238647088e309a2134c83548e3a0ca135484448e19e3e3c142678f0c91b33a2c14f8ff091af3fe414f8e9291ab3fdc14f8e908e8f1d1c22d48c991923ca46d684611e692326464846508be3692464cda308c63c82445c0210b1a0b0c090827d1116476a45bc3e308162bda445c02110a7163418146998d321a5c2954655858604842148289079e14fe29f81d88a471b7c0c4852289332d0c24c4391852e159418c428d8be61cb2010c2dd10a6020404380d50586048421488b711aa09ac10c80210d1e0764146802309fa0532146c8530586048445b88c911aa09ac16980d50852195400040218042214c45b88c911aa09ac169821d05860484214800111160a34144841713da0e42445c0d50586048421486558a7a308442180890692195444544e789ce30d246ac3af116d195e276865691930b0c090878f23b522f6044834891730b0c09083cd051619a41a448b790a6021c01080911a9a087410c8c65116e359c6bf877705e216f404891db22a2224c60048b781c2214a41fcd6722b21194273883f1f1d214e1368021187a211610882b30dad20ee2aa8cb48e7b19c465646b78d6e1cb2265c4d509a6435a140c6690bd20222010c02104d60a04043821b04321864161812109960004214870d0e5a476c18980d508161cf40ec4021875e0a0412d8091000200843da473d89e61cf2140c26d043609cc1408429000220ec30c870d00e120ee1698cf504220a6c097480f8d3a1cb2140c0010122476c14091908f6b354c16d473d88520b441898bbb03b21c06011814c8c4b3da414f8e648b2b076428581f9029a159e07b84de881b13cc3964313879e029c5dd429d839e074c2068afd236d0a060108d4a83571c3439640718d7a1cb2010c40b0c3100060008021062601c40d58589237246cc0098dd50e920a5414885f5186610948aa4203a5b6029c03e41ab80e20c4c00080210e8a47340d5804904060ea42aa92db052a0a046ea41ab80e20c4c000802103561cf414e88b6835701c41898001004206ac464829d98c615548d940718042000403885892366173c2d388e080e30004010829d056a01c418988b70002008414e82b500e246cc2a9803705be01ac013429d8002008414e82b788520124911850f0406035411387b51076155401b914f014e0a5c0c386ec853b000401080250dd24642038c001004201c414e82b58092080c01b8d4c853b01c415b83130002008446486d72366154c01b806b05bd01c615a82b7053a10a41898001004201c402492230a1e019c10182270f6a20ec6e48e070aaa00dc04e8567196901c615b83130002008401288c90dae01348d9828100e244d49188555013e32d42ca87bd005a0cd40c3817310a50c4e0108313086a1d12189c5d90001)) (q (ReplayFast.packedGroup 6 0x178a150c78f06910a6e12c8f6f0d4502e6000805f0122476c20d8d4d0042097410e825901aa10a48ab824d061632d42c38ad880bf0084000805f054202e4362850304d20814002829b0cae114c31c429b883631fc8aa40b9854222b4010830b18c6469c05c829b056640346e5901888a705541f0c49903661c72150c8ad00be0b8c010800107ca0cbc19e858904b20cec15085c70d7213f428180dd0f5622ec1f080cd15a10f8645d844900b60ae6438872c854300040108589009a0ae4191832f05c602441f088a1004200042c4804d05720cbc456830b0b9616948d38815054201121f0c37106e615643908699014217e215cc09f1f124d4215bc2d304d10a7e34d849a8403172435c85c70ac2455420b81038dc21b9438140e98e4216ca05ec8b5057201168348e0108c241d2015c0db008a179405f853e8043040c0708103005602f40108067056d0086015802100020cbc8d18744817b02f4015810316d2019c010800102ca08042ea831326d2486a05ec02b0042040c0338b6925b61754100402b8206021c01586e9053e03a408192d70e8e0b8c010800101be0f843b780bc879b22e438840bd84ae4b5c19e832303fe0cec3a886c708a628a420b868f036d00ae07486e9053e4b5c1718103010a0204000850309fa1dd42dd82570676163419e87510d8e00ac34187210e521a4c34685ed0bd620fc31282e30042017c081800107ca037c2918619097210541e682f105ca02f43cf81090b610f361e683a511c516ee0748021000209ac10087fb06b10f86010889311590b8e09082e505c50f3602f899511c6042454f4359a46a1b1c3498230853f0ebc07441f5817e1b8a074c103010e20648d1881902061ba414f800101d2095c19e8021020622b4449876f079a07d48f1835911421a945d0877510890d6646c88d5091e124474a40e980421ba414f8233000235fc4238d6704d622843b781f523c616ec35284a706b2142c91884e701d2224c26087f507c12066374829f00020cbc1d3874780421c0642388ad0ede224a2b7c5f50add16ce2fc869885c70484171899288a7109414c81d907c61c8437286e10a5620642d942b18dce3e9214fc0210e02000430c91a30e1a15243748103010a020404380df0562095c191840b24ea0a7c3948747129620fc2f588a125820dc40e688ea853f024439683731142325c14f8cfe856315240818081012200841358205000a1cb48ff823122e20dbc0ec88af04030804229845f05612116422888b08be3b1c14f901e9117403c14f8eb0908b3ae414f9016907f236446b845f1d1a0a7c7f94701874e00840008619020602040438c4f0dd2102c1ca927504020084081808700be114c22f88ad08921c0427b8775056323e414d82b11cf51c0600083e5017a311c5eb82f918211ba607081028c7318e47fd829b1ef918e615986388c4b0c8c1f1818b030e1a8a170c12105ca0b84481459f80361c02229c45305360ac473c456f87a20a4a22ec64d23f50806312829b056239fa0a1c3e3082d040e0a18001082218642018103084600846cb8c7d0402211a1e6c3cd0b3e3b121e6c29f05724072081c001020608040a141038286000420881430846000442280dd020606c403741038042040c4228b9513ee050c211861900024b4c8d18331066611643a3841b09ee13a44458aff05ca2b3a10fc74d13f5064688982288207040c0a141478caa026c0c84143828e00840a18d970e8a15bc0f4800113320e540ff827106ea45b410f82210d32117417683cd053e17b4097456f828e00840a1874504da09cc41f86e90c31051e01081430e8a15bc0a380210002102c197827118e60bb41e6829f24ea04ba2b7c0210e8a050c0a380010ade0f3463989908adf35cc2c688c7067606dc20b8999116d051e010826d18e6084415882ec8287000445e804d09f215bc21388bd009a07a40108745000219540a3814b0286156404f88cd11e648c44c848cd884e163430b83950aba384c47282708adf00042b788bd00421d140268991004200041028c73000a233447988fb813e318c148855d079e30da466c205000a1c3427c8812917b00843a2826d04e60e5445e46e98dd2000245ec02118e621160108211108a0a6c964812e8adf00843a28001117a07a40268999065e09c41028619000a15bc8b69231000223cc04f88ed0ab219522b7c0210e8a000445e832f04e2186402681e9004231cc00088f3013e318c476856f0aba201245ec0210e8a09cc1ca80210e8a09b430c8c73108922e636d8bb511251ba638686e8902747fc61b47ad9052224a3d5c0bd18220b8c5d547a98f3e233454f479f85e20b9453c444d889a0a8461446e9840a00141b383a301221cb232bc7ab05663b522b7ca750add195606e81d88adf2f142ae8c36817b0bc41728b968043008432a80bd058604848ed8fcd0e4e1c8c048862b0c5215bc6b04655817a476c7e680370c52185c05e8c3d11e5165634c872c8adf0e6433486c680d310a416d914f00d223f22a5c01b0a950f3648082ed91f62bbc2328926817b0b7405e42b78f5203a615c82b30b2902f647f80210002035417680e9017a038c0418655121102f607488ff05860484000809f017a293406192d302ee012c02683cd0f3e0ada1e6c0d50852000466f82df10261eb442240bd858604840d880c10179) (q (ReplayFast.packedGroup 6 0x8e43d447e18132084c30c91db155e230c14b45e78bce1f8223ed1a108f9228621a83ba8fc328e44f5881f0ea1165621385948717000404c821307161f848a7489f8b162ba244acdd91129215e6dc8da9092636520c7c18f060120e654c8aa705d629ea417c09923b51ea621388c510ad1bfe41791a310711bb604c8d4c8b67026410986ed0852476c6a680472402157414b8ae9011230843d4437d86fa16ca1c1c2c30edd000e37f819f00050df61be8b2507062812417c89f105d1e3e2fa8c210f1e0a5a15ac2b50425227e1d58838912b0c040c78cf2905f0004447821307262c9c5af8a0716262d744178ab8911f0b7441c488b95c62bb41f58b02871348041c48ac8910f16142e7855d27011fe63fc9380910b2eec8ed45b98b720b7a441c369069121c686e84d321a9215e56080bd8b1602f2367c6990d9d1a5e1b986970d0121162b28cb6907f27ac0d54839800220de5f88b5c8e371cdc38d4215872a08522a2c72f107d0a9615285448417009410544e583b613921dcc3ad0771068e39b81a2821b00940864707a6561c1a3fdc4d5182d141e34d85068feb00049af456b8d6215aa17dc00105f51a963fa87fa8ca71fd435240d781ae20da29fc13f1071024e000809281f3194c07c4421840a14fa1a9c42106a520fe1c38e2489cb04d4272432d865a277a3fcc5e70ff1026600080988c4b18945a845e58bca2d2a1c5c38b16110dd61ba8cbb0ab1206626388f721a520565808aed071a27e2382c72f0e091b3e65d86ce901b121483c47fb800a08fc63c42cd859a1d648bc47f5847a00123d5c7ab091e124465347ab9af6124c65146a58d4a00123d4c3d5068501e6029859700f11e7e3cf8ae107ee0fa4573479f94ba295c52c42f7858a0bda3c7c3d506951dd690788f5243e0e923a3c14509d201ca3a2c0f718b50ee60438d7507711c0e1f282f88e03075427a46f388be4212374c0df03b11b8e5998b1f16ce2bd45bb46e18ed235ca35dc48510191a9611a8ccc8d1b02a423e46498c920d2a32bc0bf018200b231cc63916a5061e0c38a04829305240fa4389a5b6358436e8bba86fb0e241be8a008c734d5c532462594e60fdc5c1460787d227d22fcc7230e2d179653683f716f116ee08a81230059061e50a83f713c905de0c38176870b0e145a8837d16650e2e1c58b510712284a1c5c38b071e2812253c6d3094d16ce55b89f106fe2aca2d8c5e500f915be102822b0a7f00148ff452397ce0fb454c4501804a06ec0de80470da5139e0c4851e815b073405685588973008c054806083f31b4c0fc43d787ce0fcc544430986120f6a07cc3d701f20c62075c0eb1915091e0118ada80c3018412343258c8a1a020a1c1b3064a050a253c86b082d10de2a9855f0d010c6e054818909010ac620b831b05610fbe2fa829287c70f8c21b8a8707de2a8a24cc5f50e59114e19182b0889b220c412443787ce0fd454943e387e60fe41f68bec878313a425f43b9823a18120a6c69102990bc610280050462390428042e38bbe038a170ca4305c2215c51842e18c0e33a2159c133267e4be211cc0a719f104c626a823880bf0d244118416806f17e4295402183aa05c2000c0210002017c01b813105660f043a242b38846468c35d83b8826316149098e0908460b8a01bc43701aa10a4159802107c632f442382f100be0b8401b82df0b4e480409882f100be0f8c0108437006e10a41598cbd108e000496d8c2122a910de159802107c632f442382f100be00043a2856f0846468c01b91bc87c70acc8c882b323120bc402f802100021d148d180e3065e1aec06888470e92379a1f0c0a7052d0b8e1718c9a87832abc9c043b99c264e02159c2b300421b14178c05f0ba60082171c895231d0ace8d182b301aa10a402f80210002174c01b82df0932476a01bc0370de50ace02f87448543036c03e40b981b6210c29e405f80be0e9c05c420187c61b8447840b9a346017e02f80b902da017c100925901a20b8c06980b9010e047a05cc05f0402496406a802124d2098c1dc80b906162f14423420180be0eb402f80870002080419d8269040a00140d9829b80960584412420185c6017c04380210002499c5fb860508a2075409d813d05660a6c134821d05360a842e486bf04020d2444385b8854302442e591db1a12161c15042b380be11440a0813d027607541718605010e2fdc906802105e209a43d482e300420004351809f05660804391862511090ace010800100c60aca178c5a7186d0ace010805f0616318c000833d0b121a8c2e580a10abe22b422685050f5647ec2248535243e436208fc11f086d02f6709861680c716149c88ac90e1a303202fc05f0042161403180bc82b31da432a40bd80be00842c282e3017a171c35c83c100b622b422485030f5502f602f80b98e9e008202fc2e30042017c05c842901aa02f40ac825f010202140e48d4d09ce00dc048862b0d7e129c44984fd0a063db426484cf0a46227c25c82b32205056602f9191017102f606a8cbd01c502e602f8701115a017c0108589197a09648c480b90b8e224c41891a922a902e60108cbd1b2e1624000832f02b2172c45085a50179017e07080210002017c21480d501721afc362845304d2140c24c86570c720f840aa888f14920bc450d44998836027c51b915488a709640268f6f1f12) (ReplayFast.packedGroup 6 0x26421683d7089234246ce88f121910d6e0ae8001013222ea08fc35b01c6034c0688d97075a05c46ba811e85af0b5c5b747cf88ee0f641bc439187222b721e9c17100420e9409d83d28a373ad470b44818a361202291cb4714d20fa459d43d3943a033422e41a18db606821c8c52307e61f3a053c0a710160f4c1c84573967215cc86e857921b515ce2b8857280f301e484c45738ae6437a498c2712462009a03cd0971c063f3c03c8ffc8bc31784992492d84220bb411b812e8b833f2c67785c0924f07a4171492584da07ac171492392463ab4762848f1d81248e49190db0922442a491c49509264352490caf5169523c647885bd18162f2460d8af5173d06462118d7323220642478cc09173a2f1c57a8c18910318640c5d35b11e105de0c58176901f12bc36f880e80172d845338b4500162d6a3a9c56f11020642124c2490ea5247e71f848f1c71246e6f7848f1bd50ede70e83b71c29238624784851e7122a617c8a1088ff307c2f58a2f08fd05a60b4801e8c5b384c31648a7884208c2262c4c511c101e611f8078805f07b40174793848236fa2dcc6b10b710856358821485570aac3c9483d872a20f2440c0a9110122960f788a484fb140c13e480583d6229a3a3c0110e8d093653a824c8eff109445447498afa1dfa03cc62f00f100be01787488e7b07ac4024679814219e2101c2bf1281028e051820286230c4439e4185830a155c25d491987ce2a3248bc8d5033e067472347b585be1ed40e78fac92271b4c0dd48d59e0641640cd8e8887af0f5c4e645e18bda178493a48ab93ee2b32438c8710b3e314a438c8d510e2314a1d0c3a117ed1f3e5408aa907022a62328c6511c6118d639a86348abf22ac54a452f8a5e157c551452f8a5e14e4611455f8a5a2a720c2c7cf030a157a2d6c4ed09d616b2488c16f075e007a487c16f003d24367108e2d08be38522b5d09b2146118470840d9980e036422c439b8ad630f42a9839a8f3f1094223879e921713dc95e490984c635ba483c70b1819241612082531bad24066b98c3683f3048c0fc424984a609246de487f95b6167c6e841179ae6045c0da455f89761f3c2af887e8ad730f42b58bcb05b123fe10c826c91f3073c0da4117822e0494171462d8c5a1cb247bc80b0c9d23d656b877c848f12dc8fd8247034123ce82184871d0d18b6210862c899332842648ca891e3156c38a48eb9b12239435b84651e8a066476048e59c16425423290ae898b30142624643a06e40248668643218d131686784c521b9238688690d509924402328cad51c2e131470f463fa44a13ea07ec63f01fa0f741ed8651229123766828f1891b34354760848721f1235e0088c4c91ab17ac640483d872e007a324c83d26e112f607e864909792336243849321f9231e66d8aeb218a118c86e43d787ae272c54a48bb88ba22ea45fc44905cd22f600083f491770e941fa48b98d3249321facb2b16e20e045a44035806a0fd44f4403587e600d2335cb45140e299c5b08b570cd62d7a151c6d705da12542498e66838f10949908518832b115c22c855d032905760ae81c7054522de5ec837f182522d61c3838d178522be050880c915b13ac6fe489f80021d7244ac9e506fe29821fac3f513dd2236093920a893302ac44a4379a6de126465a437186f229fc4f4838715410576833815d1be902b61b983710d32074c2f580ac90e302940ec485790ae21c42488493210d21c674a848f1d21218e1a3880b0d4520364388863091e2032438d069210e120c83e4863a0ca12248304857a0d2419424a8e8a902b20545c48a1b071e304a419c34522ca0d3240cc04f16810e161c28b0a8b8317045bf471f8e3e2b0a1bbcc3d06ed16b628881d886ef2e8422b8cfb0b5a0dda3f0c40305ba4d42301c60314811ea640583188f2b2ba465a46038c0629123bacf7f15bd1cf61ee83df0512218a1a9c1db06a51bfe91787148d1b077c1e1418983121a322bbc57716e62d241fb8a6a8d6f1adc755819d1c951ade0cf81991e4d17ce0e681b4803f038400f45e78002179a2f8c6ed042517be0d881d881d31c9c07445e7824223a417489288b6700043a68a108a9722fc46e8ae4874b1dd41d284d31031101e39486c68093448c203804909063a3a246c8e10f2a12342498f228a330a3423d45118a321d12287c28d090112962f785f3237a30ca02cc0590f5221c21d5c5a71a990abe2118099055d0a362f7828c871702648ed8212871317bc2f98070856b000471542af835610d214bc5f50be21ada0e1cc97092634d2024d1231d15007e00f80490a1e070c8d182b4803f070c8d182130dfe0e2439e850f008e0e240e1829723462c1496d801f0b6614448ed8429044e0abc6108c428713035414b81c30bce2abc16f91db270218644828388852f070c37f82970716468c109438b85ba03541c5429781324b6c30c84331c12084c2878aaf23b6011c30b889f052d070e0e180490a1e0cbc21a82b48387070c1d587e0843f129473641c38ba6070c00092db0dfe152c3f0842307264cd404c84350662103c449847f0be615742b2872d0d3a13dc42b821f14aa226455e47e18426152e0e186ff013222348ed41c383860eac1cc861913d6084c6a6838923b5070e5b481c325b6152c1dd47a980b2332c268910c8a9702641098e090fc2152c8ed8aaf1066))))) (q (q (q (ReplayFast.packedGroup 6 0x1954012804b0042044405f8127028a142a088c76901ba210c025802102564b4c13e40638662002e00586c500161d3c00580630222365c6b981d90616357c12e843501a104461d3800b0616469c06e80631a72097413183950696202c18c920502221bb4631411186963f3440580210222242c0b341119216142a031c00b022209741d783a702ca27ac6a68063079a021a088c0dd001609741d783a702ca27ac20a80631a9a028c07f8d4d01362264388815900fe1b6c08841658016059412e83a701460ebc185861301c6357c449416580160ebc1858d39074e0e5412e82630b6a0dec0b280dd0042142c3768167813216b40ac4165a34e03741f284f709be03dc25f92050bc60004043809b0dc605945a98b11169e2c943118d1882cb0d5417c89c0814f16a48d4400b814e002c0b2816712564d6c1ca834b02d62404136416b81ba09b43bf88f682cf002c053816501aa23fc30c834b10161bfa0b2c0a70c321c349ad800b02ca46441368d730c5a0d9c61b4165814e1864005826d02ca0e5420a92d305e10596053861902c3102c4f58d4b23b504fe2f98c7d0be64b3a086c02125be008430140f9963e2d441758b7e814f0e9c1ca810d001604fc1a5809904da029c06e880b013200843278ea90efe4b4c2d78421232603e40ac827d18b5029e06e834b04da008410d8d0923b61e3c0538655081a03d209fc3af072a0434005826d027e23ec04c80dd004216440ac81610b5a142a0b0c64d01ee07ac27b82cb08d2203c15882230cad05661d284df010504fe010826d0132037410d91db027a1c4439688ed04fa05d209ec7230836476a09ccb2116a60bac5c04117923a2d3a086d191072a35cc005826d186e038c2ae809d9abe224c043402f8a4600bc54583e7152d00be1f683f317c9002e005832f0b1a175a005c31d03fe0e9c197800b009a095408680dd005e037404c809d1a5a137c088c4f7059502767e6800101fe030c04e83db02222b940158b3707e21c645a941118146030c0508206821b002c06e831d03fe0cbc0268255021a00be04f8d1d0186060c0178d4d02d5043612a800b065e0e9c7e680dd0132020c04d80a3021a34b43a283a4821b226407fc0010742299203cc4ed1439002e005861900160cbc2c681e90315002e005832f0e3210d400081e9022e35cc12a80d103920c74043876f07b601e4572802b0c71036e9ab8b5280f3446403c40d19126028e04c8d4d010d026e0008021037d021e0008b451ae22d72015c00105d6297c1f48b0e8017046c1bd83af074e0cbc0ff831d0016186409f8616801707f40f48d971ae6008438c80e30a1603442ef802b01fe12d400084a10015020e00082d680ff000404c8b4916de35341758b1680fb0a346af402b91261eb469d8139096a22b2010c021023a00ac0028205084617c401581d5075a1142015c021023a020c010807f017e030403e802500561b0203ec07f004206c4150802100fe020c03e80bf01821b040f481ef0792122c5f04083983a01f203fc07f10f601f203fc08700fa008407180d101a601fc2e685692702357c23a407f8042021c08d407d8042043403f80db005600940d8807c80ff008408e810d01be0444043808300fe008410584150b6207b40f480a3013504460b7810d82b2141408880dd004204741dc813d06660ec41d4810d259e0e2c65a8d4b0aaa15942fa87170d0104f60888021017e030409e85e70d8105660ac8111004202fc060813d023a358c22186c082b3044406e802102ce05b415492cf0bde14fc1d683a902b20d2c053838a82b346cc2aa8cb5071504460b2811102ca05840ac41658042046e6b981b682230084088811b0bce0b8a09ec0211aea09cc302804f022205640b2813d0cad05660108111023605640b2c927124905065e28dc718f904fe20e8e128277236442a8438823f02a424084768227437c71f846121ed026e0f5809a814721f4423409b83d2091447440218042021c43d8509004205bc04391a3000217c40f59337010e1704070816f23460594041807f0dd205dc0c480990426476c0518bbb0c3a20da010c5090136468c000811f01ba008409d91b30aae15548da8c872486013404d85050226170435284ff143a469c22684c5027e0a6a09dc09b2346026c010811f0ba632fc00081138a0a2af406e85c1013217c4109914f157209342248bf7070a419a04dc021023e026c8d983970752154c969822f0be1026e1d48021023e03740b3816d015e014432a92d3013217c4109914f118a1f3a010c3ad23460d6c09d85890b961694185811f01ba096469c85b918c6185c1d68d7511721414000802102c2044c19d83290f061a8c04e80a101360f6c02d829b117e0eca010c11f0a0a0d6c1d68d39027609642c4830b1aea22e430b80dd0b72318c2e585a5000201340108171241a1b040a080a1143a147c14d83d3067a0cac40d83b305ce112410386430a4e14d453743b3901a0f5c460429b96ae0fd4406413b875a09a41028005023e0a6c09d43a188e229c209dc35b075a09a42d385cb0b0e34e408f80dd02e20e841a68349027604f41c8c3190132208a1adc3ad04e213fc91883b304e614141028005023e01346ba80dd25a6293441280c3039a04fc0b0809f01420d6c19e832b05ea0f6c2738273009a030c05082712462057449883910002) (ReplayFast.packedGroup 6 0x32d40af416d9852238479384891e45048e33e81ae8037006c20a81b902fe04dc38b8719241606f401280e10cae05b40f78c3d003600840dc81cf026e17e495187191a5a19f40918745045d07be01080250f0619cc0f7416d803606f40dc817f004a195c0708021026e1c5c38c920b0d8605b43c181ef8cfa19ec28584550ab505b609b87190d86006c0dc817f0042073c6968c3d066e19f425e822f0a1504de20a813682bf08e40db4137803606f40dc80e10306352c0bf81d1039e00941158ba30f46057c8ed8137044e220420e890b0b0a163428883a5069a07bc0b6800b06c222aa113c01b037a04dc0dc81831a96057c0bf935b0f4603840e8822b1746162c38580bd0112455c33e815f23b6008427d850b0d3613bc18c80830002082422488c9004e190c263851b219d07ce00082268037006c0f9822b8bd644840658415037501e603c81d8841320bc04341f3988207cc26d8415234107ce00d913903e606cc33c41f3a272006c20a81bb254621440c0850e819309ac00f401b823a105409380c900361c640d7c6730a15006e08e81270192105400d850b0ce61c5433286d92701048e20a80250a1619cc38a866518821614440401b882a009409381231c7a047419c831f18821c546a885df0e4a142c9878399075e07e400d8bbb071503265d184151c7a08ac012812301920ce46208715083a22042ef8725029213d40ec91830dc1032627e8ba3082a38f41158025024604740d784130bbe0824064822f26b64e440f987290e0107ce0128149259e07643b4818103e62eec0ae88cb0eb905260128148845f009442892a309ea05260a491248193105471e80250bbe104c27e84f101921c6438b92a30cf607642ad84550da5032661e80c926b645c413785f082bf1c9c395815f017a17e2104c377041106be20a81af068206ec38c871524861b644a541af868207440d78719083a384c4a588188457136426d863e844f1d740ae422590660d1418783d50ad9088e0db833103750846392871483e70084347801e83df0d1c1a5924301c2002a0e4c58d0d62490c0268619122a352c2f686dd0816058c0e3c21b043a0c44295414d988605320e1c0830212026a0dfc071004227920d4c693254d062e31e80e7116501c60c581a90b3601c452f8a7101fe0ba496b8a54835301c452f818b14da04d42818a7314d2041e08381a1a70a298a038c07114ca29c40d082f314a906860388a65031629b409a814f0132353410c820514c22254345931b0f8e20847e88a6880e30264538807114e6035421a82df229e468c10281a90c822982038c14f013210a48d1807125ae468c06a8435073e0b7c00f8191827a06420c5c18b09fa29ca0c5c09914e21cd42de818b14ca03fc1798a551a9a081410c889714c1062e53892fd14aa0ba416e8a5e831320c4449415782ae0bac5e74177893e1ebc30941759ada08ec64f415780421fac59840f98d222272068c0830136042407f40c993be0c2c2c293910d2a320a017c021003e097c0408265010a099c2da80752346038406f80d10616277c9c08001014602646a6809b02ee224c42b831b08f61d743748ba10a16055c01780c909ba1dc407f853901f20e345a941578cfa11a2064d381025a224c23d831b000216d401784dd0b0e0bd43b88699038e105c96e81750c4900be0968893013200040648e230dce0404093827701fe076c0ab876b0fee11b423591190bca113c01740c98e5a226c1b680c882ef109c02d875d038503460bb8021003e1724181826722a203848d1825f01a105ee5a38b1112422c920bcc03b03e602d20bbc021003e097c7e685c90b8e038413391a304ca01d428184fd02ee466403a8021003e099413391a301c2171c2e4825f1f9a140c27e81770d721afc7e693810c321e8c70981a1096e016c0438d6b099201fa0bbc021108e05dc4498a07168a2c4c5aa8b570d1a2d620bbc8312352455c02d87ab010d05d601787b30bc905c62c3882682df008400f403f898600fa0b6c6ff069505ae297855e82cf0d9c115415988b6056422b41658ca20a74262415989ee235a0a0d11304f904be88988c48237365c07180d518f904463ba871e813b027408888df0222009404e800b0182037405f811b0ab2195496786d3025e0e4c109412f844a178a08dc111001600844504111813a002c207832f00420eec08d80c101ba02fc2f783650ab227dc090890305ca23a204ec09d086a027400580210776044404c821311de0b3a088cac10be1027604e841113d60cbc00585910be2002c01083bb03d60d9c396855b044e084a04ec32f001604441c982dd08060272095c0d302f502760108001056a16cc2e0809d13ee092403d9311226a1d4c242890c8223002c01083bb082e0e2c1e781110caa0b3a088c3650be102765628ab515662b1c52a8ab115862aec39a86870da205e4099835280c7384484d8465216d002e1d7800b0e9e018c0058d731b2e0e9c8c881d906160272005c00b066200940318111022a048c171411996de16f45b841118232002c19a831f072a018c01081110c62235c30c935b13d609b46b982310a8e2212088c00b00c60cc4088411980160cd40318331063e00041368d971ae608cc8c880e3187a0504176812f0dae0844463802708321bec3a44111804a046409482e280c7002c1ca80630ed2)) (q (ReplayFast.packedGroup 6 0xb6c633416984ae05ba0a1c4651e5904de8cc8f3e81e70c0c7794073a05e1be4815405781e602bc039805706760b2c392842503a2109c214842300961c5401082cd14b614840b5871d0a060cd4000802b0eba349a039c05b0596109421181f1028600940b481f300e60ebc48884fd0d8a140c46981d5026e222c16b803f030a15948d342d780b6194423284c483ab016c0a181f103e601cc48886c511a60ebc165842304221e7a039c0f3084a10a4211802103e6109c1dd81f1000a0814070826d061601cc0b4805b02860b2c39281d10e2a14840ea850b09821f24309919d0002081c015817a83ab03cc211802103e6109c1dd81f1000a0814070826d00e6075439484f709ea235c8f840f38852108c002820500b6049c0418449014501ce211802103e6109c1dd81f1000a0814070826d028600940ea872503ae012c0798a5b09b2142c69c84e9241201cc90c80a1005907ce0a181f1015e0fec1658344828700840f8833103a24dbc3928423028606cc1658005040a109c38e92d30a0613dc070871108b209a444381f2859b4dbc6858335067634c462a8d4282d308cc22381690ca50b2e1a082cb000a081421185f08597001410282cb067200bc13442cb86722a0c002417d82fa4aa2158c19d055f1344154c041021e474422542a18b16241a0bbc585159205da14ecd73037506d665a83e103690a6e0058272850b15fc3314167918a059c9699190805700ac2a540619016193c435806084fb076c0ee8a0484ef07ac40583691b9a00b2137c86b23d908ee2cf8aca82cf1c842108166846f1af42854235895e4c820cfc5e90c35065e12c87fe818b096c00f406b8042032201fc4d90975003641e8c648013067c7e180c51ee200243c4806a801300fc821823b018a3dc411b90530afa067c7e1823500021e848a0881108e641048a8903d1fda010c2ee8d23050a3a1c004800d2362335428681950a9a138425684e9208d00fe11b9053007e121481e403f818a3dc40cf8fc3007e01ae049903c807f065c743823b024208dc829819f1f8603147b8823500021e243c8878d0f4245043f7884b10ea11cc24e8fed2082414404f85a5207a03848f88457209a00fc823806b0e8d065e11b9053018a3dc40cf8fc3046a000401d8197175108ee0628f71046e414c0cf8fc3046a000411d8e871a522ea43c8875704de2224821426f833e3f0c16283831fd908ee0cf8fc3058a3fb4161823b0ede410a11dc23720a608ec828862f033e3f0c0628f71207a15f400086bb012508ee0628f71033e3f0c81e80930f1a212c1628fed058608dc829857d046a00048a890430c1612141758c63168a2ae496b830a846f067c7e1823704760b0c16292c91fd908ee0cf8fc304de37c4029823b0b0a03147b8903d01261e248a080430b0608d4000847319aa41042c9882d05de172a137c0e1046d08ee81e823720a2119414d4237846e3a1c81e8491209908de0628f711d0e00ec0cf8fc3046a000481e8583012608dc3c88fed0eae02dc11d808b1bb21752133c01b0c31067e81e819f20a2117c133423b9d0e03147b8904311e622220cfc19f0476099e61e90408477118481e419f9be2097c0b7411b8d261b1a062c02104de37c408d819f20a603147438d2904ce409c81e823b20a2160478081550002281a11dc23b04df09bc65e905084df067c829811b04ce09dc813411b833e414c0628e871a52099c8138001013209bc65e82591f86353408d9031239a1bba08dc0211be200040628267204e34943f38155013627fc20182c502363fb2137d051033e414c31785710132000411980c51d0e34a413390270042284413787e7007205546f882571f86353417b8fed0ede0b34821426f800209bc81340c5833e414c133902700420314150825904ae41446f880010c5e28440aa87e704df40c48e6937c818b03143f38fc304ce409c04c8d4d04de055414d426f8002008404d89ff0fc209ba062cfc3033e414c13390271a4a40c413e81ff239a000404c842d1a9a2d3c14e862f1fda41440628c630aba455a13ec04d04ce09f481342a184ce409c0cf9053009a09f68dc905104ef09440f7419f833e3a1c921827d146a09646f8827720a109f62c6810504ce09f47e18d4d0bc23fb414ed031204e4734630427d833e3a1c13e829b81c237c213ed03d0c32067c743904d24860134208841523b2410c241846520a20964051419f80020a6c13e8fed0b1a099c8138021020a476c0cf833b0fce0a7465e825720a23f0c1628b1d13fe16f458f898725ae055c588429d815e37c46b981550136413457c819b037d067e13e858d020a476c14d8fed015e099c8139031239a10b458882c51f86095c6b981bb037e067c826429b84ce409c5b488191be23c040aa8021049e27c213ec5ed04ce252c2f6858d168220640098347177608e4467427788ca40f2137c2c51fd9099e81e822f1be211942309051208209962c482630c8d091613191b4847711946f8422f84c2243a115c25b121d089e130800a83df000469e412f918e30f448286f680d301a496a85f080d3008400f809903de01a41c585ed196a0b3a034c205000a10d4157870d06ce04bc034856e83df008400f8433071617b465a912b01c501a61898068839f35641df87a70fae0ffa01bc55b006d06be0e7817f0ac504de09b8c4082bf) (q (ReplayFast.packedGroup 6 0x1fc43b187e90f6e1354073863d22de47f4018933b02620a1485a872f03b61be47c982ff19a500c626a8030801f039c0f387c1001e45bc02a834f226a423a079c4d301e61be40c590291d060b040df41e38ff6062c31e80330cc6387470a8e1b10ca176c42587f4826f18f492040f3807200cc0208d92818f15e42bf90988087066401c80e70c7a0efc254810e807b0aac0fb90ca806315fc073863d018d0036197800d065e0cdc11382110c31000e19a8003121200c41178566806308bc09b8909066e0cd4113805b10da3302006c06101e5000e4848337066a010c001800d007a08e437d803101fa1d0c1178ccb08ca36aa07ec5790cc648e4448400d866a0c7407e8e4500060cdc021823900020034721824d091e393a006c335063a03f40018031001a0cdc02182390df60004197849904aa078c2678e4e83c7010c2bc85fb0cc621944258e4f0e32123c294822b15f5000e001833501fa392a001c33512123ca411c862f00063c9a018c337066a010c18e863d1dea153c0008337066a010c2bc82390df60c7407e863d1c8a34a4307884f0fde111477e400d81fa0cdc19a804304721bec00085790bf60c74246800d0a9e18dc31e863b0c1e391477c8ef51df62124427808f007a1ff43f784791b9e143426084b709d208bc14d400d866a17ec07e848d066e010c11c86fb000215e4006866310d221943f7884b0c1e176c72688911e45003619a85fb01fa123419b804304721bec197800d099e06f438c86b71549003619a800d1e4600c479d822f08ca369a018ced104ca369c2308f2e801b0cd42fd80fd091a0cdc02182390df600042bc831d087e176c3078849109e1d5c0f18e4b1dea023c0f3803122fe368c2c9826100ce0034790824b1dc5078e19b8335008615e411c86fb0bf603f424680010bb6183c42688410cbe1a7c425843f063a078c77e820f00b1078e18e833504c616242e892130b2620d40f181e71dc102de1319292806300c405b420f887618f40f386fb0af2176c107917f109a21042db865e849b1bec2bc85dd125e21243d087b70c7a0a1a07ec32f066e03f419a823900020932137d36f044e46ca126c5fb0e32010c37d816d16c108ae17482f3174a0b7460140fd866a0cdc197823904560c740c7826f00861bec2fd8719049a0e9407e82b31e4e3ba41df8bef0a6a149c5498d2d17e50ace2678eed077e11245f7424d8df60aac1268c3084df08ac19b8335008608e437d85fb065e0c7477a826f0e323bf42478c3084df010c2678efc8457130411c8337066a010c197831d031e08ac15982ab195e3bbc13184a504dd0ace19a831d04563bfc19a831d1dea0994768829b9dee11846cf426fa33a149471191bd0ba508ae18e832f031e0cdc19a804304720004317826f1dce177462288490f4245043c98ee10456367c2328ef484df130437d85790c7a0aac331886510961834126ceed091e3ba20c7c5f7031e32d211cc22f0471092e21e880684730cd41978f15065e0cd46d084651e3611841328f16827f23e409f41a183421f62112c52b0ab6384c38b417382e6009a0fcc405090a1a820fbc0e70c7a0c1a086c10d00424b9a05cc0570171050624b814082fb1b540be41d7804a09ba03ec1d700f9000e24a800283e7015c2e141e990c60d320e0c11d03f1065e456845c830f03741264161804a244a0a1c387056500d601a818680070b04001400780c2001c90b861482831a4c24d406b8b1a00bc03540618c32065c06a81430042018400f80e31a961b740b0871480c3065c0b181970bb2050c21485ed27020a6c040808501aa1e8c133802103da0b4c0628219044a08e40d586e9028213cc25980611721065e30c92750816050c93a86dd0e29061648b88d51d220664786417781aa16e20a1c58b060501a603487390e6630e2034cbff0e62300a021cf2d00d23d3c021848f1e91010e79680431b62050c76f818502ee3b920c2c1431dbe3cb40218db108ca3d342c48205030a07a466284611e6e16942e785cb0b4a02648ab810307de0d7c8f841859de606147728f2d008636c416284611e6e0e6c0008b12830b050c76f80431b623cb40bbc4651e9a05ae2c48196828707c479680431b6201a423284611e9a3cdc2d28001028608cc12585d30b9e0704789414392da236c1d240438086038472a40439e9201a47a781851dbe0afc7968043005e3d342bd816f046607dc4b683050c5e07ca034c143005e16140b5809900d2331419681770392169c13484330be107262ad9156828705ac034814304d63cb47a6800108be3cdc918817309de1b1c1d284df0231050e0a18f4d1e5a019c42f414382863d320b5cf2d198a05ac010801f1b621fe40e4416b9e5a3314005802f1e9a4d6c8b8885e80d301a40c28db11e5a05ac13181c988ca3d320b5c069026f0cbc42980f3886a0e2a034c18503923c4c00080f30c3210cc03480211ae6230c1be40f3826e0b5c2c6825901e63b9404c800104ea05aa0e4c13724860724166413785ae331409b8e552486252c04c84b0826f0b5c7968487026d0b5e7a6818502850b3630c88a3010d0b2e059875c83e71e3429b8aac8287050c6d8418582de0084130802f030a3d34796845f1e6e38a4363418584ae098404c8001005e3d340c285bd1a9a468c6e041d585d62d420c2cf130002284418a8b7e82d7) (ReplayFast.packedGroup 6 0x264848003808200c4001846500b60cdc02a40038066003c03b80310df615e401c80af001208bc0068003065e0cdc19a837b09aa1fec10782ab032607e40728d0d012d00ce0078077006200e40048003006647f43dd884b0faa1e9437d8579000208e40c980e507fa402c2ee860905d60a0a019c039001e00241de83bf00e6402a018c039009a01dc0048003007a00c4045803323fa1efc3b08781105500ce01c8009001e010400683bd077e01cc232901c806301dc001800f008200cc00480e7001a1184018805300861edc8b791fd069e0efc02c83bd00e5016680a82111f7d010e26a80330eb609ea018c43b01ce079c39d87410eb621843dc8030807b003403b80030996000c03b80090072010c8fe87b7001a0cdc2b9800f007a0102021c00f001200341de83bf00e6403201ec04d0c7a00cc073875b10c2043c331819307f2039480691d9007900e60068039000608bc0048041001e01dc19b857300b2239c36b84cb0006003c0cc8077008200cc00480e703ce00340218137021e40341a7875f22a208448658fdd087e023c029874080b3239c0cc80e709aa0aa40218465119a454480e4039801e01dc37d800d066e15cc004822f00060cbc19a809d00c6016401c40638df6039c756806311d61fea04ec00f00ee003419b857300120104001809d016a119473c82ab09a63aaa05ac6fb03320b0401c81cf0ff6134c804409d801e01dc37d8009000602740cc82c104720ef48f4809d001e01dc37d8009000606643fd82c1008202d405b82550c5e094c56140b5801a0cdc2b9800f00ee1bec04e82c1016a000c00481990ff601040298243198e0b0c02d832f066a04fc0df40b5800601dc0078009033208e41de863d008200cc073832f066a1e743cd87610eae21043dc87d70216197c8b78401029e1a7c1a7842b077609540df88f91a3a022c05a40b7843e02ec7eb409d801e01dc00683370ae600240018041066a027426984d51d55027637d80330316119435b4077866e003403b822f013a0994089409d80ee003419b90df10ba010203bc909045e0cdc097804100ee119402d822703dd01de19b800d0ae6003c001800901ce43748868063891e0ac202ac2270455003e007832f066e08bc0318337065e003c11782650ad5003e0208003001208bc006832f066e0cd400780c700aa01dc02d809d004e098c36281e2813b0cbc001822f00120104007800d018e015403b80af063a0cd4132809d033623aa04ec0c7015e03cc84a40778c7a00cc07384d50926224407e813105521fa43f686f50f6e21048b791fd267610ec232807705aa07941e54055808208bc006832f21320154511400f865e0034007822f14460cbc006800f048a3a8a02ac46104ca4282007c909001218f40018041006608bc197800f0e862392007c32f00aa064c74b809d065e177402d8579045e003419b8335001d027674b80e51ff901562bc81510bba063c117800d065e0cdc19a805b1d2e0154007c00f2122025e8d383890139003e197822f004e425c004863d0006010401980e703ce10fc04b80b71f9e09540b99231001e424c2708817099a4d1205bc43f012e4aaa02ac0090c7a01040f3832f04c6162436280b72426164c2d28fcf211e10f413f8054831f15e4004863d0006010401981e7065e10ec26a874310561d6c3b084650f0a21a42c9933b0d3e02dc85741518af2002431e8003008200cc073832f06f6063c26a92410552107c24281511a06454469f418f80060104019800901ce063c087875b0f6e47f41de832f1d2e01cc7fe418f80060cbc19b833509a623720a8c5790c7a00cc07381e7087613543fd882b24820aa437a86eb0eb61d7c3b084650bfa1edc2a8886923fa1a2499d81510d5e166443787c30f9a294a020c19d065e063c1178e03066e38440018041001218f43a18e0a83c7174c04e418f833a000c00480e7045e003419b818f03c618f42bc86fb03ee010426a87fb055600e414281931b1a21a402687ef1b9e47646f041f79bba0aac2698e18831f0674001800901ce08bc006832f063a0cdc19a81e30af21bec0fb87fb031e3864079c1bd01e507de0c980e51b11078e70f8e39123e15ec158419d801208bc0068003065e0cdc71f8e0f1c3a078c6f2819d0ff61bf471b41e3866e00341178e3f0006387426a80090c7a0cbc70783bf008647f46cd87bf0f6e01343b0886110560a140c983f903ee4764717419d832606640728d9a831f1bec2bc8009045e0034001832f063a386426982ab1bba09140c783b703c5039602692fe80e70cdc0394039807206640c54073907609ba004c9090011015602a859d047e219a004c31d066e00240068003065e1c64072902f205a01cc81584d32052123c12540e5863a000c006822f066e0024072819d065e093448d8de8849b0934232903a849b0934244848f054e40d40c78feb000218bc2ee8c4510921e848a087931f82118c6a0424d88ca40da0cec32f001a0cdc38c831d0012000c126904b0df6067461884d5206d093618e833700120cbc00687190006134c37e824b986206760ce8503187506762de8c3881cb41248278ded0dfa06742bc80331636411481c8743091e0abc23086370a76039481f850d078108e63e991fc81770b042ed808f238e1d6405d422b84a607ba108c2552269083e8b587ed1082)))) (q (q (ReplayFast.packedGroup 6 0x840e7807f040a086c09f80bf0302038c03180c504ae04b41a282fd00022dbc5958a0b0e720dfc5698356803303540c180190436102406b81d48033102406a82d905123534314862b0e46060c1ef81370a7a002c00c82b683a30744215807e83a30f9406a821b03a204fc00980bf02c104fe2dd81d5027e1a3c00541d58b76144c0188137005907461f2842b0aee074436e891500c21c4a0e8c42b15ba0fcc48c41c7912600aa021c0d51a9a010c16c4163805210ac041410f80ce1b6c08740398e624c52014c029038e4c3c0008b488053008450d802905ba4bf4567838f175616fc39a92d5175e468c21a839308062e9c5c38b8f0a82188452340298d3e008450d8b9718221cd42de8039039e2f0c16a864110ee081442c8d4d02c6187c0148634839f035410c830d072a08546a682d90b7200bc2c482b68073008450d8aed00f6174c40a816f1bfe2fe40048e351b8600048c880af049200e41e241c986f6003c10c830d1a2216e20e3cc1305ba2eb2019c2330ba600ca04ec09d06850466595811916e20aec5a44003800608920e0c0030f5106ee00184b28357000c11d41a9800609da0cec0030971066e00181c88333000c150419780062b2a0c7c003044d062e00182808293000c0a4417580061032005c003001505ce001887082ab000c2d64153800607020a8c00311ed051e0018196827f000c0f441378006202a098c00303e904be0018296822b000c2f7411380060a32087c0030a3102f600180bc8217000c3a240fd800606aa07dc003107d03de00186e881e7000c192406f800601ba073c003028d036e0018824818f000c15c40bb8006195205cc003102502de00188fc816b000c3a5408980060222051c0031c25027e0018c5a813b000c327409780061912049c003078d023e0018cd68117000c68d4087800603da03cc0030ac101de00186b280e7000c8ab40698006210a033c0030e59018e00181d880bb000c355405b800601e202cc00300b2027c02d8271146e0ab40f68295043a19a202dc059013e07b421b8bdb196a0a5413981ff03fa0cf400c83d9038e09c202cc6bf02e1015e50985bd142101561f181bf0c0e036a028c00322a9010605c816e807b076c50c402b8042000402b80550132010401e8059035200040108a07164e016404c8041007a01445ae802b037e4b5c6a681db168a08141bf88030fbe1f1498d84fd16b10166000802100af281c04c8041007a2d7c5ae8d4d040a08643208b2680ab0ebc02040538cc2068c17e86590061010e2d582b7005e09aa015c02b00820e9c000802b00822d1421783af008500ae1f2800100a247341eb8b5d037e2d14015873907ee2d8436e87cb00850146028805300824b5c01e80210002006c0348b5d140e028c5a2802b164e081410d821d06fe006c5b0845b16aa188427e8b59089e03ec83a86f120e1014e02092d7007a086405140518042468c00d80690087010401e800116ba281c5af80a30b7a081410c8897164d0106447803d856a4bf40434039891e12aa019c23302de27dc01c8251006500e601c89f71ba608f4019403993ee093c019c00914ed00c61a58009068d00ae030820880532fe460a86011821007612c91b4801f003c45a8a250702286a007c8b714950016148837905a63472001c00f015e015c0288009001e000c2da8005040a108c2f880e104e1003e02d84250852108c0078cf326d205d4043400f803a003c00180050b6a0814211837b04d617c200ec00f0006001412080010b2e016c2ba8205084a074421484230052324c6648cff08ca317400e8c750f121e343c5891122821ec439f85f1013600c410b80330b8a0bec17c83e5037600aa019c0010b7a0752018c005084e108c1068b2505d62cc2014c00f0006001412085b5040a0b1400e826b2312325c6668067054a0174695401d8002000c2148b1d2312000421489110b7a2c7a007c001000616d400284270852108c004918900ea026c0078cff058a2c745888b0d0b7a18cc0998b1f1f62101c1958032801f108c214809b00420004002842700621d740ab840716220cac1628cfc8007000c0078d45003a02bc02b83fb00a2345400480311a4d003e0028205084a1cac0148d53008200e41fd8001007a003c00e4041884a1cac00282050052354c00181d10852108c686800118aa0b146998b11161e0efc1f48d210a8606fa014c425085200a4057805726a20fec0288001007b00240198cfd006233fa019c005084a10a462a82c51aaa344a014c02900b600746c04029800a081421180a2800700a4001803300a200e6057801c8067000c00e8003001200a41f2805b015e4dbc19e83fb197a00cc6598031196100ce2118429013600cc0aa803118ed00ce21184290136000400284271a6e33fc63c84d5058a054c0418b0d162211042818b1e8063108c214809b00020014213835102ae2c92014c00300ae007601791888007000c19f8003003a0cec66e401d800600040028205084e108c0f8833104d634cc20383848007007402d80050006337404987910fde00a46c284451af100a60018005040a108c2f8833304d5000e660800100b6109c21180031a660cf46c2840709aa1d7428283f4803b0004002842708520fec6528d2100ae4dbc0288d0d058a2c341a880031a65003e02b8050801b00a400e81150ee1) (q (ReplayFast.packedGroup 6 0xd413e8d830fbe1f8c3ed87c50ef21f3498d835d24ee28340e28a03034e14dc2988a0b046a283a02cc50300b101ee03d92c700a101a603d86b906f1016600280991a9a086c06a86a70d62016403484fd02a501a600280d500b202646a6821b23b60084358863100d207cc29e80e280b300ac00283af000a02648ed812100e2454444980e100b101c6161800f0132035427e80948087001404c8d4d043a086c8ed80d50d4e048416180011662010c59980892322116c0f9802b00e22cd430086d70a0613f405a800f012b01741d240718112001404c86a70002010c5998021232200ac06a91db1a9a086c0f98a010586006c038850302c502260008099000a1a9c0108d4d02d2010c599809506f6476c06a86b109fa06ac29e813700d20d241a18c21011102560008099000a1a9c8ed8043166602540b5c12102d502ae406802a812b0ebc002404385ba000404c80050d4e2cc439a80211402476c06a8d4d02421ac41198b2526f6077c021807502d200bc04280c5012a18bc07091631ef63a4c5968ba90f221d5c101907b23d202ac14c814500c5010e04c80050d4e00040108a01164a077c9bd8b3123b6048435880430fca1f7c43987870cb2002c0b5c02b22a2203204ac0011662008401780c50b7a422a021c0050132353410d91db01aa1a9c000804316660254216800501c607cc1d7801e812b0f940008099000a1a9c6a6821b01aa0484080817d037e038c32b817f0371010e2168001013200143538b310e7200845008d4d0436035409085bd02d605f40df8043165a0254594417d87ca008450083f702122cd428e8b2a82d7000404c80050d4e2cc42de8021140210b439c81df1a9a086c8ed80d5058607ec5968043037e464427b81f30056058e44c800e824b1cdc39a8b4e8153026c092886f10ee1f0c42c80a925f1049604d83870b6a1b32054c2050d3e05ac0548205005e00140b1833d04d102a60178125015222343c1416b805e081404d8387069e16d432c8021000a00040df86ad10f21db401e810102c609a419e81fd09ee030c0c2416386660ce400486770cfa00bc002816b02c6046a0b5c65901360e1c2da86ad0cba05aa0b1c163018202fc0dc920b035d05ae04d8005000206fc015816b05f2360c4fe811682d700045a98b4f16221804164863482cf4be43e1886f0c82068c5a74163853a0204280413d874e0012095c911107a1a7208dc5870b9503b6385806681a7161408280d28187030c2cf80da816f1a4c05e811a80ef01dc69c8667108901b600285a71aca05ac07686111106169c05b8d391aca05ac076806d0c22074c1a4834d026e0e4205bc5a71aca05ac30880ed03a607ac04c807b110602da076c00504be03b4036861103a607ac071804b00e600ac457802c8223215c8d8880c81d30eac2e540d380a2022e04585ca81971e5c58f40b782a20d22058c34d006204dc1b18318810f03a41b9407b82060142019c377062d007e00f8e471e1a3c14248802a803f3c14786801f0056120c0658f08803f3c3478280871e210016002930f003e00cc16e8004806701ec010874c803f001498180050162468c0a7801f00660264095816700ce0e4c21a8191045102c60008ac501a62b1c05b8abd0cb600148d1807b15761884562837b022202c205bc001016e27c403d8ac50e6a00148d1837b1576170404a879881a74b54002407b80f60004561407b800a000403d9303037d02de3bd800480f7064c002930f0002008400f8a11234602dc071919101a6174c2e080330056059c03d822d00fa4d6c58340b7800a10d48d18193261e00cc9698393016d001609e816304260b0c2f8838b05a2008400f80990002140c27e800f00ba0b3c0158187074a342444c86b5011206fc3e7800507a206e20b1c021000228144f882f3142104f60008021003e04f41c585f10ba630f42e09151005607e436b413d80c20e2a05bc0b7027a08a20b0cb4b03422d1a092d285004a195c0de812502c1048603091da803302fc39e84f90031046622787f308cd04561b5826a80cb09ac1398065114d03d6452837481b3215c01540d78b0e169467340a98b0e2f4203bc0a90e1e01dc01285fe815321f456480a880ef06643858076815317fc2c393910a5617a403b4087891e00aa039c5850c324d6c082819a80df16149c0935b020a17a4039402995b60294054806e80331da41a6400f8052003c0008b6f05e62af2007c0290242058c007809923b610ac03f80010042282c1028b6f04322cac3208b71043a006433440438262038a00cc5f50111003e0b180290242003c010808701ae010c000801880870dec952821900c2454402180e51125035e0108a3f06fe073c5e6408783a2003c2158021000201fc5b781bf04fa2d8c10282191006046459587df103a496c27e8b6a80332cac1bf8a0a801f006406a80d7001e178c66f81b704460cec021400f8436086406b801903a203542158021001e038c0058115027a06cc0988657036203d406c80870a42006c1a4801d02ba07243a891db04ea00040ea8b3d16da24cc0be41d5800200ac5b9852d16d9003e10c820501ae074406a8021018a1a3c12b80e1001e14f403481370691003e06a80630042167c0078061229e1c9c07d8618801f10ac01081d509fa003a0eacd7f1656282c15e84fd16e1035e0e880d50856) (ReplayFast.packedGroup 6 0x227c000802b0026005c3008044808735942d385a3005e1afc2e9826906560dcc1a08587011e473403b85a101d2008400d851d2342022c5da809300860b82049d1cd003f034400f408f8d7e0ccc19e8587005e2f7203cc64b0d2d00962778236800f001c2c58619027a155c2a9800500c2002c12d8fcd004a03ec198812b09d613dc02cc3a5010500960128005000e162c0058081010a018430c81d7075e16342ab855322e227ac010801b083a037c2858059037602c427a4025800e162c30c9225000a002c1ca83af00c2096c7e680210b0a13dc07081730002004c371802b0b7a04ea003c009011e186403c8321000e041430b802526b6067c002807702420084033801b072a19f409184f309d6315c01f80931ae602e41364093867204f400d88b1005600040df807f1132026a047c5d700f3185c051833326b61e8c002813d0042002c0628331025613dc27583a500fd01c6229841680af00f40fc40558002000c8d1814101f2026c04b817a80a7005c32d8034807b18bc01e404fa1be0384764802b0922443a020c30900a900fe52680e6805b1c8401684ef012500b6020935b0e42010401680d309ee0084002815d01c200ac024877d11ea17ac4688adb233600fc07b809506da1524295858d1721010633e8a28805b19f427b8a29011200b401ec001002500b60168021007a0004065403d8e4e0482016c2eb005a00040b0809a805b00045a84013807a00141ca91a30042004c0208b7f169e28441c684f716ea1a1409a8125005a03c403c8721022e1c242a5402d807a00141ca91a30042004c0208b7f169e28441c68b75026a049403c80f107ca1f4408b401396de00f4002839523462d3c0208b7f125228441c6804f037e35f40848b81003e18c446b80130fba03d4016829f0d0603bc0728b74809f01045bf803d000a0e548d18b4f071a077c00d8b810cb6013c6758b3f00e21b44382853316b9013e0208b7f00362e0432d803d000a0e548d18b4f071a077c04c87210d922d74299870500e21ef48c98b750e362dea020c03d000a026449492d70a120e8c3498b4f1422310c95381df163a13f45ba81350a062dbc5b280cf0c4e113c5ae844907862ec408c8075101216d440e866504e2138c33a822109461b7c5bd403d800a00f41d78041003606fc0548435169e077401e837b166200145bf8737011e1b741d68a1102661f445b78801021237e40a186590eca1db410287130f8621e4330805305fa013c02b83dc811f010400d80a9086a2d3c2a5808e815300f400290a507ca023e01e8b31000a0ebc1d6800911522dfa020c03d166200140548b4f075e0eb40048b7f14221c0c0478005007a0eb450883af16fe00240548b4f1662010403882f8808347ac0208ea8811f023c054c13d0079023e598803d011e28440028b4f022e0ebc00482f916fd023e1d68004807b468c04d80a9037e468c5a78b311252053c1bf808f16de042400f803d1afa18c446b80130fba22943b38b81005a1dcc077915b0a8e2dec2a581a4811f347c001808f16390396272915b18b102a659880a916fe1a1c0108a110266468c5a7837f03be006c5c080f109ee2dbc2a2865b0202039413c40f180362e040108a110e662dd42858079024e039675480708153000c58e84fd16ea023e57a8b6480f3077c21887df103a3f445b240718856152c59f801b07d62e02021c01b086a224c010871d02da000c0684041824e010c08e850b0d8606cc01280bf0082002c0024043836600940d68079017e023c2dd40158d8a1d3c00a86c50a2a0c2c76880991a9a288200ac001002a006c0df86c50ba63b441d3800b067235942d18099021e00ac0b6851d00e1005600080150d8a2dfc69c85150ba63b4404c82db074e002c02180a91eb9005600086c51a7214542e98ed101320b6c00a83a70016010c054839509ad005621a8034801b0054006407b839a01ea06ac113023d026e001809a816b057c0da40a5829a019a04bc00302ad0256052819c80f706040d7407983a60522038c003038501660aa805c8073180401c40578bda2824149404f8132004c38380f10f69004e0948012808f1a4c2e48078802f000409c40138026001402383390015004e023804f000a09cc04c804b002e00540098d73005601cc0e381470f59010e35f8c84806b00045bf8b51006a1d52001c0350036035404c8021000a000c2818043010a06ec33980708087006c6a6821d23b61ac402b80430015015e8ed919101ca3424358807b04e5000e01a802b000a022404c86a702420084000875d000611a402b800b0221015e01a809923b60014090800308d20c0401086a7011200043ae802b1a9a031407089888007008404c80050d4e0224000875d006a476c0908057012e353410e811b04360484358845b02ba0ccc33d88510005010e0978670806b0b740008005012a02d40058659006a010c04c8d4d040a059c12e8059043a086c090845b0056285c36b40b580b2000401a8099000a1a9c5e0816b23b5025604c812123b6015e0709151038d00d602c80991a9a001435381210042000401a802f018a015c16e875d21160434015403585ba00d2044c13d234500d602c800100424644057804314261a1c508809923b609d40028d4d0436081406a86a70d621d7401a8131141a4c6c3e1886f08dd00d65028a15037e))) (q (ReplayFast.packedGroup 6 0x574002c00506164e04000800d01c6357c0e34005800a00ac2e385c901320004037818900a1001e0038001038e000c00680050016002427b83370d8600541198007000200848a88011004a072c053810f01e5004654d82a312590026006800500160054003800100120654151802a8013000400381c68003001406e800d0012005c04c8011000235348ed801d0b4e086c0f980130616046c3ca40139aea01a2008c017001a00246ba80728003004c27b8009001a0004134804d1aea005c68880110b96004c00c80db039a29341858507234e318c04c80dd0112008438e802302e2007c1918649074a00ac2bb820680472ecc085801500b1007e04c808902e200c4038809f00b1006600680bf00f6051405d4013802e002400680011a22004418591a718c609a40268d750112008400980db01860734043832b0646022438c8041040e00aa009c30b234e008405f86cf113e02aa008c009001a0004134804d002e02646ba80dd004213f40c6801109f20c8c05d89870b3e140c02e80128023005c06e8009001a000413484fd031a013404c8d750042004406180bf0a06017400a813f0f060734009c829005601544064011802e171c004800d04d2344404c8d7501ba02245d089870d26031c19583290a060162000c017013200340048d75011200742d380010022012c0608231002617240238c4302061b7c01f84171509004e00b85a700020044118804b003a046c36580170b4e046c000801104620304025801d0132002406e808900be11a4441840b007d000600b85a70112007c2e4801925a6036c118812d029601b400080210026032c1758b511696041c5a34019803e005c2c385a7003a002406e8018803f005c2d3801d013200340048d7501ba02245ee801f017e1cf43b484f90da605fc0c180330139007e2d380af0042293496980db014a156c08186df0002004c0df827d00860bac5908b0f00722c4a00bc009001a09cc1388c3d00060374026880503fe00ac02b86d704ce4d6c30b92d301b6028c1b78230801300340058015001209b461e800701120ccc000801300561b5c01e860103f2005c050847c802f000c00b400d82de008c96b809b01be00dc00f802f075e1d448a78085004200ac01a8169001a03fc281807f03762262006c02102de008c00f802f075e1d44332854901020384347800d01ed00d60b7802301be00dc00f802f075e1d448a7808106b209aa006c00d0149008e0b78081010a038406f802f00760004015801300921524022861925aa00d42de813b0bd60c6c01180f6808b00ec01580492346000400980e1005e00d42de8922806b000402280348093000c0008037003e05bc017807500420dec003818f027a031441e809b0092006c0df827d009e01160228b50809f000400981250b7a40747f383b510b5012604d801f009e00040098003006e05bc11980e1005e00d400b80530b7a020c7628fb7203a3f9c27b808d058a05ec58c86a902f101160098037122a1d52021cb11168a2d345a3839d166d00ee2fd80e1005e00ac01e8922806f03848a88061038d007e070801f000e0ccc01b91a1038e2ed438b403782de021400f833901c20204199820b000e00041d7813d0076010a00fc16f0102021407080df0042016c01b803b003e0cfc28081ba803f011401b805b00762f6c0b7801f00920b7464882928093012402d80370076011400080428093007c022803700b600ec5ed80e125a202d200fc05b006e00ec022816f005e1524040808501c2007c3b880e1108e468c021c021008619aa00fc045006e016c01d816f0102021407080df02d2163c19e807905b210d4000820b003d00de02d804502de021406f8021003619f4336867b13d6228c0dd803700ca2454285916d00910196022805b0cda19ec4f5816f1146038400d808501be008433e81bb006e01940b481770ede071a032c01b004219f40dd8343081647a40e34037803605bc01785490102021407080df00420c9c195813704d6000429e81bf006e065c1b4875d030900de0eb81c1044206a401b405b82de020404280df005e018430c89eb0e1e075c076805b065604540a8405b8c32006c0b7808501be008433e81bb00c22454451858b008a00bc2a480e1172205a405680498002007a022c6730c3219dc001930f010619cc00b8001002635dc015403b807610d433b802b0087038401789230002010c009403b82de020404280e1005e0ccc19f85490ee205bc01783330a9219fc3378021067a032402282210a560c9c8d1803a808b0ccc33b80e1005e00848d180d905c21ddc49180438b7a00d201dc16f005e15240408085082e129c10086e501ee0a2c147855900c900a602488570bd6357c0718857009200bc000802900863a2c01790670efa2b6c2f5816f01021524042831b01ee08cc06f804500b601ac36d8517103e2b249b6906320d616347ba826b007630b423f81a90f120d3c81187b701d501ae017816f0a9200840ba80670b3e16541b7806a80b71c8c04880cd1136140c02d40458efa01840108121254a1c8c43f84ed1135008e56d80230efa008430c87a3013223d436d805b021e02940164043808612440f040438de641c200fc0210eba007a00ac043011e0052021c6bf0ba6023c8e680771aca16842c380e9005e00842d385a301ae09a419583730086) (q (ReplayFast.packedGroup 3 0xac001800101120034010800f0c3224ac00d802900260bb4008869b0015004600886188027186427b801b26b600841bb84ef09d2056445e80bd0749003e004802b000a000c000800d0546224c27884ef014e01f406a8062801300ac0028001001a0024151819511250026004802b000a001c001800101120034010861926b624ac00d8457001e142c0168011817a043c03380fd118e04ec36e8a91004d003e000800d000a4d6c22b82ed000e186400d800312561e8c1638009005602240108503016e062c332824702ca238c00788390166056a005c2cb06e100260158007000200240ca845726b62622004c00d000e) (ReplayFast.packedGroup 0 0x1c002800909fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38178 : (runProg 6 (evenMask 217) (s38178,get4 s38178 0) p38178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h86 h88 h90 h98 h100 h102 h104 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u72 Z2065 72) 104) 112)
  have u120 := (R u112 (R u104 (R u72 Z2076 72) 104) 112)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z7441,(R u1 Z3 1)⟩,⟨(R u90 Z910 90),(R Z4939 u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1526 u26 26),(R Z5723 u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2767,Z6827,Z2767,Z2767⟩⟩,⟨⟨(R u72 Z173 72),Z3873,Z7675,(R u72 Z173 72)⟩,⟨Z1044,Z5120,Z1044,Z1044⟩,⟨(R Z1922 u102 102),Z5998,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3012,Z6944,Z3012,Z3012⟩⟩,⟨⟨Z459,Z4236,(R Z7837 u110 110),Z459⟩,⟨Z1248,Z5296,Z1248,Z1248⟩,⟨(R u108 Z2278 108),Z6306,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3198,Z7106,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1401,(R (R Z5416 u86 86) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2550 49),Z6702,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,(R Z7238 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7488,(R u65 Z27 65)⟩,⟨Z952,Z4980,Z952,Z952⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5745,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),Z6848,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4056,Z7703,(R u65 Z227 65)⟩,⟨(R u24 Z1080 24),Z5146,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨Z3073,Z6989,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z501 90),(R Z4288 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1318 90),(R Z5326 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6438,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3253 127),(R Z7128 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R (R Z4592 u102 102) u103 103),Z692,Z692⟩,⟨Z1428,Z5463,Z1428,Z1428⟩,⟨(R u113 Z2621 113),Z6737,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7262,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7604,(R u1 Z44 1)⟩,⟨(R u24 Z977 24),(R (R Z5026 u102 102) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5835 u103 103) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2930 49),Z6884,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4112 u120 120),(R Z7738 u98 98),(R u72 Z284 72)⟩,⟨Z1096,(R Z5203 u86 86),Z1096,Z1096⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨Z3112,(R Z7031 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z545 79),Z4328,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1334 90),(R Z5361 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6510,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z7159 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R Z4663 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1454,(R Z5600 u103 103),Z1454,Z1454⟩,⟨(R u36 Z2666 36),(R Z6760 u110 110),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3561,(R Z7322 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7644 u98 98),(R u65 Z115 65)⟩,⟨Z1010,(R Z5075 u86 86),Z1010,Z1010⟩,⟨(R u36 Z1822 36),Z5907,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2989 u26 26),Z6908,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4172,Z7770,(R u104 (R u72 Z392 72) 104)⟩,⟨(R u24 Z1183 24),Z5247,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z7055,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4428,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1369,(R (R Z5389 u86 86) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2532 113),Z6590,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1497,(R Z5651 u120 120),Z1497,Z1497⟩,⟨(R u49 Z2717 49),Z6785,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,Z7368,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R (R Z7449 u98 98) u110 110),(R u1 Z8 1)⟩,⟨Z925,(R (R Z4944 u86 86) u103 103),Z925,Z925⟩,⟨(R u90 Z1532 90),(R (R Z5729 u103 103) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2775,Z6833,Z2775,Z2775⟩⟩,⟨⟨(R Z191 u100 100),Z3878,(R Z7684 u110 110),(R Z191 u100 100)⟩,⟨Z1063,(R Z5129 u102 102),Z1063,Z1063⟩,⟨Z1932,Z6022,Z1932,Z1932⟩,⟨(R u63 Z3036 63),Z6971,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z472,Z4252,Z7841,Z472⟩,⟨(R u90 Z1262 90),(R Z5310 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6326,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3203,Z7110,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),Z4527,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1411,(R Z5440 u120 120),Z1411,Z1411⟩,⟨(R u113 Z2571 113),Z6713,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,(R Z7244 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7578 u98 98),(R u65 Z31 65)⟩,⟨Z964,Z4989,Z964,Z964⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5752,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2847 127),Z6855,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4062,Z7710,(R u65 Z238 65)⟩,⟨Z1084,Z5176,Z1084,Z1084⟩,⟨Z2107,Z6098,Z2107,Z2107⟩,⟨Z3093,(R Z6993 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4302 u86 86) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1322 90),(R (R Z5344 u86 86) u103 103),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2354,(R Z6454 u98 98),Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R Z7134 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R (R Z4612 u102 102) u120 120),Z696,Z696⟩,⟨(R u90 Z1432 90),(R (R Z5485 u103 103) u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2632 113),Z6742,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,Z7269,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7627 u110 110),(R u65 Z64 65)⟩,⟨(R u24 Z983 24),(R Z5039 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u36 Z1723 36),(R Z5851 u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2946 113),Z6890,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4126 u86 86),(R Z7745 u98 98),(R u15 Z315 15)⟩,⟨(R u24 Z1136 24),Z5210,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2144,Z6174,Z2144,Z2144⟩,⟨Z3124,Z7036,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4342,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1338 90),(R Z5366 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2512 49),Z6530,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3328,(R Z7169 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z735 15),Z4676,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1470,Z5606,Z1470,Z1470⟩,⟨Z2688,Z6767,Z2688,Z2688⟩,⟨Z3579,Z7340,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7650 u98 98),(R u65 Z126 65)⟩,⟨(R Z1017 u88 88),(R (R Z5080 u86 86) u103 103),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5954,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u90 Z2995 90),Z6916,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4190 u86 86),(R Z7783 u110 110),(R u1 Z415 1)⟩,⟨(R u24 Z1189 24),(R Z5259 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2217 108),Z6242,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3177,(R Z7072 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z605,Z4452,Z605,Z605⟩,⟨Z1381,(R (R Z5396 u86 86) u103 103),Z1381,Z1381⟩,⟨(R u113 Z2536 113),Z6606,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7199,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4910,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1503,(R Z5660 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2731 113),(R Z6808 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,Z7396,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z7453,(R u65 Z19 65)⟩,⟨Z938,(R (R Z4949 u86 86) u120 120),Z938,Z938⟩,⟨(R u90 Z1539 90),(R Z5735 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2779,Z6838,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R Z7689 u98 98),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),Z5136,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1942,Z6038,Z1942,Z1942⟩,⟨(R u127 Z3050 127),(R Z6978 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R Z4266 u86 86),Z7852,Z486⟩,⟨(R u90 Z1268 90),(R Z5316 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2303,Z6346,Z2303,Z2303⟩,⟨(R (R Z3224 u110 110) u128 128),Z7116,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z669,(R Z4541 u120 120),Z669,Z669⟩,⟨(R Z1415 u26 26),(R Z5451 u120 120),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2593 u98 98),Z6720,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3495,(R Z7248 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7587,(R u1 Z36 1)⟩,⟨Z969,(R Z5003 u102 102),Z969,Z969⟩,⟨Z1629,(R Z5801 u102 102),Z1629,Z1629⟩,⟨(R u24 Z2874 24),(R Z6870 u110 110),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z256,(R Z4086 u102 102),(R Z7728 u110 110),Z256⟩,⟨(R u24 Z1088 24),(R Z5193 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2115,Z6118,Z2115,Z2115⟩,⟨(R Z3097 u44 44),(R Z7000 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4306 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1326 90),(R (R Z5349 u86 86) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2358,(R Z6478 u110 110),Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z7139,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,(R Z4628 u103 103),Z705,Z705⟩,⟨(R u90 Z1436 90),(R Z5496 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2636 113),Z6747,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R Z7287 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7631,Z88⟩,⟨(R u24 Z988 24),(R Z5054 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u36 Z1771 36),(R Z5867 u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2955 113),Z6898,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4140,(R Z7757 u98 98),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨Z2154,Z6190,Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z7041,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z567,Z4348,Z567,Z567⟩,⟨Z1343,(R Z5371 u86 86),Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R (R Z6554 u98 98) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3366,Z7176,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z749 79),Z4688,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1482,(R (R Z5622 u102 102) u120 120),Z1482,Z1482⟩,⟨(R Z2697 u100 100),(R Z6775 u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3595,Z7345,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7656 u110 110),(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),(R (R Z5085 u86 86) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1874,Z5963,Z1874,Z1874⟩,⟨Z3002,Z6930,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R Z7793 u110 110),(R u65 Z440 65)⟩,⟨(R u24 Z1197 24),Z5263,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 Z2224 108),Z6262,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3185,Z7080,Z3185,Z3185⟩⟩,⟨⟨(R Z612 u80 80),Z4472,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1388,(R Z5401 u86 86),Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R Z6658 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,Z7226,Z3451,Z3451⟩⟩,⟨⟨Z864,(R Z4921 u86 86),Z864,Z864⟩,⟨Z1510,Z5691,Z1510,Z1510⟩,⟨(R u113 Z2739 113),Z6817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R Z7424 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7466,(R u65 Z23 65)⟩,⟨Z948,Z4955,Z948,Z948⟩,⟨Z1553,(R Z5740 u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z6844 u98 98) u110 110),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z218,Z3886,(R Z7695 u98 98),Z218⟩,⟨Z1075,Z5141,Z1075,Z1075⟩,⟨(R Z1950 u40 40),Z6058,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3062 127),Z6983,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4280 u86 86) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1287,(R Z5321 u86 86),Z1287,Z1287⟩,⟨Z2340,Z6414,Z2340,Z2340⟩,⟨(R (R Z3229 u110 110) u128 128),(R Z7124 u110 110),(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨Z688,Z4548,Z688,Z688⟩,⟨(R u90 Z1424 90),Z5458,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2607 49),Z6728,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3501,(R Z7254 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R Z7594 u98 98),(R u1 Z40 1)⟩,⟨Z973,(R Z5009 u120 120),Z973,Z973⟩,⟨Z1659,(R (R Z5815 u102 102) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2917 49),(R Z6880 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z271 u8 8),Z4098,Z7732,(R Z271 u8 8)⟩,⟨(R u24 Z1092 24),(R (R Z5199 u86 86) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2131,Z6134,Z2131,Z2131⟩,⟨(R u108 Z3105 108),Z7008,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4320,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1330 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2368,(R Z6494 u98 98),Z2368,Z2368⟩,⟨(R u63 Z3273 63),(R Z7148 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4648 u103 103),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1440,Z5591,Z1440,Z1440⟩,⟨(R u36 Z2657 36),Z6752,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3555,Z7291,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R Z7639 u110 110),(R u1 Z101 1)⟩,⟨Z1000,Z5062,Z1000,Z1000⟩,⟨(R (R Z1813 u100 100) u103 103),Z5887,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2965,Z6902,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z4156 u102 102),(R (R Z7765 u98 98) u110 110),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z5236,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2166 108),Z6210,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3152 127),(R Z7049 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4362,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1363,(R (R Z5384 u86 86) u102 102),Z1363,Z1363⟩,⟨(R u113 Z2528 113),Z6570,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7185,Z3380,Z3380⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4708,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1493,Z5636,Z1493,Z1493⟩,⟨(R u49 Z2705 49),Z6781,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R (R Z7358 u98 98) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3863,(R Z7663 u110 110),(R u36 Z156 36)⟩,⟨Z1031,Z5091,Z1031,Z1031⟩,⟨Z1896,Z5982,Z1896,Z1896⟩,⟨Z3008,(R Z6936 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z449 65),(R Z4220 u102 102),(R Z7812 u110 110),(R u65 Z449 65)⟩,⟨(R u24 (R Z1207 u8 8) 24),(R (R Z5282 u102 102) u120 120),(R u24 (R Z1207 u8 8) 24),(R u24 (R Z1207 u8 8) 24)⟩,⟨(R u108 Z2271 108),Z6286,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3194,Z7099,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1393,(R Z5407 u86 86),Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R Z6690 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,Z7230,Z3456,Z3456⟩⟩,⟨⟨(R Z888 u26 26),Z4930,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1520,(R Z5718 u102 102),Z1520,Z1520⟩,⟨Z2750,Z6821,Z2750,Z2750⟩,⟨Z3658,Z7431,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,Z7442,(R u1 Z4 1)⟩,⟨(R Z913 u86 86),(R Z4940 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u90 Z1527 90),(R Z5724 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2768,(R Z6829 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z178 72),Z3874,Z7677,(R u72 Z178 72)⟩,⟨Z1045,(R Z5124 u120 120),Z1045,Z1045⟩,⟨Z1929,Z6006,Z1929,Z1929⟩,⟨Z3018,(R Z6961 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z460,(R Z4242 u120 120),(R Z7838 u110 110),Z460⟩,⟨(R Z1256 u26 26),Z5297,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6307,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3199,Z7107,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4518 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1402,(R Z5417 u86 86),Z1402,Z1402⟩,⟨(R u49 Z2551 49),Z6703,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,Z7239,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7568 u98 98),(R u65 Z28 65)⟩,⟨Z953,(R Z4982 u102 102),Z953,Z953⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5746,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),(R Z6852 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4058 u86 86),Z7704,(R u65 Z232 65)⟩,⟨Z1081,Z5147,Z1081,Z1081⟩,⟨Z2084,(R Z6086 u110 110),Z2084,Z2084⟩,⟨Z3075,Z6990,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z502 90),(R Z4292 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1319 90),(R Z5340 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6442,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3254 127),(R Z7129 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z4596 u102 102),Z693,Z693⟩,⟨Z1429,(R (R Z5478 u102 102) u120 120),Z1429,Z1429⟩,⟨(R u113 Z2622 113),(R Z6738 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,Z7263,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7611,(R u1 Z45 1)⟩,⟨Z980,(R Z5027 u102 102),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5836 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2932 49),Z6886,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4116,(R Z7739 u98 98),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R (R Z5205 u86 86) u120 120),Z1129,Z1129⟩,⟨Z2141,Z6162,Z2141,Z2141⟩,⟨(R u108 Z3113 108),(R Z7032 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4334 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1335 90),(R Z5362 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2509 49),(R Z6518 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R Z4664 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1464,Z5601,Z1464,Z1464⟩,⟨(R u36 Z2667 36),Z6761,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3572,Z7331,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R Z7646 u98 98),(R u65 Z116 65)⟩,⟨Z1011,(R Z5076 u86 86),Z1011,Z1011⟩,⟨(R u36 Z1828 36),(R Z5915 u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2990 u26 26),(R Z6913 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4180 u120 120),(R Z7772 u110 110),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u24 Z1184 24),Z5251,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2211 u44 44),Z6227,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7058 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z599,(R Z4436 u102 102),Z599,Z599⟩,⟨Z1370,(R (R Z5390 u86 86) u103 103),Z1370,Z1370⟩,⟨(R u113 Z2533 113),Z6593,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7192 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4732,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1499,(R Z5654 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2718 49),Z6790,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3618,Z7369,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z7450 u98 98),(R u1 Z9 1)⟩,⟨Z926,(R Z4945 u86 86),Z926,Z926⟩,⟨(R u90 Z1533 90),(R Z5730 u103 103),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2776,(R Z6835 u110 110),Z2776,Z2776⟩⟩,⟨⟨Z194,Z3879,Z7685,Z194⟩,⟨Z1064,(R Z5130 u103 103),Z1064,Z1064⟩,⟨Z1933,Z6026,Z1933,Z1933⟩,⟨(R u63 Z3037 63),(R Z6972 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4254 u86 86),(R Z7849 u110 110),(R Z480 u26 26)⟩,⟨(R u90 Z1264 90),(R Z5311 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6334 u110 110),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3208,Z7112,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),Z4528,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨(R u113 Z2572 113),Z6714,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7245,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7584 u110 110),(R u65 Z32 65)⟩,⟨Z965,Z4991,Z965,Z965⟩,⟨Z1606,(R (R (R Z5793 u102 102) u103 103) u120 120),Z1606,Z1606⟩,⟨(R u127 Z2850 127),(R Z6859 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4072,Z7720,(R u65 Z239 65)⟩,⟨Z1085,Z5177,Z1085,Z1085⟩,⟨Z2108,Z6102,Z2108,Z2108⟩,⟨(R Z3094 u44 44),(R (R Z6997 u98 98) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z507,(R (R Z4303 u86 86) u120 120),Z507,Z507⟩,⟨(R u90 Z1323 90),(R Z5345 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2355,Z6458,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7135 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,(R Z4616 u102 102),Z697,Z697⟩,⟨(R u90 Z1433 90),(R Z5491 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2633 113),(R Z6744 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,Z7270,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7628 u110 110),(R u65 Z66 65)⟩,⟨Z984,Z5040,Z984,Z984⟩,⟨Z1737,(R Z5860 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2947 113),(R Z6891 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4128 u86 86),(R Z7746 u98 98),(R u15 Z317 15)⟩,⟨Z1141,Z5211,Z1141,Z1141⟩,⟨Z2145,Z6182,Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z7037,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4343,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1339 90),(R Z5367 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2514 49),(R Z6534 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3340,Z7170,Z3340,Z3340⟩⟩,⟨⟨(R u15 Z741 15),(R Z4681 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1471,Z5607,Z1471,Z1471⟩,⟨(R (R Z2694 u100 100) u120 120),Z6768,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3586,Z7341,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R Z7651 u98 98),(R u65 Z127 65)⟩,⟨(R Z1018 u88 88),(R Z5081 u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5958,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2997,Z6921,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z426 1),(R Z4192 u86 86),Z7784,(R u1 Z426 1)⟩,⟨(R u24 Z1191 24),(R Z5260 u103 103),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 Z2218 108),Z6246,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3182,Z7074,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z606 108),(R Z4460 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1382,(R Z5397 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R Z6614 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,Z7200,Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4918 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨(R u113 Z2732 113),(R Z6814 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,(R Z7413 u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7458,(R u65 Z20 65)⟩,⟨Z939,(R Z4950 u86 86),Z939,Z939⟩,⟨Z1542,Z5736,Z1542,Z1542⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6839 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3883,(R Z7691 u98 98),(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),Z5137,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1943,Z6042,Z1943,Z1943⟩,⟨(R u127 Z3051 127),Z6979,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4270 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1273,(R (R Z5318 u86 86) u102 102),Z1273,Z1273⟩,⟨Z2318,Z6402,Z2318,Z2318⟩,⟨(R Z3225 u128 128),Z7117,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z671,(R Z4542 u120 120),Z671,Z671⟩,⟨(R u90 Z1421 90),(R Z5455 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2594,(R Z6721 u98 98),Z2594,Z2594⟩,⟨Z3496,(R Z7249 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7588 u98 98),(R u1 Z37 1)⟩,⟨Z970,(R Z5004 u103 103),Z970,Z970⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5804 u102 102) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u24 Z2877 24),Z6873,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z267,(R Z4088 u102 102),(R Z7729 u110 110),Z267⟩,⟨(R u24 Z1089 24),(R Z5195 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2121,Z6122,Z2121,Z2121⟩,⟨Z3099,Z7001,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),(R Z4308 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1327 90),(R Z5350 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2365,Z6482,Z2365,Z2365⟩,⟨(R u63 Z3268 63),(R Z7141 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R Z4632 u103 103),Z714,Z714⟩,⟨Z1437,(R Z5506 u120 120),Z1437,Z1437⟩,⟨Z2645,Z6748,Z2645,Z2645⟩,⟨Z3550,(R Z7288 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7632,(R u1 Z91 1)⟩,⟨(R u24 Z989 24),(R Z5055 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u36 Z1772 36),(R Z5872 u120 120),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2956 113),Z6899,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4142,(R Z7758 u98 98),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1168,(R Z5219 u120 120),Z1168,Z1168⟩,⟨Z2155,(R Z6194 u98 98),Z2155,Z2155⟩,⟨(R u63 Z3138 63),(R Z7043 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z576,Z4352,Z576,Z576⟩,⟨Z1355,(R Z5372 u86 86),Z1355,Z1355⟩,⟨(R u113 Z2525 113),(R Z6558 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7177,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1490,(R Z5623 u102 102),Z1490,Z1490⟩,⟨(R (R Z2698 u100 100) u120 120),Z6776,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3598,Z7350,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z7657,Z139⟩,⟨(R Z1022 u88 88),(R Z5086 u86 86),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1879,Z5966,Z1879,Z1879⟩,⟨(R u90 Z3004 90),Z6931,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4208,Z7794,(R u65 Z441 65)⟩,⟨(R u24 Z1200 24),(R Z5265 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2225 108),Z6270,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3186,Z7081,Z3186,Z3186⟩⟩,⟨⟨Z618,(R Z4480 u102 102),Z618,Z618⟩,⟨Z1389,(R Z5402 u86 86),Z1389,Z1389⟩,⟨(R u49 Z2543 49),Z6662,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7227,Z3452,Z3452⟩⟩,⟨⟨(R Z885 u26 26),Z4922,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1514,Z5701,Z1514,Z1514⟩,⟨(R u113 Z2743 113),Z6818,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3652,Z7425,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R Z7484 u110 110),(R u65 Z24 65)⟩,⟨Z949,Z4959,Z949,Z949⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5741,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6845 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3942 u103 103),(R Z7696 u98 98),(R u65 Z221 65)⟩,⟨(R u24 Z1077 24),Z5142,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z1998 u40 40),(R Z6062 u98 98),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3063 127),Z6984,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R (R Z4282 u86 86) u103 103),Z496,Z496⟩,⟨(R u90 Z1315 90),(R Z5322 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2341,Z6418,Z2341,Z2341⟩,⟨(R u63 Z3233 63),Z7125,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4550,Z689,Z689⟩,⟨Z1425,Z5459,Z1425,Z1425⟩,⟨(R u49 Z2609 49),Z6729,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3503,(R Z7255 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7595 u98 98),(R u1 Z41 1)⟩,⟨Z974,Z5010,Z974,Z974⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5816 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2920 49),Z6881,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z272,Z4100,(R Z7733 u98 98),Z272⟩,⟨Z1093,(R (R Z5200 u86 86) u103 103),Z1093,Z1093⟩,⟨Z2133,Z6138,Z2133,Z2133⟩,⟨Z3106,(R Z7012 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z539 79),Z4322,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1331 90),(R (R Z5355 u86 86) u103 103),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2373,Z6498,Z2373,Z2373⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4652,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1445,Z5596,Z1445,Z1445⟩,⟨(R u36 Z2661 36),Z6753,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3557,Z7292,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,Z7640,(R u1 Z102 1)⟩,⟨Z1004,(R Z5070 u120 120),Z1004,Z1004⟩,⟨(R (R Z1814 u100 100) u103 103),Z5891,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2977,Z6905,Z2977,Z2977⟩⟩,⟨⟨(R u72 Z380 72),(R Z4160 u103 103),(R Z7766 u98 98),(R u72 Z380 72)⟩,⟨(R Z1177 u88 88),Z5240,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2172,(R Z6218 u110 110),Z2172,Z2172⟩,⟨(R u127 Z3153 127),Z7050,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4366,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1364,(R (R Z5385 u86 86) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z6577,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z7186,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z759 15),(R Z4724 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1494,Z5637,Z1494,Z1494⟩,⟨(R u49 Z2706 49),Z6782,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7359 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3864,Z7664,(R u36 Z161 36)⟩,⟨Z1032,Z5095,Z1032,Z1032⟩,⟨(R (R Z1918 u102 102) u103 103),Z5986,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u90 Z3009 90),Z6937,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4224 u103 103),(R Z7813 u110 110),(R u65 Z450 65)⟩,⟨(R u24 (R Z1208 u8 8) 24),(R Z5284 u102 102),(R u24 (R Z1208 u8 8) 24),(R u24 (R Z1208 u8 8) 24)⟩,⟨(R u108 Z2272 108),Z6290,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3195,Z7101,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1394,(R (R Z5409 u86 86) u120 120),Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z6694 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z7235,Z3458,Z3458⟩⟩,⟨⟨(R Z889 u26 26),(R Z4934 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1521 u26 26),(R Z5719 u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2753,Z6823,Z2753,Z2753⟩,⟨Z3660,Z7432,Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7443,(R u1 Z5 1)⟩,⟨Z917,(R Z4941 u86 86),Z917,Z917⟩,⟨Z1529,(R Z5725 u103 103),Z1529,Z1529⟩,⟨Z2769,Z6830,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z179 72),Z3875,(R Z7682 u110 110),(R u72 Z179 72)⟩,⟨Z1046,Z5125,Z1046,Z1046⟩,⟨Z1930,(R Z6014 u110 110),Z1930,Z1930⟩,⟨(R u63 Z3024 63),Z6969,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z463,(R Z4244 u120 120),(R Z7839 u110 110),Z463⟩,⟨(R Z1259 u26 26),(R Z5300 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z6310 u98 98),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3200,(R Z7108 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4520 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1403,Z5432,Z1403,Z1403⟩,⟨(R u113 Z2568 113),Z6706,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,Z7240,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7575,(R u65 Z29 65)⟩,⟨Z960,Z4984,Z960,Z960⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5750 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2821 63),Z6853,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4059 u86 86),(R Z7708 u110 110),(R u65 Z233 65)⟩,⟨Z1082,(R Z5164 u102 102),Z1082,Z1082⟩,⟨Z2090,Z6090,Z2090,Z2090⟩,⟨Z3086,Z6991,Z3086,Z3086⟩⟩,⟨⟨Z503,(R Z4294 u86 86),Z503,Z503⟩,⟨(R u90 Z1320 90),(R Z5341 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2347 u111 111),Z6446,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3256 127),(R Z7131 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z4600 u102 102),Z694,Z694⟩,⟨Z1430,(R Z5480 u102 102),Z1430,Z1430⟩,⟨(R u113 Z2623 113),Z6739,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z7264,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z7620,(R u65 Z62 65)⟩,⟨(R u24 Z981 24),(R Z5028 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5840 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2940 113),Z6888,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4120,(R Z7740 u98 98),Z300⟩,⟨(R u24 Z1130 24),(R Z5206 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2142,Z6166,Z2142,Z2142⟩,⟨(R u108 Z3117 108),Z7034,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4336 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1336 90),(R (R Z5364 u86 86) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u49 Z2510 49),Z6522,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7167 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),Z4668,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1465,Z5602,Z1465,Z1465⟩,⟨Z2669,Z6762,Z2669,Z2669⟩,⟨Z3575,Z7332,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3845,(R (R Z7648 u98 98) u110 110),(R u65 Z117 65)⟩,⟨Z1012,(R Z5077 u86 86),Z1012,Z1012⟩,⟨(R u36 Z1834 36),(R Z5939 u110 110),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2991 u26 26),Z6914,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z406,Z4184,Z7773,Z406⟩,⟨(R u24 Z1186 24),(R Z5255 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2212 u44 44),Z6230,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4440 u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1375,(R (R (R Z5394 u86 86) u103 103) u120 120),Z1375,Z1375⟩,⟨(R u113 Z2534 113),Z6594,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z7193,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1500,(R Z5655 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2719 49),Z6791,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z7375,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7451 u98 98),(R u1 Z12 1)⟩,⟨Z934,(R Z4946 u86 86),Z934,Z934⟩,⟨Z1536,(R Z5731 u103 103),Z1536,Z1536⟩,⟨Z2777,Z6836,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z200 1),Z3880,Z7686,(R u1 Z200 1)⟩,⟨Z1065,Z5131,Z1065,Z1065⟩,⟨Z1934,Z6030,Z1934,Z1934⟩,⟨(R u127 Z3045 127),Z6973,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4256 u86 86),(R Z7850 u110 110),(R Z483 u26 26)⟩,⟨(R u90 Z1265 90),(R Z5314 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨Z3212,(R Z7114 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4532,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨(R u113 Z2574 113),Z6716,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3491,Z7246,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7585,(R u65 Z34 65)⟩,⟨Z966,(R Z4999 u120 120),Z966,Z966⟩,⟨(R u24 Z1617 24),(R Z5797 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6860,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z244,Z4078,Z7721,Z244⟩,⟨Z1086,(R Z5190 u120 120),Z1086,Z1086⟩,⟨Z2109,Z6106,Z2109,Z2109⟩,⟨(R Z3095 u44 44),(R Z6998 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4304 u86 86) u120 120),Z512,Z512⟩,⟨(R u90 Z1324 90),(R Z5346 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2356,Z6462,Z2356,Z2356⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7136 u98 98),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z702,(R Z4620 u102 102),Z702,Z702⟩,⟨(R u90 Z1434 90),Z5492,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2634 113),Z6745,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3545,(R Z7279 u110 110),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R Z7629 u110 110),(R u65 Z67 65)⟩,⟨Z985,(R Z5044 u120 120),Z985,Z985⟩,⟨Z1765,(R Z5861 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2952 113),Z6893,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4130,(R (R Z7755 u98 98) u110 110),(R u15 Z318 15)⟩,⟨Z1142,(R Z5213 u102 102),Z1142,Z1142⟩,⟨Z2146,Z6186,Z2146,Z2146⟩,⟨(R u63 Z3126 63),Z7038,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z562,Z4344,Z562,Z562⟩,⟨(R u90 Z1340 90),(R Z5368 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u49 Z2515 49),(R Z6538 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7171,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R Z4683 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1478,(R Z5618 u102 102),Z1478,Z1478⟩,⟨(R Z2695 u120 120),(R Z6769 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3589,Z7342,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7652,(R u65 Z128 65)⟩,⟨(R Z1019 u88 88),(R Z5082 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5961,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u90 Z2998 90),(R Z6922 u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4194,(R Z7791 u110 110),(R u65 Z434 65)⟩,⟨(R u24 Z1193 24),Z5261,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u108 Z2219 108),Z6250,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3183,(R Z7078 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u108 Z607 108),Z4468,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1383,(R Z5398 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2540 113),Z6622,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,Z7201,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4919,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1508,Z5662,Z1508,Z1508⟩,⟨(R u113 Z2733 113),Z6815,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,Z7422,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,Z7459,(R u65 Z21 65)⟩,⟨Z940,(R Z4951 u86 86),Z940,Z940⟩,⟨(R u90 Z1545 90),Z5737,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6840 u98 98),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z3884,(R (R Z7693 u98 98) u110 110),(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R Z5139 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1944,Z6050,Z1944,Z1944⟩,⟨(R u127 Z3056 127),Z6980,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4272 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1274,(R (R Z5319 u86 86) u103 103),Z1274,Z1274⟩,⟨Z2319,Z6406,Z2319,Z2319⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z7118 u98 98),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z677,(R Z4543 u120 120),Z677,Z677⟩,⟨(R u90 Z1422 90),(R Z5456 u103 103),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2597 49),Z6722,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7251 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7589 u98 98),(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z5005,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5808 u102 102) u120 120),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2880 u40 40),(R Z6878 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4092 u103 103),Z7730,(R Z268 u8 8)⟩,⟨(R u24 Z1090 24),(R Z5196 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2122,Z6126,Z2122,Z2122⟩,⟨(R u108 Z3100 108),Z7006,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4312 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1328 90),(R Z5351 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2366,Z6486,Z2366,Z2366⟩,⟨(R u63 Z3269 63),Z7142,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4640 u103 103) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1438,(R Z5507 u120 120),Z1438,Z1438⟩,⟨Z2647,Z6749,Z2647,Z2647⟩,⟨Z3551,(R Z7289 u110 110),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7633 u98 98),(R u1 Z92 1)⟩,⟨Z998,(R Z5057 u86 86),Z998,Z998⟩,⟨Z1811,Z5879,Z1811,Z1811⟩,⟨(R u113 Z2958 113),Z6900,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4146,(R (R Z7763 u98 98) u110 110),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1171,Z5220,Z1171,Z1171⟩,⟨Z2156,Z6198,Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z7044,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4358 u120 120),Z579,Z579⟩,⟨Z1356,(R (R (R Z5382 u86 86) u102 102) u103 103),Z1356,Z1356⟩,⟨(R u113 Z2526 113),(R Z6562 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7178 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R Z4700 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1491,(R (R Z5629 u103 103) u120 120),Z1491,Z1491⟩,⟨(R (R Z2699 u100 100) u120 120),Z6777,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3601,(R Z7353 u98 98),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7658,Z141⟩,⟨Z1023,(R Z5087 u86 86),Z1023,Z1023⟩,⟨Z1880,Z5970,Z1880,Z1880⟩,⟨(R u90 Z3006 90),Z6934,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4210,Z7795,(R u65 Z446 65)⟩,⟨(R u24 (R Z1203 u8 8) 24),Z5266,(R u24 (R Z1203 u8 8) 24),(R u24 (R Z1203 u8 8) 24)⟩,⟨(R Z2241 u111 111),(R Z6278 u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3188,(R Z7097 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z619 15),(R Z4484 u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1390,(R (R Z5405 u86 86) u120 120),Z1390,Z1390⟩,⟨(R u49 Z2544 49),Z6666,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R Z7228 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R Z886 u26 26),Z4924,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1515,(R Z5706 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2744 113),(R Z6819 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3654,Z7426,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,Z7486,(R u65 Z25 65)⟩,⟨Z950,(R Z4963 u120 120),Z950,Z950⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5742,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6846 u98 98),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3962 u120 120),(R Z7701 u110 110),(R u65 Z225 65)⟩,⟨(R u24 Z1078 24),Z5143,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2001 u40 40),Z6066,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3068,Z6986,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4284 u86 86) u103 103),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1316 90),(R (R Z5324 u86 86) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6426,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3237 63),Z7126,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,Z4551,Z690,Z690⟩,⟨Z1426,(R Z5461 u120 120),Z1426,Z1426⟩,⟨(R u49 Z2610 49),Z6731,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7256 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z7596 u98 98),(R u1 Z42 1)⟩,⟨(R u24 Z975 24),Z5011,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5820 u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),Z6882,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z273 u8 8),Z4104,(R Z7735 u98 98),(R Z273 u8 8)⟩,⟨Z1094,(R Z5201 u86 86),Z1094,Z1094⟩,⟨Z2134,Z6146,Z2134,Z2134⟩,⟨(R u108 Z3107 108),Z7013,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4324,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1332 90),(R Z5356 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6502,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4656,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨(R u36 Z2664 36),(R Z6754 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3559,Z7296,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,Z7641,(R u1 Z104 1)⟩,⟨Z1005,Z5072,Z1005,Z1005⟩,⟨(R Z1817 u103 103),Z5895,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2986,Z6906,Z2986,Z2986⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4164,(R Z7767 u98 98),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1179 u88 88),(R Z5244 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2178 108),Z6222,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3154 127),Z7051,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4368,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1366,(R (R (R Z5387 u86 86) u102 102) u120 120),Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z6578,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,Z7187,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),(R Z4725 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1495,(R Z5640 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2707 49),(R Z6783 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7360 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,Z7665,(R Z162 u8 8)⟩,⟨Z1037,(R Z5099 u120 120),Z1037,Z1037⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5990 u98 98),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u90 Z3010 90),(R Z6942 u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4228,Z7815,(R u65 Z452 65)⟩,⟨Z1235,(R (R Z5289 u103 103) u120 120),Z1235,Z1235⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6298,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3196,(R Z7103 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4502 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1399,(R Z5410 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2548 49),(R Z6698 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z7236,Z3460,Z3460⟩⟩,⟨⟨(R u90 Z904 90),Z4935,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1522 u26 26),(R Z5720 u102 102),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2761,(R Z6825 u110 110),Z2761,Z2761⟩,⟨Z3661,(R Z7434 u98 98),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,(R Z7444 u98 98),(R u1 Z6 1)⟩,⟨Z922,(R (R Z4943 u86 86) u102 102),Z922,Z922⟩,⟨Z1530,(R Z5727 u103 103),Z1530,Z1530⟩,⟨Z2773,Z6831,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z184 72),Z3876,(R Z7683 u110 110),(R u72 Z184 72)⟩,⟨Z1048,Z5127,Z1048,Z1048⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z470,Z4248,Z7840,Z470⟩,⟨(R Z1260 u26 26),(R Z5304 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2284 108),Z6314,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3201,Z7109,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4524 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1404,Z5436,Z1404,Z1404⟩,⟨(R u113 Z2569 113),Z6710,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7242,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7577,(R u65 Z30 65)⟩,⟨Z961,(R Z4988 u120 120),Z961,Z961⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5751 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2826 63),Z6854,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4060 u86 86),Z7709,(R u65 Z237 65)⟩,⟨Z1083,(R Z5175 u120 120),Z1083,Z1083⟩,⟨Z2095,Z6094,Z2095,Z2095⟩,⟨(R Z3092 u44 44),(R Z6992 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4301 u86 86) u120 120),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1321 90),(R (R Z5343 u86 86) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2353,Z6450,Z2353,Z2353⟩,⟨(R u127 Z3257 127),(R (R Z7133 u98 98) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4604 u102 102),Z695,Z695⟩,⟨(R u90 Z1431 90),(R Z5481 u103 103),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2624 113),Z6740,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3522,(R Z7268 u110 110),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7622,(R u65 Z63 65)⟩,⟨(R u24 Z982 24),(R (R Z5033 u103 103) u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5850 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2943 113),Z6889,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4124,(R (R Z7744 u98 98) u110 110),(R u15 Z314 15)⟩,⟨(R u24 Z1135 24),(R Z5207 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2143,Z6170,Z2143,Z2143⟩,⟨(R Z3119 u128 128),Z7035,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4340 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1337 90),(R (R Z5365 u86 86) u103 103),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2511 49),Z6526,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7168 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),Z4672,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1468,(R Z5605 u120 120),Z1468,Z1468⟩,⟨Z2682,Z6763,Z2682,Z2682⟩,⟨Z3578,Z7334,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R Z7649 u98 98),(R u65 Z118 65)⟩,⟨Z1016,(R (R Z5079 u86 86) u102 102),Z1016,Z1016⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5951,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z2992,Z6915,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4188,Z7774,(R u1 Z414 1)⟩,⟨(R u24 Z1187 24),Z5257,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2214 u44 44),Z6234,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),Z7069,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4448,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1376,(R (R Z5395 u86 86) u103 103),Z1376,Z1376⟩,⟨(R u113 Z2535 113),Z6598,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,(R Z7198 u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4908,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1502,Z5656,Z1502,Z1502⟩,⟨(R u113 Z2727 113),Z6792,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,Z7395,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R Z7452 u98 98),(R u1 Z18 1)⟩,⟨Z935,(R Z4947 u86 86),Z935,Z935⟩,⟨(R u90 Z1538 90),Z5732,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2778,Z6837,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R Z7688 u98 98),(R u1 Z201 1)⟩,⟨Z1069,(R Z5135 u120 120),Z1069,Z1069⟩,⟨Z1941,Z6034,Z1941,Z1941⟩,⟨(R u127 Z3049 127),Z6974,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4264 u86 86),(R Z7851 u110 110),(R Z484 u26 26)⟩,⟨(R u90 Z1267 90),(R Z5315 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,Z6342,Z2300,Z2300⟩,⟨Z3221,Z7115,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z660 79),Z4536,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1414,Z5447,Z1414,Z1414⟩,⟨(R u113 Z2576 113),Z6719,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,Z7247,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3745,Z7586,Z35⟩,⟨Z967,Z5000,Z967,Z967⟩,⟨(R u24 Z1621 24),(R (R Z5799 u102 102) u120 120),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u24 Z2872 24),Z6861,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z247,Z4080,(R Z7727 u110 110),Z247⟩,⟨(R u24 Z1087 24),(R Z5191 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2110,Z6110,Z2110,Z2110⟩,⟨(R Z3096 u44 44),(R Z6999 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4305 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1325 90),(R Z5347 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2357,Z6470,Z2357,Z2357⟩,⟨(R u63 Z3265 63),Z7137,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,(R Z4624 u103 103),Z703,Z703⟩,⟨(R u90 Z1435 90),Z5493,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2635 113),Z6746,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,Z7281,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,Z7630,(R u65 Z69 65)⟩,⟨(R u24 Z987 24),(R Z5048 u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u36 Z1770 36),(R Z5866 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2953 113),(R Z6897 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4132,(R Z7756 u98 98),(R u15 Z320 15)⟩,⟨Z1155,Z5215,Z1155,Z1155⟩,⟨Z2153,Z6187,Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z7040,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z565,Z4346,Z565,Z565⟩,⟨Z1341,(R (R Z5370 u86 86) u120 120),Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R Z6546 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z7172,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4684 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1481,(R Z5620 u102 102),Z1481,Z1481⟩,⟨(R (R Z2696 u100 100) u120 120),Z6771,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3593,(R Z7343 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,Z7654,(R u65 Z129 65)⟩,⟨Z1020,(R Z5083 u86 86),Z1020,Z1020⟩,⟨Z1873,Z5962,Z1873,Z1873⟩,⟨(R u90 Z3001 90),Z6929,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R Z7792 u110 110),(R u65 Z437 65)⟩,⟨(R u24 Z1195 24),Z5262,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2223 108),(R Z6254 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3184,Z7079,Z3184,Z3184⟩⟩,⟨⟨(R u108 Z611 108),Z4470,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1387,(R (R Z5400 u86 86) u120 120),Z1387,Z1387⟩,⟨Z2541,Z6626,Z2541,Z2541⟩,⟨Z3439,Z7225,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4920,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1509,(R Z5679 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2738 113),Z6816,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7423,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,Z7460,(R u65 Z22 65)⟩,⟨Z941,Z4953,Z941,Z941⟩,⟨(R Z1550 u86 86),Z5738,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6842 u98 98),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R Z7694 u98 98),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z5140 u103 103),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1948 u40 40),Z6054,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3057 127),(R Z6982 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z492,(R (R Z4278 u86 86) u102 102),Z492,Z492⟩,⟨Z1277,(R Z5320 u86 86),Z1277,Z1277⟩,⟨Z2338,(R Z6410 u98 98),Z2338,Z2338⟩,⟨(R (R Z3227 u110 110) u128 128),Z7119,(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨Z683,(R Z4544 u120 120),Z683,Z683⟩,⟨(R u90 Z1423 90),Z5457,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2598 49),(R Z6727 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7253 u98 98) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R (R Z7593 u98 98) u110 110),(R u1 Z39 1)⟩,⟨Z972,Z5006,Z972,Z972⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5814 u102 102) u120 120),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2912,(R Z6879 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R Z270 u8 8),Z4096,Z7731,(R Z270 u8 8)⟩,⟨(R u24 Z1091 24),(R Z5197 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2130,(R Z6130 u98 98),Z2130,Z2130⟩,⟨Z3101,Z7007,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z524 15),Z4318,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1329 90),(R Z5352 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2367,Z6490,Z2367,Z2367⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4644 u103 103),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1439,Z5587,Z1439,Z1439⟩,⟨(R u36 Z2655 36),Z6751,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3553,Z7290,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,Z7634,(R u1 Z100 1)⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨(R (R Z1812 u100 100) u103 103),Z5883,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2961,Z6901,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4148,(R (R Z7764 u98 98) u110 110),(R u79 Z340 79)⟩,⟨Z1174,Z5221,Z1174,Z1174⟩,⟨(R u108 Z2165 108),Z6202,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3151 127),Z7047,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4360 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1362,(R (R Z5383 u86 86) u102 102),Z1362,Z1362⟩,⟨(R u113 Z2527 113),(R Z6566 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7180,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1492,(R Z5635 u120 120),Z1492,Z1492⟩,⟨Z2700,Z6778,Z2700,Z2700⟩,⟨Z3602,(R Z7354 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3862,Z7659,(R u36 Z150 36)⟩,⟨Z1025,Z5090,Z1025,Z1025⟩,⟨Z1881,Z5978,Z1881,Z1881⟩,⟨(R u90 Z3007 90),Z6935,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4212,Z7796,(R u65 Z447 65)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z5267,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6282,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3190,Z7098,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z620 15),Z4488,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1392,(R Z5406 u86 86),Z1392,Z1392⟩,⟨(R u49 Z2545 49),Z6670,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,Z7229,Z3455,Z3455⟩⟩,⟨⟨Z887,Z4926,Z887,Z887⟩,⟨Z1516,(R (R Z5717 u102 102) u103 103),Z1516,Z1516⟩,⟨(R u113 Z2745 113),Z6820,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3656,(R Z7430 u110 110),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,Z7487,(R u65 Z26 65)⟩,⟨Z951,Z4964,Z951,Z951⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5744 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,(R Z6847 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z4052,Z7702,(R u65 Z226 65)⟩,⟨(R u24 Z1079 24),(R Z5145 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2002 u40 40),Z6070,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,(R Z6988 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z499 90),(R Z4286 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1317 90),(R Z5325 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6434 u110 110),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3247 63),Z7127,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4552,Z691,Z691⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨Z2619,Z6735,Z2619,Z2619⟩,⟨Z3506,Z7259,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7602,(R u1 Z43 1)⟩,⟨(R u24 Z976 24),(R Z5022 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5825 u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2927 49),Z6883,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4110 u120 120),(R (R Z7737 u98 98) u110 110),(R u72 Z275 72)⟩,⟨Z1095,(R Z5202 u86 86),Z1095,Z1095⟩,⟨Z2135,(R Z6154 u110 110),Z2135,Z2135⟩,⟨(R u108 Z3111 108),Z7014,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4326,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1333 90),(R (R Z5360 u86 86) u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6503,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7151,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4661 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1452,(R Z5599 u102 102),Z1452,Z1452⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,⟨Z3560,Z7305,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z113,Z3832,(R Z7643 u98 98),Z113⟩,⟨Z1006,(R Z5073 u86 86),Z1006,Z1006⟩,⟨(R u36 Z1821 36),Z5903,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2987 u26 26),(R Z6907 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4168,(R Z7768 u98 98),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1180 u88 88),Z5245,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6225,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u127 Z3162 127),Z7052,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4424,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1367,(R (R Z5388 u86 86) u102 102),Z1367,Z1367⟩,⟨(R u113 Z2531 113),(R Z6586 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z764 15),(R Z4727 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1496,(R Z5650 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2712 49),Z6784,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,(R Z7361 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3868,(R Z7674 u110 110),(R u72 Z172 72)⟩,⟨Z1038,Z5116,Z1038,Z1038⟩,⟨(R (R Z1920 u102 102) u103 103),Z5994,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u90 Z3011 90),Z6943,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z455,Z4232,Z7817,Z455⟩,⟨Z1247,(R Z5295 u120 120),Z1247,Z1247⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6302,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3197,Z7104,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4504 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1400,(R (R Z5415 u86 86) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2549 49),Z6701,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7237,Z3462,Z3462⟩⟩,⟨⟨(R u90 Z905 90),(R Z4937 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1525 u26 26),(R (R Z5722 u102 102) u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2763,Z6826,Z2763,Z2763⟩,⟨Z3675,Z7435,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38178 ok38178)
