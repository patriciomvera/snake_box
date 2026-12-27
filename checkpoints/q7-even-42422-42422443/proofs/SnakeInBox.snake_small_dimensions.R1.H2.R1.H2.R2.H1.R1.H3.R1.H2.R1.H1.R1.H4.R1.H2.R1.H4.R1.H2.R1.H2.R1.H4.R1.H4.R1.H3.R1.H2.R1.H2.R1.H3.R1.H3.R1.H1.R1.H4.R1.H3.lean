import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s35534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 1062926485121990668) (lf 57349)) (node (lf 270351) (lf 1135009371618508858) (lf 972888576092618820) (lf 270351)) (node (lf 1135012671898730652) (lf 100066833334326) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943819) (lf 103358321360932) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 3309943) (lf 93465468026916) (lf 11342520455)) (node (lf 8486322021408760414342) (lf 83570400100368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 981890277923356724) (lf 15772377291) (lf 15772377291)) (node (lf 16577781975) (lf 122607894986800) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 107212584681496) (lf 8707709970787567370278) (lf 12013723795)) (node (lf 7583834161) (lf 119854284357648) (lf 7583834161) (lf 7583834161)) (node (lf 9076798002144061571222) (lf 7516979278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 909407) (lf 118760074313796) (lf 909407) (lf 909407))) (node (node (lf 101715631349897) (lf 107214061076526) (lf 120952453627952) (lf 101715631349897)) (node (lf 66524816023605) (lf 9298140881439586730008) (lf 66524816023605) (lf 66524816023605)) (node (lf 106390194929471084095537184) (lf 1004393985764278284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244315) (lf 666609713886167052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3162451) (lf 765693305077186580) (lf 1204363)) (node (lf 1564827) (lf 10939531342) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 981902377785966678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 120959097602084) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3383707) (lf 945853783786012708) (lf 11476770955)) (node (lf 129205167022219) (lf 105564391079952) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322848423038629232654) (lf 136347495694388) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17249018073) (lf 129755190755376) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537312403) (lf 1134996726496591896) (lf 6936804527508742930474) (lf 10537312403)) (node (lf 1089973376620322978) (lf 819747501359153176) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136903762043033) (lf 1117012562409291866) (lf 136903762043033) (lf 136903762043033)) (node (lf 1827007) (lf 1004421477716131914) (lf 1827007) (lf 1827007))) (node (node (lf 85232590957988797898440714) (lf 1116988376039227438) (lf 129749620686896) (lf 85232590957988797898440714)) (node (lf 1116998273120780456) (lf 837755296490618908) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876131) (lf 1004411577950584844) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1062926485121433612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 6789203541226405904404) (lf 9463472261)) (node (lf 4362346513) (lf 119859854573658) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 864786790262145070) (lf 1630403) (lf 1630403)) (node (lf 8255332435) (lf 1004411579695415334) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 95668450738192) (lf 108856349327396) (lf 3154255887)) (node (lf 4094042149) (lf 105557411659792) (lf 4094042149) (lf 4094042149)) (node (lf 16309182611) (lf 9298276005921082507318) (lf 16309182611) (lf 16309182611)) (node (lf 16846315707) (lf 860290895269298232) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 89620667432988) (lf 7969939289228668715050) (lf 14429642899)) (node (lf 11363446580124630417428) (lf 819738698689445912) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 630578719186059272) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 7516741684) (lf 8707809056576439468082) (lf 51129505521685)) (node (lf 7010609527555859234970) (lf 1116978477548552220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6778560549) (lf 1004393986301149204) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 846753699786522636) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 990873288862040084) (lf 13355786375)) (node (lf 6778429477) (lf 136352529055856) (lf 6778429477) (lf 6778429477)) (node (lf 14430036103) (lf 95665028595758) (lf 14430036103) (lf 14430036103)) (node (lf 2072825) (lf 860288695306485802) (lf 2072825) (lf 2072825))) (node (node (lf 10035172900632860393480) (lf 119859854393360) (lf 1062970465587003428) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 1135009369000722448) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 963875880890449984) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067180221) (lf 1004411581171810364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 48932092846089) (lf 13087604814) (lf 101159633616944) (lf 48932092846089)) (node (lf 135802102669463) (lf 7896071238244798824472) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 122604673859592) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 765686710423339016) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 100066497790006) (lf 945859281344299068) (lf 88521223348365)) (node (lf 4362575925) (lf 864786797241565230) (lf 4362575925) (lf 4362575925)) (node (lf 66528037642343) (lf 1004421474092253204) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 7305757406889440149516) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 891794094777729044) (lf 90119)) (node (lf 188431) (lf 963875884313002048) (lf 1062968266563715140) (lf 188431)) (node (lf 532543) (lf 102265856589882) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 12818350116) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342651529) (lf 3506553) (lf 103358119936036) (lf 11342651529)) (node (lf 12349415590) (lf 783712100156669968) (lf 12349415590) (lf 12349415590)) (node (lf 1941707) (lf 1135012667535654964) (lf 1941707) (lf 1941707)) (node (lf 2039929) (lf 12818350128) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 878304192119652376) (lf 846770192460939306) (lf 14161436819)) (node (lf 1466419) (lf 136347495694352) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1135043453861691470) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105583) (lf 122610311200836) (lf 2105583) (lf 2105583))) (node (node (lf 6789122479188201341064) (lf 864786796906020910) (lf 945864778902454320) (lf 6789122479188201341064)) (node (lf 11511308765289750364184) (lf 1116976278525575192) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 876645) (lf 122604942131212) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 747674506507878412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3293523) (lf 8707628896098669903892) (lf 1597587)) (node (lf 1826967) (lf 136352529055822) (lf 1826967) (lf 1826967)) (node (lf 141300197728441) (lf 1135024765116842070) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407344877742) (lf 14966128676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476885643) (lf 3506559) (lf 891813885987192868) (lf 11476885643)) (node (lf 1053944578863022218) (lf 11275206672) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 1135043453861691444) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410315055288) (lf 1004406082942500914) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537312389) (lf 878297595318222876) (lf 828755796904312874) (lf 10537312389)) (node (lf 31339638579237) (lf 963862689435271192) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711884953) (lf 138546787516512) (lf 16711884953) (lf 16711884953)) (node (lf 8658067553) (lf 115455701016658) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 1135014320159031342) (lf 7969822200036403380274) (lf 14698127515)) (node (lf 1531963) (lf 85768349843484) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 972882532268441612) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 8707610877302113878028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3318163) (lf 828743702276407316) (lf 1105927)) (node (lf 12953329821) (lf 1117012567442522202) (lf 12953329821) (lf 12953329821)) (node (lf 178125514752004) (lf 1135002771930906670) (lf 178125514752004) (lf 178125514752004)) (node (lf 2056435) (lf 1004421475300212774) (lf 2056435) (lf 2056435))) (node (node (lf 5301723143) (lf 107214597963792) (lf 6979878948) (lf 5301723143)) (node (lf 7315365937) (lf 138546787024912) (lf 7315365937) (lf 7315365937)) (node (lf 1777875) (lf 1116994970222968890) (lf 1777875) (lf 1777875)) (node (lf 2072701) (lf 909828286174543928) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 1116999920441557020) (lf 1062942977796407338) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 963853888912785432) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 74773166325768) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 765686706262540296) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 136347495456820) (lf 990889781536456754) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 963856089681149980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 801722103908155412) (lf 7986815079) (lf 7986815079)) (node (lf 3408183) (lf 972854491231944716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 828753594659684388) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 1135043458626453624) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630345) (lf 9298276001523035996206) (lf 1630345) (lf 1630345)) (node (lf 2023543) (lf 122606955561002) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436856328) (lf 13087146000) (lf 7969759143044550311974) (lf 10035244966473436856328)) (node (lf 855780147877691534) (lf 105559559241744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 9150566950839874437184) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980484317) (lf 990895278490615868) (lf 16980484317) (lf 16980484317))) (node (node (lf 84628054252200188107194376) (lf 119859855032410) (lf 972878680487821360) (lf 84628054252200188107194376)) (node (lf 9076653869361651925158) (lf 9298023787849274884120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810589) (lf 972852292678778888) (lf 1810589) (lf 1810589)) (node (lf 3490065) (lf 846751500763267080) (lf 3490065) (lf 3490065))) (node (node (lf 121508719763613) (lf 1135007172595253302) (lf 7748524327043827548220) (lf 121508719763613)) (node (lf 8389140541) (lf 102265856147508) (lf 8389140541) (lf 8389140541)) (node (lf 1621361843598311524) (lf 1062972117538930708) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440961) (lf 846753702739410956) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 990873288056274964) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 107215269396544) (lf 8707854113463434182744) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 105564391342144) (lf 1581247) (lf 1581247)) (node (lf 7584194661) (lf 111063492804644) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 3375485) (lf 115454224236580) (lf 1812045835)) (node (lf 12349415560) (lf 85768349646864) (lf 12349415560) (lf 12349415560)) (node (lf 1941725) (lf 138546787237940) (lf 1941725) (lf 1941725)) (node (lf 13872528070710259417144) (lf 122609103093808) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29138736029701) (lf 963859940656201752) (lf 972870983906361386) (lf 29138736029701)) (node (lf 63225610002451) (lf 1135043453861691408) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549304248956297302) (lf 9298140915524447191126) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056431) (lf 129749620613188) (lf 2056431) (lf 2056431))) (node (node (lf 7969822190145161576584) (lf 963877534318641198) (lf 972888576092618800) (lf 7969822190145161576584)) (node (lf 101717107875993) (lf 864783497901375516) (lf 101717107875993) (lf 101717107875993)) (node (lf 843843) (lf 860288693293219852) (lf 843843) (lf 843843)) (node (lf 3440927) (lf 828739301008506892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 81368424251412) (lf 2483101701)) (node (lf 1318945) (lf 117660831187030) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 1135026964140097626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129722695729) (lf 122606686961702) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140957195) (lf 107215269134371) (lf 1062950674377408548) (lf 1140957195)) (node (lf 3288686605) (lf 819750793317302288) (lf 3288686605) (lf 3288686605)) (node (lf 12470512451469747699730) (lf 100062001217590) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615675) (lf 1004411580500721714) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 8707709972986590625834) (lf 5838675991)) (node (lf 29140480991253) (lf 1116985076766146584) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978123) (lf 122606687084582) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034753) (lf 1062972122102333528) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 107215269134388) (lf 8707709977384637136946) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 9150404801462079504412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990819) (lf 76972794044428) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 765688907030675468) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 8707709960891962720276) (lf 4764803079)) (node (lf 303139) (lf 10939662432) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9150422825756193669166) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 122606687420454) (lf 16577880243) (lf 16577880243))) (node (node (lf 95667109314694) (lf 105564055535632) (lf 1062958370958917668) (lf 95667109314694)) (node (lf 7315169293) (lf 963870381587218448) (lf 7315169293) (lf 7315169293)) (node (lf 1810649) (lf 102262098362426) (lf 1810649) (lf 1810649)) (node (lf 14020102025499227553884) (lf 972878680957845560) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48929945346057) (lf 11275624500) (lf 891810587452260400) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 1116976278525083672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 74773166424072) (lf 68725987057693) (lf 68725987057693)) (node (lf 3350935) (lf 74771354386440) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 1062950674377506872) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 9150566931048665137180) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798631) (lf 1004406080929234964) (lf 7986798631) (lf 7986798631)) (node (lf 3522871) (lf 7748434228663000907788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 93461709930532) (lf 13745036271623)) (node (lf 127005338443943) (lf 83566373568528) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1116992771199516724) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 1004418177033715754) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 138551552344080) (lf 846767993437683750) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 6443089936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 1116998268758130752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513899808129212) (lf 1062972120223285308) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462601) (lf 13087604832) (lf 103358656905264) (lf 101715094462601)) (node (lf 1515577) (lf 1116976278525296664) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1062972116733624328) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 7969795155348894924808) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 102265520767034) (lf 8707773033276978577468) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 119858042454068) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742795) (lf 122606955348004) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 972854491232108556) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 6936723450620822208532) (lf 1597573)) (node (lf 1564833) (lf 1116999922857476160) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 11275075662) (lf 1581121) (lf 1581121)) (node (lf 16980484325) (lf 122609640030244) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033385995) (lf 3473789) (lf 129749620228132) (lf 5033385995)) (node (lf 7181033515) (lf 95668786282512) (lf 7181033515) (lf 7181033515)) (node (lf 129757137682572) (lf 1135024762163740724) (lf 129757137682572) (lf 129757137682572)) (node (lf 13872528070709319761976) (lf 122610311200816) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10182836931262867980292) (lf 89620399128600) (lf 6789203553321033809962) (lf 10182836931262867980292)) (node (lf 102816619585683) (lf 702645111196188696) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885015) (lf 1117010363386036310) (lf 16711885015) (lf 16711885015)) (node (lf 2023647) (lf 1004421477447696454) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 107214061436974) (lf 990910671452045360) (lf 6107144219)) (node (lf 136902151184553) (lf 92369446633500) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 105012756250636) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 945832893064970252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 972858889278455828) (lf 4630618117)) (node (lf 6509830173) (lf 1117010368419266646) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 136350717116528) (lf 565315) (lf 565315)) (node (lf 13577380161132323209264) (lf 860290894061338662) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10537246859) (lf 89620666875920) (lf 972880879511109668) (lf 10537246859)) (node (lf 7315218469) (lf 95665028186128) (lf 7315218469) (lf 7315218469)) (node (lf 16309215443) (lf 9150566945342316298294) (lf 16309215443) (lf 16309215443)) (node (lf 16980599019) (lf 1004423675128807474) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 89620667285532) (lf 990885382684442666) (lf 10268893319)) (node (lf 33538661720085) (lf 7895990173451506008088) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694811) (lf 122608834625599) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050873) (lf 630578717038575624) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944730714125) (lf 119859854393396) (lf 7969885250431186681906) (lf 15944730714125)) (node (lf 103916399648923) (lf 9297996768450533867548) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 105013292859412) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 765688909446594572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79187223900077411688054791) (lf 3162467) (lf 1062930883168206868) (lf 79187223900077411688054791)) (node (lf 1368227) (lf 136352529055840) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 1116988373153202222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980582643) (lf 93464864096298) (lf 16980582643) (lf 16980582643))) (node (node (lf 18143082815497) (lf 13086867472) (lf 990910671452045348) (lf 18143082815497)) (node (lf 25841409253391) (lf 1135007169977434128) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960776290452) (lf 105559559356480) (lf 120960776290452) (lf 120960776290452)) (node (lf 14020088513050138345532) (lf 1062972119954849848) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 48929945329673) (lf 107214867333178) (lf 990889780730806320) (lf 48929945329673)) (node (lf 101717107957911) (lf 819738702581776408) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846489067548) (lf 1004403881100640264) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3260681) (lf 1062924286098178056) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 963877534855512118) (lf 8117540271112959230008) (lf 103914386186389)) (node (lf 68723570860085) (lf 1134992876326617116) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 891794096455729172) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 7748461250260765179916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496839159814) (lf 3506545) (lf 93463052107812) (lf 1188963496839159814)) (node (lf 100617059360903) (lf 83568118398992) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 1116994970222805044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130775) (lf 1062972119015325738) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 107213659242520) (lf 1062940778772693030) (lf 10134659219)) (node (lf 35737416622097) (lf 117655261069328) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 117654187327566) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 122609103093828) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349909) (lf 136352529449080) (lf 990895278289027120) (lf 101715631349909)) (node (lf 35737953558553) (lf 9298122867041077215256) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 105012755988492) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 972852292208853000) (lf 3424537) (lf 3424537))) (node (node (lf 8117414155484147122316) (lf 102265521045562) (lf 8707836083671761879100) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 138549740404788) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040960235) (lf 97862910623780) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 7969939272735994298380) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 765693303332306964) (lf 90117)) (node (lf 778273) (lf 1135014320964337722) (lf 972892974139195460) (lf 778273)) (node (lf 1135012671898730652) (lf 1116992774421282870) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943787) (lf 105015977410596) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001325701) (lf 3375481) (lf 1062942977795899428) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 1116976278524854288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 105559559241780) (lf 14698504331) (lf 14698504331)) (node (lf 16577781943) (lf 103358321360944) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 972868784883269670) (lf 14161207443)) (node (lf 7583703057) (lf 1117012562409111568) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061472918) (lf 136347495694414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 118753631862852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 119307817394313) (lf 819750800632234030) (lf 6979878960) (lf 119307817394313)) (node (lf 66524279119897) (lf 83570400690200) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 860280996711710732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 7305577262904345001996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3195219) (lf 7305676346494193844244) (lf 1335435)) (node (lf 1826971) (lf 13087014990) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288176160) (lf 117659019247702) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449731119) (lf 122610311200804) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3408255) (lf 972875381952888868) (lf 13624254603)) (node (lf 837765199679471754) (lf 117659019165712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 138546787385396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17249018041) (lf 129757338239024) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321931657349) (lf 1135014318682636312) (lf 7305739408983605051434) (lf 86321931657349)) (node (lf 1089971177395601554) (lf 837761899868667928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2040025) (lf 1135026961187209306) (lf 2040025) (lf 2040025)) (node (lf 9445859000902036996286) (lf 1062960569982378058) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1116988373153112110) (lf 6936804531906789441586) (lf 10537361555)) (node (lf 1116998273120780440) (lf 864776894657495068) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 945860934504169484) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 6272640659568023879692) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 7305712375291212873748) (lf 10000343173)) (node (lf 6509830161) (lf 1117012562409111587) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 95663954493486) (lf 1663171) (lf 1663171)) (node (lf 8255332403) (lf 1004413778718703654) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 107214061027344) (lf 115454224400420) (lf 5301739535)) (node (lf 3288637453) (lf 6442876944) (lf 3288637453) (lf 3288637453)) (node (lf 133605361377491) (lf 8043645209526441345082) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 1004406083345154104) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 107212853477404) (lf 8707809052178392956970) (lf 12282159239)) (node (lf 11363464596172608667668) (lf 837753097467363352) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9224371956933029675162) (lf 666607518017028104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8707493781512778776584) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 13087146036) (lf 8117540267814424346674) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 1134992876326469660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1941733) (lf 860280997248581652) (lf 1941733) (lf 1941733)) (node (lf 3391797) (lf 76970377740300) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 1062930883168501780) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 138549404860528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 1116988373153349678) (lf 127008023044231) (lf 127008023044231)) (node (lf 2040037) (lf 1004403883382341674) (lf 2040037) (lf 2040037))) (node (node (lf 10035244958226898321416) (lf 10939531280) (lf 129749620686884) (lf 10035244958226898321416)) (node (lf 131403384971431) (lf 105558351282192) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 9150548936441364922432) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249050861) (lf 1004413780195098684) (lf 17249050861) (lf 17249050861))) (node (node (lf 84626873552489231146975240) (lf 117659019796566) (lf 891813885987192880) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 864774697781821464) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 891787499385962504) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 8707628889501600137224) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 107214598438966) (lf 972880879511175228) (lf 103914654638229)) (node (lf 35738221977629) (lf 95668786823214) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 81370840555540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 7748479264659274694668) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 909808493555646484) (lf 155655)) (node (lf 516119) (lf 963877535526600768) (lf 129749620686916) (lf 516119)) (node (lf 516155) (lf 1116994973444538426) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 14965833764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756688309476966532) (lf 3539321) (lf 4563796004) (lf 756688309476966532)) (node (lf 11342758024) (lf 819740897712504848) (lf 11342758024) (lf 11342758024)) (node (lf 1663117) (lf 6443089972) (lf 1663117) (lf 1663117)) (node (lf 66528440295513) (lf 14965833776) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 93463052156970) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 138546787385360) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348761) (lf 981902372954128470) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105567) (lf 12818645060) (lf 2105567) (lf 2105567))) (node (node (lf 7969714099905612644488) (lf 878307492130979886) (lf 972886377069330480) (lf 7969714099905612644488)) (node (lf 106115288719529) (lf 1134990677303492632) (lf 106115288719529) (lf 106115288719529)) (node (lf 942181) (lf 860285394758287372) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 765688905285795852) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 801722100888240148) (lf 7158066364012550996100)) (node (lf 1564815) (lf 138549404860494) (lf 1564815) (lf 1564815)) (node (lf 141300197728417) (lf 119858042503258) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856946281) (lf 129755190755364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3539327) (lf 945857082320945188) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 136350717116432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 864791191529979958) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 105015306387506) (lf 2056315) (lf 2056315))) (node (node (lf 702645114753925252) (lf 89620667072540) (lf 8707691958588081111082) (lf 702645114753925252)) (node (lf 31339638579221) (lf 981877087944785944) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1135043453861691488) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 1062964968028889170) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 107214597963828) (lf 8117396152626348228658) (lf 12550627475)) (node (lf 33539064487979) (lf 85769423585308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 972854491702034444) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 765688905688498188) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 8707691946493453205524) (lf 1006706695)) (node (lf 12953329817) (lf 1135026963804553306) (lf 12953329817) (lf 12953329817)) (node (lf 1459221259480481796) (lf 819750797209681966) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990867) (lf 1004423674323501094) (lf 1990867) (lf 1990867))) (node (node (lf 5301985295) (lf 102265520603152) (lf 129749620391972) (lf 5301985295)) (node (lf 7315267597) (lf 837769590141796368) (lf 7315267597) (lf 7315267597)) (node (lf 14564352149) (lf 9150548933142830039098) (lf 14564352149) (lf 14564352149)) (node (lf 68727732019293) (lf 1004413779926663224) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1253401) (lf 1134996726765027356) (lf 828760191729549360) (lf 1253401)) (node (lf 65424633258023) (lf 981868287690702872) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 122604673597448) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 74770012209160) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 136352529055796) (lf 846777891995222072) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 9150548916650155622428) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 828743701672427540) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 990868890009862156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 846767993437601828) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 702645106632753168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564253833) (lf 837769590141796404) (lf 14564253833) (lf 14564253833)) (node (lf 8121147479) (lf 891817740988891178) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 136350381572112) (lf 8707628905994274553894) (lf 1204243)) (node (lf 1071961176664260774) (lf 105560632983568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 105560633245760) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980484285) (lf 1004423675799896124) (lf 16980484285) (lf 16980484285))) (node (node (lf 84122774184073) (lf 11275075619) (lf 990893079265738800) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 963853888912998424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 1004421473286946824) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 74771354484744) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 1135014320695902262) (lf 8707755018878469062716) (lf 103914386137229)) (node (lf 68723839311901) (lf 105564391079988) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361844068098150) (lf 105014500835364) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473729) (lf 8707709956493916209164) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 81370840072212) (lf 1138821)) (node (lf 1319067) (lf 105564055928896) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 105564391473216) (lf 1564859) (lf 1564859)) (node (lf 8389533805) (lf 122609103093796) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3391869) (lf 118753161773092) (lf 2885787659)) (node (lf 1400875) (lf 85769423388688) (lf 1400875) (lf 1400875)) (node (lf 1810573) (lf 117654187327540) (lf 1810573) (lf 1810573)) (node (lf 13872528070710259286072) (lf 115455096930352) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10182728842672787832836) (lf 963877532842246168) (lf 990885382684278826) (lf 10182728842672787832836)) (node (lf 92487031301390908245950482) (lf 756690509505986584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549291054346977304) (lf 117655261151318) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2056415) (lf 129757338239044) (lf 2056415) (lf 2056415))) (node (node (lf 7969822190145161560200) (lf 981880387217866798) (lf 1062960569982206000) (lf 7969822190145161560200)) (node (lf 136901614297257) (lf 92369446354972) (lf 136901614297257) (lf 136901614297257)) (node (lf 843811) (lf 1004403881369075724) (lf 843811) (lf 843811)) (node (lf 3473695) (lf 846753699786424332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 891794094777827348) (lf 4630585349)) (node (lf 2214830105) (lf 117658683834454) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151776) (lf 11275206752) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926084153393) (lf 860285396503117862) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1140957189) (lf 13087014947) (lf 103358656905252) (lf 1140957189)) (node (lf 7315267627) (lf 837765192095219728) (lf 7315267627) (lf 7315267627)) (node (lf 12470512453668770955282) (lf 100063074959414) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332443) (lf 1004418177570586674) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691175955) (lf 878304192388087836) (lf 891806189405896746) (lf 3691175955)) (node (lf 33538930286629) (lf 1134999475275661336) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398212635) (lf 122606955520042) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969249) (lf 1062970465587028060) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 13086867508) (lf 891810587452407858) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 122604942589964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 7305676342096147333132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 909808493555908628) (lf 4764852231)) (node (lf 319523) (lf 7516979267) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 864786793483468846) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315731) (lf 1062954526560845862) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 105557613084688) (lf 972888576092618788) (lf 9346855575561)) (node (lf 7315365901) (lf 100062001020944) (lf 7315365901) (lf 7315365901)) (node (lf 14832836757) (lf 1116994970223116346) (lf 14832836757) (lf 14832836757)) (node (lf 14020102025499227553852) (lf 1004421476508172344) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 18143619751945) (lf 13087604788) (lf 909824986230177840) (lf 18143619751945)) (node (lf 93696104730989123407855638) (lf 1134990677303001112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 122604673695752) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3490055) (lf 972852292208590856) (lf 3490055) (lf 3490055))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 7969903268128231079992) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 9298140883638609985564) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 105013293121556) (lf 6912794663) (lf 6912794663)) (node (lf 3178809) (lf 8707664920497642422284) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 801734195516096548) (lf 13745036271621)) (node (lf 100616656707719) (lf 819738698689216528) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 1135007169977434164) (lf 58829979639883) (lf 58829979639883)) (node (lf 113038991888536552793096246) (lf 1004421475568648234) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570207763) (lf 734172511369134104) (lf 891803990382477350) (lf 5570207763)) (node (lf 4362477615) (lf 136347495546896) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215052822) (lf 1135012667536048192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056887) (lf 108858027065412) (lf 1056887) (lf 1056887))) (node (node (lf 119307280507017) (lf 11275624560) (lf 891816085010481200) (lf 119307280507017)) (node (lf 35737953558581) (lf 1134990677303214104) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 860268902083624972) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 828737105206640648) (lf 3326229) (lf 3326229))) (node (node (lf 8117288054694580748428) (lf 963877535123947578) (lf 7969939299124273365052) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 11275075636) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 12818186276) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 1062926485121695756) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 8707610881700160389140) (lf 1138823)) (node (lf 1826977) (lf 1135012670153392192) (lf 1826977) (lf 1826977)) (node (lf 35738222010417) (lf 11275206734) (lf 35738222010417) (lf 35738222010417)) (node (lf 138554371817700) (lf 118760074313764) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033517067) (lf 3506557) (lf 828760191729549348) (lf 5033517067)) (node (lf 90068884532267569981440010) (lf 11274715152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028197556295) (lf 119853210615860) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130777) (lf 12818645040) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182836931263069331460) (lf 107212585173016) (lf 6936777505910978658346) (lf 10182836931263069331460)) (node (lf 133603213631667) (lf 702645112269930520) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384921) (lf 9298276023513268551766) (lf 14564384921) (lf 14564384921)) (node (lf 2023615) (lf 1004423676470984774) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 95668451278894) (lf 118754235842608) (lf 3959644179)) (node (lf 136902151184537) (lf 1116985077034582044) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925349) (lf 76972189843468) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 972854491231846412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 990873288056373268) (lf 2483200005)) (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 138549740404848) (lf 581699) (lf 581699)) (node (lf 1990771) (lf 1004406082137194534) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 107212852920336) (lf 990895278289027108) (lf 10537246853)) (node (lf 4093992973) (lf 1116988373152940048) (lf 4093992973) (lf 4093992973)) (node (lf 14430134419) (lf 100063075106870) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 97863514972210) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282175639) (lf 107212853329948) (lf 1062942977796112426) (lf 12282175639)) (node (lf 93089501971846011145191444) (lf 783709904489005080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608357357961242) (lf 122609103093823) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050817) (lf 6272523563778688778248) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237069845) (lf 10939531316) (lf 891810589734125618) (lf 51129237069845)) (node (lf 138001394393267) (lf 9150449837458353291292) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 122605478903828) (lf 7047258149) (lf 7047258149)) (node (lf 3195187) (lf 8707628891700623392780) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 7969885233938512265236) (lf 9597689991)) (node (lf 1400995) (lf 138549404860512) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 963865984212058158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040051) (lf 122606955397162) (lf 2040051) (lf 2040051))) (node (node (lf 26939175837705) (lf 117658683621392) (lf 118754235842596) (lf 26939175837705)) (node (lf 61026049810471) (lf 102261024309264) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 105560633098304) (lf 1761367) (lf 1761367)) (node (lf 14020102025498287898684) (lf 105015977476156) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 48932092846101) (lf 105564391891008) (lf 97863514603568) (lf 48932092846101)) (node (lf 135802102669491) (lf 9150404799263056248856) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810651) (lf 860290892048072712) (lf 1810651) (lf 1810651)) (node (lf 3293449) (lf 8707610875103090622472) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 8707836081472738623544) (lf 103914386186381)) (node (lf 4094124061) (lf 1116978477548830748) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 1004411578487455764) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 828739304229896204) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188963496839159812) (lf 3539313) (lf 891806189405683748) (lf 1188963496839159812)) (node (lf 127005875364007) (lf 963853888912556048) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1135009369000722484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130743) (lf 97860763140144) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 783715955561054232) (lf 7969795171841569341478) (lf 10403094675)) (node (lf 62126769446959) (lf 1117010363385823248) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116066455) (lf 1117010363385823310) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007679) (lf 115461539381316) (lf 1007679) (lf 1007679))) (node (node (lf 119307817394325) (lf 138549740724348) (lf 103361072824368) (lf 119307817394325)) (node (lf 66524816023607) (lf 981868288093667352) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 76972189581324) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 1062924286098735112) (lf 3473689) (lf 3473689))) (node (node (lf 8117414157133615890572) (lf 107214866874426) (lf 8707854098070271393852) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 864791195288076342) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 122607492284452) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 8707809035685718540300) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 81367081975828) (lf 155653)) (node (lf 221207) (lf 105564055650368) (lf 990910671452045380) (lf 221207)) (node (lf 138551150198940) (lf 1135007172930797622) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 103360468844580) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268778629) (lf 3424633) (lf 97859890708516) (lf 10268778629)) (node (lf 101716168335497) (lf 1134990677302771728) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173196812426) (lf 105560632983604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577650871) (lf 105015977410608) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 801734195516145706) (lf 12013756563)) (node (lf 62126769446929) (lf 1135026961187029008) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 138546787385422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 122610042732612) (lf 2105595) (lf 2105595))) (node (node (lf 119309428072601) (lf 878301994572759086) (lf 129749620391984) (lf 119309428072601)) (node (lf 66524816023577) (lf 1116976278525444120) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450662432) (lf 1004396184787566604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3391773) (lf 7748299120674179547148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3227987) (lf 7453250299084138692628) (lf 1597579)) (node (lf 1237135) (lf 10939662414) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268019740704) (lf 117659019378774) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943791) (lf 12818645028) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3441023) (lf 846777889042399268) (lf 11476787339)) (node (lf 1053944579064422562) (lf 119858042454032) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 136347495825460) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16711884985) (lf 1004403883919212594) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537345173) (lf 107213659275292) (lf 7748461266753439596586) (lf 10537345173)) (node (lf 1089973376418857106) (lf 864783497632940056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777817) (lf 9298276025712291807322) (lf 1777817) (lf 1777817)) (node (lf 8658067577) (lf 972892974609006674) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 7305739413381651562546) (lf 10537361547)) (node (lf 1116994424628641944) (lf 963856087936040988) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990887) (lf 945832893937762316) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 747674507178983436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 7748434233061047418900) (lf 10000375941)) (node (lf 6510092321) (lf 1117012565295038554) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 95665028235310) (lf 1728707) (lf 1728707)) (node (lf 7718199347) (lf 1004418176765280294) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 13086654480) (lf 118753161936932) (lf 5301723147)) (node (lf 7315267621) (lf 7516618768) (lf 7315267621) (lf 7315267621)) (node (lf 120410953375891) (lf 9298023806540972556346) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 122607895085112) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 89620667564060) (lf 972870984980430890) (lf 14429642887)) (node (lf 1499191) (lf 864774695634239512) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 666607514862911496) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 136347495333923) (lf 972875383026942002) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 8043744272225569259548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 122605479002132) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 909804095509233676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 765703198936973348) (lf 13355835527)) (node (lf 1368103) (lf 138551552344176) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1116988373153480750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2072805) (lf 860290894329774122) (lf 2072805) (lf 2072805))) (node (node (lf 10035244966473436872716) (lf 13087014928) (lf 765703199339659302) (lf 10035244966473436872716)) (node (lf 131403384971407) (lf 963875879145439248) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 9298122889031309770816) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249050813) (lf 1004418178241675324) (lf 17249050813) (lf 17249050813))) (node (node (lf 84628054252200188107210772) (lf 117660831776854) (lf 909828284765110320) (lf 84628054252200188107210772)) (node (lf 135801968418983) (lf 864774698855563288) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1004411577682149384) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440913) (lf 801715503818473480) (lf 3440913) (lf 3440913))) (node (node (lf 103914654638221) (lf 1116992774085738550) (lf 1062952873400762428) (lf 103914654638221)) (node (lf 68723839311925) (lf 1116988376374771758) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 1062954525352886292) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375425) (lf 7969840193544191967244) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 945837291111481364) (lf 155659)) (node (lf 778263) (lf 981891934036115520) (lf 7969939304621831503942) (lf 778263)) (node (lf 516151) (lf 963875884648546368) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 108864469516324) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3187075) (lf 108856349163556) (lf 1138699)) (node (lf 101166412513416) (lf 864776894657298448) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832722061) (lf 7516831796) (lf 14832722061) (lf 14832722061)) (node (lf 70926621024345) (lf 108858027065392) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1220629) (lf 878307490654584856) (lf 891806189405732906) (lf 1220629)) (node (lf 63225610018867) (lf 136347495825424) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526426882073) (lf 981902374027870294) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105535) (lf 6980100164) (lf 2105535) (lf 2105535))) (node (node (lf 7969822190145161576596) (lf 95668451000366) (lf 990900775847247920) (lf 7969822190145161576596)) (node (lf 106115288719513) (lf 9298275989428408090648) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 801717705861644300) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 76969035464716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3359063) (lf 828743699055116308) (lf 872488965)) (node (lf 1826959) (lf 138551552344142) (lf 1826959) (lf 1826959)) (node (lf 869299194305118368) (lf 119858042634330) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129856913457) (lf 129757338239012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7453250302387237781643) (lf 11275624515) (lf 972878680487821348) (lf 7453250302387237781643)) (node (lf 3288686629) (lf 138549740404752) (lf 3288686629) (lf 3288686629)) (node (lf 12470512453668972421186) (lf 9150449851752004452406) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615723) (lf 97862910771250) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 107212853116956) (lf 846770192997908522) (lf 1237015)) (node (lf 33538661834789) (lf 92369178066968) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398278219) (lf 1135043453861691504) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 1062972121699680338) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 102265520603188) (lf 8707691962986127622194) (lf 14698111123)) (node (lf 67623924949019) (lf 1116978477548339228) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925283) (lf 1004421473555382284) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 6789167508031340363788) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 7305757411287486660628) (lf 1543577607)) (node (lf 105563922071704) (lf 1135026965952036954) (lf 105563922071704) (lf 105563922071704)) (node (lf 1459221259480481796) (lf 9150404811357684154414) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990835) (lf 105014501376038) (lf 1990835) (lf 1990835))) (node (node (lf 11745222795) (lf 107214866432016) (lf 909835981346619428) (lf 11745222795)) (node (lf 4093943821) (lf 864791188308672528) (lf 4093943821) (lf 4093943821)) (node (lf 1810643) (lf 9150566947541339553850) (lf 1810643) (lf 1810643)) (node (lf 70926889492573) (lf 1004418177973239864) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 846774590507466800) (lf 13745439023113)) (node (lf 65424633258007) (lf 83569326587928) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555816989) (lf 1004393985495842824) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 828737101985251336) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 138549404860468) (lf 8707709980683172020280) (lf 85837127537679366701088780)) (node (lf 35738222026805) (lf 9298122869240100470812) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 1004403881905946644) (lf 7047274535) (lf 7047274535)) (node (lf 3473719) (lf 76972793659404) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 972868784883023908) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 92369177477136) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777801) (lf 864791188308672564) (lf 1777801) (lf 1777801)) (node (lf 8121147447) (lf 1004411579963850794) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 136352529055760) (lf 801731996492890150) (lf 1543675923)) (node (lf 1071961176664260750) (lf 1116998268757737488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003799) (lf 1116998268757999680) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980353213) (lf 105015977771068) (lf 16980353213) (lf 16980353213))) (node (node (lf 101715094462613) (lf 11275624544) (lf 101162049536048) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 83569326800920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 74773770788872) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 972852292208689160) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730837) (lf 864793393975787578) (lf 7748542341442337062972) (lf 121508719730837)) (node (lf 4094074909) (lf 11274928180) (lf 4094074909) (lf 4094074909)) (node (lf 1621361844068098148) (lf 122606686879780) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506497) (lf 891789696731480076) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1062930883167944724) (lf 1204357)) (node (lf 1319063) (lf 107215269527616) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 1116998271979421760) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 115461539381284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3416479) (lf 120952453464100) (lf 5033271307)) (node (lf 3959808043) (lf 1116978477548142608) (lf 3959808043) (lf 3959808043)) (node (lf 1941645) (lf 117655261069364) (lf 1941645) (lf 1941645)) (node (lf 13872496543862660726840) (lf 122609640030256) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10182836931263069331474) (lf 981891931351760920) (lf 93465468076074) (lf 10182836931263069331474)) (node (lf 92487031319405306755432466) (lf 702645108243398680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486510616) (lf 1117010363385905238) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056383) (lf 1004413780866187334) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 981891932828155950) (lf 972892974139195440) (lf 1269787)) (node (lf 136901614297241) (lf 981877088213221404) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 860290892316508172) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 76970377641996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 909808493555744788) (lf 1409392645)) (node (lf 2214830097) (lf 117660831318102) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 136350717116512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132323242088) (lf 1004400584578973734) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946296333) (lf 89620398407696) (lf 891816085010481188) (lf 1946296333)) (node (lf 4093992997) (lf 864786790262095888) (lf 4093992997) (lf 4093992997)) (node (lf 102158438020456222074355730) (lf 963870383332311094) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 972875382422962226) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 945849385739649066) (lf 5838921751)) (node (lf 33538930286613) (lf 783709901536215064) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626206978075) (lf 14965792816) (lf 67626206978075) (lf 67626206978075)) (node (lf 8657969217) (lf 1062972122370768988) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 117660831105076) (lf 945853783786160178) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 8043618171436002656284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1062954524816015372) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7748398199865981878284) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 972858889278619668) (lf 4764917767)) (node (lf 352291) (lf 13087146080) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 9150449847353957941294) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846315699) (lf 1062972118746890278) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854093) (lf 107215269134352) (lf 972892974139195428) (lf 26939175854093)) (node (lf 1433647) (lf 100063074762768) (lf 1433647) (lf 1433647)) (node (lf 1777813) (lf 1135009369001033786) (lf 1777813) (lf 1777813)) (node (lf 14020102025499227422780) (lf 1004423675531460664) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 48930482233365) (lf 107214598897718) (lf 945853783786012720) (lf 48930482233365)) (node (lf 93696104730989123407757334) (lf 7084369463003828371480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 801715506838388744) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3178761) (lf 990866690986508296) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 878307492667850806) (lf 7969939296925250109496) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 85769423945756) (lf 4094124085) (lf 4094124085)) (node (lf 16040911047) (lf 81370236354580) (lf 16040911047) (lf 16040911047)) (node (lf 3211577) (lf 6936804511016068513804) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188959098322862084) (lf 3457393) (lf 828755793682972708) (lf 1188959098322862084)) (node (lf 127005875314855) (lf 837753097467133968) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 864793387331960884) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130803) (lf 1004423674591936554) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 878287699444989976) (lf 945847186716229670) (lf 3422773267)) (node (lf 3288719377) (lf 138546787237904) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415255) (lf 9298276011418640646208) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056863) (lf 122608834625604) (lf 1056863) (lf 1056863))) (node (node (lf 119309428007063) (lf 13087604848) (lf 909830483788398640) (lf 119309428007063)) (node (lf 31339772813337) (lf 8043744270026546003992) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 666609717040283660) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 8707691939896383438856) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939732) (lf 102265520914490) (lf 8707809062073997606972) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 11275206708) (lf 106115557187741) (lf 106115557187741)) (node (lf 8255266891) (lf 14965669924) (lf 8255266891) (lf 8255266891)) (node (lf 3195205) (lf 8707754992490189996044) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 765693303735009300) (lf 1204359)) (node (lf 1269911) (lf 1135014321366990912) (lf 1269911) (lf 1269911)) (node (lf 96716463925156082222497824) (lf 136350717116494) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1957999) (lf 118753631862820) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3539325) (lf 846774590507466788) (lf 9597722763)) (node (lf 102816082649227) (lf 100066832859152) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 1117012562409111604) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130745) (lf 14966128688) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321931657363) (lf 1116982327987077144) (lf 7748434245155675324458) (lf 86321931657363)) (node (lf 133603213598867) (lf 9297861658262689251352) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711885015) (lf 119854284406874) (lf 16711885015) (lf 16711885015)) (node (lf 1958111) (lf 1062972120894373958) (lf 1958111) (lf 1958111))) (node (node (lf 6107127827) (lf 107214061568046) (lf 1062968266563715120) (lf 6107127827)) (node (lf 136901614182553) (lf 1134999475544096796) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990885) (lf 122604942295052) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 990868890009763852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 81370840170516) (lf 4630683653)) (node (lf 4362346521) (lf 119859854442586) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 1135043456814514296) (lf 614467) (lf 614467)) (node (lf 7986896979) (lf 105014501081126) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771370446980) (lf 11275624464) (lf 103361072824356) (lf 85771370446980)) (node (lf 7315365931) (lf 1135002771930857488) (lf 7315365931) (lf 7315365931)) (node (lf 16309248211) (lf 1116992771199860790) (lf 16309248211) (lf 16309248211)) (node (lf 16980598971) (lf 1062954527366152242) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 7969885246033140170794) (lf 14429659287)) (node (lf 11363464596172608782372) (lf 783709905562746904) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 138003407855819) (lf 122610311200831) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018049) (lf 630578717843881992) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237069837) (lf 13087014964) (lf 7969903264829696196658) (lf 51129237069837)) (node (lf 103916399583387) (lf 9298023790048298139676) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 860278798225293332) (lf 7315693637) (lf 7315693637)) (node (lf 3309875) (lf 801717702841729036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 972858890352525332) (lf 10134560903)) (node (lf 1466531) (lf 138551552344160) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 9150548926545760272430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2072819) (lf 860285396771553322) (lf 2072819) (lf 2072819))) (node (node (lf 26940249612297) (lf 117660831105040) (lf 1062968266563715108) (lf 26940249612297)) (node (lf 91277957943850287122169870) (lf 102262098051088) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 1116998268757852224) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599021) (lf 122608163520572) (lf 16980599021) (lf 16980599021))) (node (node (lf 48930482233353) (lf 107215269986368) (lf 1062947375842476080) (lf 48930482233353)) (node (lf 101717107859607) (lf 8043618169236979400728) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 1004406080123928584) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 765686706665242632) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 100066497658934) (lf 1062950674377801784) (lf 121506572230797)) (node (lf 8389107771) (lf 1134992876326748188) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 8707691942095406694412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 945849385739436068) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 981868287690473488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 105558351282228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880279) (lf 122607492284464) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 878297595049787416) (lf 6936804525309719674918) (lf 12013707411)) (node (lf 62125695688721) (lf 1135024762163740688) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571270) (lf 119853210615886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974959) (lf 115455096930372) (lf 974959) (lf 974959))) (node (node (lf 101715094446217) (lf 138551552704636) (lf 1062952873400696880) (lf 101715094446217)) (node (lf 66524279136281) (lf 981868289167409176) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555800609) (lf 122604942032908) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490073) (lf 666609713080860684) (lf 3490073) (lf 3490073))) (node (node (lf 270363) (lf 1116994973108994106) (lf 1062952873401057340) (lf 270363)) (node (lf 105565801365660) (lf 963870387090407478) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906726091) (lf 105015708942372) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 8117540246923703418892) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 846758097832935444) (lf 286725)) (node (lf 221199) (lf 107215269249088) (lf 118754235842628) (lf 221199)) (node (lf 138551351550108) (lf 102265856458810) (lf 138551351550108) (lf 138551351550108)) (node (lf 16846250155) (lf 122608163455012) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 3449251) (lf 101158828245028) (lf 11342520453)) (node (lf 101166412513416) (lf 92369445945360) (lf 101166412513416) (lf 101166412513416)) (node (lf 1810635) (lf 1116998268757737524) (lf 1810635) (lf 1810635)) (node (lf 9150697582724241866934) (lf 122608163455024) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 837759151089598488) (lf 828755793683021866) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 7516979216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 136347495825486) (lf 1777753) (lf 1777753)) (node (lf 2105591) (lf 120959097602116) (lf 2105591) (lf 2105591))) (node (node (lf 119309428007049) (lf 837765199141748782) (lf 909835981346619440) (lf 119309428007049)) (node (lf 11511308769138242404404) (lf 1134990677303361560) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 843877) (lf 105012756086796) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 8707529812508821061644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3277139) (lf 7748398204264028389396) (lf 1335443)) (node (lf 1564823) (lf 13087146062) (lf 1564823) (lf 1564823)) (node (lf 106115557171361) (lf 1117010366607327318) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911023) (lf 6980100132) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3473791) (lf 101159633616932) (lf 13624270987)) (node (lf 1053937981793255562) (lf 11275075600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 138546787516468) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 860290894866645042) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268876933) (lf 783715955829489692) (lf 7969822195638356869162) (lf 10268876933)) (node (lf 33538930286643) (lf 92369177919512) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711884953) (lf 136347495825504) (lf 16711884953) (lf 16711884953)) (node (lf 8658067569) (lf 1004421478253002834) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 1135002774548742190) (lf 7748461271151486107698) (lf 12550643867)) (node (lf 1116998273120665752) (lf 981870486713958428) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 6936723446222775697420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 81373256810629) (lf 3277149) (lf 7969795161945964691476) (lf 81373256810629)) (node (lf 10805813401) (lf 1117012562409111619) (lf 10805813401) (lf 10805813401)) (node (lf 178127595151426) (lf 1116988373152989230) (lf 178127595151426) (lf 178127595151426)) (node (lf 2023667) (lf 972868785353195558) (lf 2023667) (lf 2023667))) (node (node (lf 3154239495) (lf 100066497314832) (lf 120952453627940) (lf 3154239495)) (node (lf 4094042125) (lf 136347495333904) (lf 4094042125) (lf 4094042125)) (node (lf 8929206034056095482002) (lf 102261024473146) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 1004411580903374904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 107212853608476) (lf 8707836073776157229098) (lf 14429905047)) (node (lf 31339772796967) (lf 83568118628376) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 105012487553032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 8707529810309797806088) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 136350381572148) (lf 8707836078174203740210) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 963856088607408156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 860285395295158292) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 945832893065068556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 91262686642212) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 1135043456478969976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1777863) (lf 1135002771931398190) (lf 1777863) (lf 1777863)) (node (lf 138555110080740) (lf 105014769516586) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10035244966473436872712) (lf 10939662352) (lf 6936741474914936373286) (lf 10035244966473436872712)) (node (lf 131403384938639) (lf 981890277923356688) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 981890279399964736) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224653501) (lf 1004421476776607804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84628054252200188107210760) (lf 119858043052122) (lf 945857082320945200) (lf 84628054252200188107210760)) (node (lf 7010591510958326464662) (lf 9150449835259330035736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072797) (lf 945830694914506760) (lf 2072797) (lf 2072797)) (node (lf 3457297) (lf 828737101985349640) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 1116999922186387510) (lf 7453376421863937851452) (lf 121506840682637)) (node (lf 4362575901) (lf 100066832859188) (lf 4362575901) (lf 4362575901)) (node (lf 1621357445551800420) (lf 1062930883168428052) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408193) (lf 8117414146134136815628) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 972858889278357524) (lf 77978150488493595035746308)) (node (lf 778255) (lf 105564055797824) (lf 972892975212986450) (lf 778255)) (node (lf 516143) (lf 981890283158061120) (lf 516143) (lf 516143)) (node (lf 7584194667) (lf 122608834625572) (lf 7584194667) (lf 7584194667))) (node (node (lf 1006739467) (lf 3219847) (lf 111055640854564) (lf 1006739467)) (node (lf 101166412513416) (lf 981870486713761808) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906463885) (lf 136347495546932) (lf 15906463885) (lf 15906463885)) (node (lf 66527500640313) (lf 122608834625584) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29139004497941) (lf 107212584894488) (lf 909820588183650346) (lf 29139004497941)) (node (lf 63225878454323) (lf 138546787516432) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056439) (lf 129755190755396) (lf 2056439) (lf 2056439))) (node (node (lf 7969822186296669536392) (lf 107214061289518) (lf 1062958370958917680) (lf 7969822186296669536392)) (node (lf 136902151184567) (lf 92369446141980) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 801717702841630732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 846758097833033748) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 1117012565630582874) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70926084186217) (lf 1004396186532397094) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 13086654499) (lf 101162049536036) (lf 1155085)) (node (lf 4094042155) (lf 95661001654288) (lf 4094042155) (lf 4094042155)) (node (lf 12470404365078690807826) (lf 9298023804341949300790) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615707) (lf 122607492431922) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 878301993364799516) (lf 8117414162626811232298) (lf 3691192343)) (node (lf 33538661834773) (lf 92369178198040) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278171) (lf 14965792804) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658034785) (lf 118754235899992) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 105564055535668) (lf 7969840214434912895026) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 1134992876326256668) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 6936741460621285212172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 7969840197942238478356) (lf 2617319431)) (node (lf 1335331) (lf 7516979235) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 837765195719196718) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880275) (lf 91266445205542) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 105557411520528) (lf 972886377069330468) (lf 11745222791)) (node (lf 7315365925) (lf 100060793061392) (lf 7315365925) (lf 7315365925)) (node (lf 1728661) (lf 9298140900131284402234) (lf 1728661) (lf 1728661)) (node (lf 68726792364093) (lf 972882535221231672) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945346069) (lf 95668787241006) (lf 97861098684464) (lf 48929945346069)) (node (lf 65424633159703) (lf 83570400329752) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 860280996443275272) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 846751500763168776) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 138551552344116) (lf 972878680487919672) (lf 85837127663781805736280084)) (node (lf 4362575931) (lf 981870488190664732) (lf 4362575931) (lf 4362575931)) (node (lf 7986798663) (lf 860290892853379092) (lf 7986798663) (lf 7986798663)) (node (lf 3506487) (lf 1062926485121531916) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1062940778772611108) (lf 1122313)) (node (lf 96218610196615) (lf 783709901133381648) (lf 96218610196615) (lf 96218610196615)) (node (lf 14497136776) (lf 100063074762804) (lf 14497136776) (lf 14497136776)) (node (lf 7986798647) (lf 1004413778987139114) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 138549404860432) (lf 828753594659766310) (lf 1812111379)) (node (lf 1071961176664227982) (lf 1135012667535654928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1135012667535917120) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104127525053) (lf 1062954528037240892) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 119307280507029) (lf 11275075651) (lf 1062950674377408560) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 83570400542744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1062954524547579912) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1062924286098276360) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730829) (lf 878307492936286266) (lf 7969903270327254335548) (lf 121508719730829)) (node (lf 8389107765) (lf 117659019165748) (lf 8389107765) (lf 8389107765)) (node (lf 1925227) (lf 105014769303588) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 945832893065232396) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 747678905225494548) (lf 1335429)) (node (lf 1319055) (lf 1116998271643877440) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 1135012670488936512) (lf 1564847) (lf 1564847)) (node (lf 16980484331) (lf 115455096930340) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885804043) (lf 3441021) (lf 6979715108) (lf 2885804043)) (node (lf 3154468875) (lf 1134992876326060048) (lf 3154468875) (lf 3154468875)) (node (lf 15906611341) (lf 1117010363385823284) (lf 15906611341) (lf 15906611341)) (node (lf 113643749955258445145505848) (lf 122610042732592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182836929063844724740) (lf 107212585041944) (lf 1062942977795948586) (lf 10182836929063844724740)) (node (lf 92487031319406406267060242) (lf 8043483061248158040088) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1777879) (lf 1135024762163822678) (lf 1777879) (lf 1777879)) (node (lf 2023663) (lf 1004418178912763974) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 95668451147822) (lf 1062964968028782640) (lf 3959660571)) (node (lf 106115288604825) (lf 92369446502428) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 1004406080392364044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 891789696731217932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 945837291111579668) (lf 2483134469)) (node (lf 4362346525) (lf 1117010366271782998) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 138549740404832) (lf 1597507) (lf 1597507)) (node (lf 13577380161132323242032) (lf 1004403883113906214) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9887580933094851559428) (lf 107212584452112) (lf 909830483788398628) (lf 9887580933094851559428)) (node (lf 2885984269) (lf 95663954444304) (lf 2885984269) (lf 2885984269)) (node (lf 14698602707) (lf 9150548930943806783542) (lf 14698602707) (lf 14698602707)) (node (lf 16980599027) (lf 1004421476105519154) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 878307490923020316) (lf 972870983906525226) (lf 10268893331)) (node (lf 31339638464533) (lf 7084333434206809341976) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033349713947) (lf 122607895044152) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657838145) (lf 129757338239080) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 119857706909748) (lf 972875381953036338) (lf 1286173)) (node (lf 103916399648939) (lf 9150422815860589019164) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437)) (node (lf 3326257) (lf 7969759128750899150860) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 990873288056537108) (lf 4765048839)) (node (lf 417827) (lf 136350381572192) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 9298023799943902789678) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 105014769352746) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 10939383824) (lf 1062964968028782628) (lf 26939175854089)) (node (lf 26941189349415) (lf 1116992771199516688) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810581) (lf 1116994970223247418) (lf 1810581) (lf 1810581)) (node (lf 114852675792889672121417788) (lf 101162049855544) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 102265857007674) (lf 972875381952888880) (lf 31337759285257)) (node (lf 101717107957927) (lf 7896026202248525037592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716380) (lf 1004400582565707784) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3211529) (lf 74773770305544) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 963870386754863158) (lf 8707809059874974351416) (lf 86322065875085)) (node (lf 33539064504349) (lf 1116978477548699676) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 122605479165972) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 7305739392490930634764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 846770192460890148) (lf 1188963496369373188)) (node (lf 127004935774343) (lf 864774695634010128) (lf 127004935774343) (lf 127004935774343)) (node (lf 12175328519692063694914) (lf 102261024309300) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130791) (lf 105014769811498) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 92369916723224) (lf 972868784883105830) (lf 5570453523)) (node (lf 7583703087) (lf 117654187327504) (lf 7583703087) (lf 7583703087)) (node (lf 135804116164807) (lf 981902372551442510) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 111057050353732) (lf 1007735) (lf 1007735))) (node (node (lf 88520954912905) (lf 136350717468792) (lf 972880879511109680) (lf 88520954912905)) (node (lf 66524279136309) (lf 963853890657894424) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1004384090159480844) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 8707709954294892953608) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 107214866743354) (lf 8117540273311982485564) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 136350717116468) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 105015306240036) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 7969903243938975268876) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 6789167512429386874900) (lf 1597575)) (node (lf 1269903) (lf 117660831105102) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241712) (lf 138549740404814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584211023) (lf 122610042732580) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3359103) (lf 891810587452260388) (lf 10403029131)) (node (lf 129205167055019) (lf 102265856147472) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339946054) (lf 7516979252) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905775325369) (lf 129749620351024) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268876947) (lf 1116999920173121560) (lf 8707664936990316838954) (lf 10268876947)) (node (lf 837769598262853778) (lf 92369177706520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564384921) (lf 1117012562409160794) (lf 14564384921) (lf 14564384921)) (node (lf 1958079) (lf 945866978798223434) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 1116988373152940067) (lf 1062970465587003440) (lf 6107389979)) (node (lf 864792845495894168) (lf 783712104586002460) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876163) (lf 891789698409218060) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 76972793561100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 1062930883168043028) (lf 4630814725)) (node (lf 6509830169) (lf 119857707090010) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 837765192095268910) (lf 680003) (lf 680003)) (node (lf 7986896947) (lf 122606687125542) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 13087604752) (lf 1062952873400696868) (lf 1171471)) (node (lf 7315218445) (lf 100059182432272) (lf 7315218445) (lf 7315218445)) (node (lf 14698569875) (lf 1116992771199991862) (lf 14698569875) (lf 14698569875)) (node (lf 16846315739) (lf 1062972119552196658) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 8707755008982864412714) (lf 12282159251)) (node (lf 11363464596172608782356) (lf 9150368770466037219352) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956933029675210) (lf 630578720997998600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304157634752) (lf 6936606350433440595976) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 18143888187405) (lf 7516618787) (lf 7969939293626715226162) (lf 18143888187405)) (node (lf 138001394393259) (lf 85768350056476) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 747678908379611156) (lf 7315693605) (lf 7315693605)) (node (lf 3326259) (lf 828739301008605196) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8707836061681529323540) (lf 11208302727)) (node (lf 3557072901) (lf 136350381572208) (lf 3557072901) (lf 3557072901)) (node (lf 15503909063) (lf 9150566940944269787182) (lf 15503909063) (lf 15503909063)) (node (lf 16980582629) (lf 1004400584847409194) (lf 16980582629) (lf 16980582629))) (node (node (lf 82208726765350394861289480) (lf 119857706909712) (lf 120953259130916) (lf 82208726765350394861289480)) (node (lf 91277957943850287122137102) (lf 1116994970222805008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254355) (lf 963875879816708160) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980598973) (lf 891817742196850748) (lf 16980598973) (lf 16980598973))) (node (node (lf 48932092911641) (lf 11275624526) (lf 846777889042399280) (lf 48932092911641)) (node (lf 135802102669479) (lf 9150422813661565763608) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 74773166587912) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 8117333079141820743688) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 107214598307894) (lf 891816085010546748) (lf 121508719730843)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 972858889748545556) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506491) (lf 846753700323491852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778631) (lf 3277175) (lf 972870983906312228) (lf 10268778631)) (node (lf 8486285992611741450374) (lf 83569326358544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 963875879145439284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880247) (lf 105015708942384) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 89620398637080) (lf 8707691956389057855526) (lf 14161191059)) (node (lf 4362477585) (lf 119853210615824) (lf 4362477585) (lf 4362477585)) (node (lf 8191327264458147414166) (lf 1117012562409111630) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974943) (lf 122609640030276) (lf 974943) (lf 974943))) (node (node (lf 119309428007061) (lf 95668450787374) (lf 118753161936944) (lf 119309428007061)) (node (lf 35737953542169) (lf 9150566928849641881624) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695256) (lf 860278797688422412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522841) (lf 6272559594774731063308) (lf 3522841) (lf 3522841))) (node (node (lf 270359) (lf 1116999922454822970) (lf 972886377069330500) (lf 270359)) (node (lf 138551351550138) (lf 100066833203254) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906726059) (lf 122607894986788) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 8707836057283482812428) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa02141c25905050aa612d82a8a46f029491b431f84ba0c7a191c25d0645131e22284c684fb096413e45058af61412281c57b0a0514062bd850086cf10541b3436b882a0daa921c41324850c8612e8320864b097419242ab84b60aaa232c44108c913f62bd84fc89ff15ec27f442f882210ba218c411086110b6208842c8a8f15e42a345438af2150a2a0c5790a8115162bc8544a65f1104997532b872a4caa97ac25b25e94b2e12492caa4ef15ec93b41fb84ba07ea93dc41524f54d4693b927b097612e4192534f82ca4d364278779910e1de2176c27d0502175c176534ba48a11ba9a4c12503154d1e17480cf01151e3e3c78210a68b00f4227534382324d06969844ea67f03cc226533d8b4a199a99dc7cf1063215441847cb910e1f2a99cc063045d4cde292818ea66b09242195333849610ca949c05f25254cc639182e7045d4cbe03585dd08c94cb606780cd00554cae20a867b02760daa994d03b22f2070c7e543d1846e0f440cb81cea64f08e442b81cf0f171fc43c5532585fe0c0455453238d7a0f0a2c2c5710b094c8620a813b06cd4c7e0d1802aa63b213c442c88711094c6e02f804301154c663dc87f2889b10e401e811725a6113298bc57b0d02117c2815315888618242d943c588260f12989c213043a0622988c05f01154c3e9818247043a07d2986c019003e022a985d305260d4c2600e808aa60f017c14053058bb6175c391431384ae0c4a981c24703114c0616482d31f194bfe35e83c4a5fb1cec21852fb8b9601442f4807724bb219c3adc8490eb51eae92e87aa8ba3030416f434b8ba218fc1a5859704d61d4443043c788260f1a97cc4130d7a0f1a97bc1a703ed4bd630480ab05514bce39286d485df105c17752f18822092421652efa5de3eec7d782b31fd53eee90c82af1f754bbe7d58fc1057a3f3a976c5b90bd14bae17592e98c4e18942d952e789ba1452972c46508dd31b658480b517ad2f2e5e580b515f52d562dc844c96832d545a092e518da0e1463852e586f20df46434b4196aa2d445a0837b16894b8e38787050d514b8639386d4a5bf04f428052dd8826192432683c8889700e422552db842608740c547fb90921fea96cc213043a06423b8c8490ee14b5e12e813902020a042d28322a5ab170c3758666a5a71ff43b9c7e30ee51b1e2cd859d0d8d49162ee9244a5a3153459552cf8e761bc2966c621081e0bf406082dc90e3224c44a8870a5970fec39d843288471ca4204824507d2108a964c6210c2618da963c72b08414b162b887330b054b0e21c844b8b7a112a960c4410af611923dcc88d0f71064e818815922fd063e0c7821503254afe08484c686a710341a947578eae1fd2951c40925454af6019844aa57711040328464a57300ac0d1822ea56f1f9495ac8a10f554ace4268785912a1e12958c24b255f04f40c852ad8e6615c430f84a50c721ae692e88148d6f1ae435b85b284ff096413f524584b2491221ac4110e7a0e3c21a52ab882210d2954c20701c94a9e35f84bd0a854a963f6885390aa214a951c24508494a8602280f900554a7e09d824b071a064294ec6b5033e0eca0fdc65702120c8a0fcc1f9042607ea94dc5bb04c54a662e9805708b54a5e3cd8757911e1d5a94ac619080d4a4e035846ea5231d0c3f944478872111a227c439089d4a3e125818ca51b091c0c6528b8c62179a944c1eb01794a1e05e81d703c208ba942c05d00b600449409283877a08ba435c87d10d54a060f280bca4ff076c117527da24e0ab48b4527b8d0a051c1b5480b901622343f9527982ee05ac11752778d0a051c2805275847208442c0878d1142212a939c11924e31e743b7c86d0edd49be108883f112a1e3a936c77d10aa2222935c217042a0bbc38b836ca4d31aec2a15267a4ce0b141618f42a4cf3ce41658f58a4cb028405e5263a4c605e4095526381f208bc0b6812a81f716cc31486490e4503e607d80f9045d496e27d86868f47496c3d15261882e0bb23d3c1d703c202e43d3525f80d200aa919c25d24651e9e926822e8ea31d443d348079092201a92ec8a110dd1ffe446880a8e871d0c3ff4007800e00042e68268a4b7223443147a9911a1ea2406c8011019209e09e822e8e931d2441352598b961162432c5e90e8b1d1443248018e8a2002409c02d1f290ba620b82e88e9b1d344095257911a1e8a92ac7290e661852929c5cd0bd14946074924f90a21d9e43b8766a49b05040a2802a8287050c09f802aa49704e409b802a8867104421952498d7606a42a1524781820be4073524580d60a02921c3f5049210ca920c7d71142224291fc409084532b607e832296b72d6c1c0837318052d6e60a837717f52d565ad8cad07060ddc5aa4cad96b632b41ba8b6696b70e041b9837f16b548f691d8fab05a2445a91dc2c505860ab47dd52399f1a426415f9070a46f096417082a2a46b437484982cb1f3548ce07e864d064548c610a821d03ed48be12c801f0b4e0a0a916c217043e07da915c357074548a612c85a506360a0a913c70d0e0a069c1e25225933a488650a88d505fa262a4ced221133a0be4474522386fe0e0448f522185f60c14461521f8e1a1c2c90ec06300ce08ba90dc70b0e0a06cc2a144498872112290cc2d305920af47d552178b6216bc04080870055485615e82c9059e41c2909c2450841) (ReplayFast.packedGroup 6 0x1ccc2b8861f01864a1c31b80b3016221e44378769103a084442d80e7094a066c338866f00e2003c404845aa7cb16149a68166a7c71c1438485450a864bd425f932d24c14f8605d812903e54d66399935926a54f5605a93d4a7870ba41778625055103b66508ac7194a2eb405a823507960c0c39980ed190e4df69a893bc81db4f0c5d683cb1076153464e86bb0a920c0c9be80b517ee0fdc9e28c7916a2102c0cb80eca7bf17049eec03f27b7111c13193718f421ff2076c23526e2323c03980eca7b303a49ebd24f0b094f5618180c1052a039496693d3a56a1d829bed3c30e764df29e8c22503114f3e210936b02cd4f360a1836ca797032c25253c98aa220ea9e1cca9175a32849e18ca4a78f1b142a353c584960e5c95553c38aa20f2c563883b84720c0c05a935310762144103876701c94f061829378a6e7187c9b953bf85f203049ded23f270a039218ec6c103560c741e453918c420bec9c893bba6da18da9dcc1b30a894ede36b93b58f1622729d9c19f0d6a0ed27dbcfb705a2451a9d8c217044a062a9d7c13b06d94eb602f827ea1cb0ae487253aba6b2160a954d2a903a14ea69c2923ea74f11449d2c06f08dd4e8e5638c8f0486030c30f863710f2214c40e8583094615242a58471193a4e860d48544a6fb0f2c5d68c8727221fb43b48239158e323c06180b501c920ee11c937c81db08e439985710186187c07287610ec61d9c40a874f0f0a214425281cb0b0a053c07684e50a2a045c3b9883aa73f091c09281f2a73b32a43938613273718dc30f8c8ea6ff187c9bf84a2a6d31ac444a8621052a21bc95a87d726d20a6a9ccc1b3272f1b142a253958e2e140a9c9c3b5052649829c8c237271f1cd491f538d8dae1be431b538b88e24e263068498a70f039c9c2c7690fd94e0e2bd84b724914e0639b923ea6ff11c424c537da6a64dee95981d0a6f31cdc9ba923ea6ef063c09d83a0a6eb4a942c153738186128a9b8cca5191e1ccc061861f01ce1d843b3881510a2128c2c284710a1614fc25b8c96a6df327435d8544a6db1fbc43d5365a6ca16129b5c77d0fd94da610383b4a6cf160c9b2c85310f14d8e40a8760a6c31d243fc535f81861d3a9aec8710dad4d6e1128190a6b31b5c9abc86d10994d460618c8ea663113c985c7fb0f214c068b79107057e3efa975c85b10954b5e0d48c9ca593092495552c780b60174117474b8e961e4295ec24b255549469289352a537084442f528781ca18dc3b5887aa50b006c0455281848e49d62929348a4d702e401552598186039a923c8750c6d484e3f088569f77042432b83248f4f15ec3d34b55882a4d42455c417266122a60229286914f15c493a48a580364a12176c25905d90d2e129834a9147105c97548a184b24c2a44fc2c71f75225639392c8912700cc5aa488f859e4c022e8c40f0ba1223609d92d6910f1024963488188724af243ec21924d521de21d925890ab094494d442580824a0216ec40908490a6e20782dc84ab095414d447f887a11fa424c241248d160e2b8858288ab10ec22a445b8876116a1aac40d06a909ae129826a84cf094c133426984a609a216fc40f05bd11ee21e847a86a310341a843b188160ec2131c25104c50c5e12b8316862b095c18a48418812484a210c4090841107e204841e883b102420e47f1807a1122258c43f0961115e21d845688b310ec22c445d88761172256c43f095912d621f84b4895f10fc25744a38aee128a3c0c7f10f011fbe3f887ee8fc31fc43f047d18fe21f423d9c7f10f651dfe3f8877e8ed71fc43b5421190aa084202cc85500b11e2642a8788903b215440e47e390aa21023b4c8550ed11df642a877c801f1f8c00747b78fc61eda3d0c7e30f411d7e3f1875e8ebb1f8c3ae47bf8fc61efa3a5c8490e9520a6424882890eb21dc43a481b90ee206a3d7c8770f5d1f1644387c4905f221c417486d912a224a41fc895107d1f6644a87d88f8722543e1485b9142216a3a7c8a10e9d20f6450883c905b22844164815914220523ebc8a10fad1f1e45087c68ce721b4339484790da211a41cc86d1071068643e81a0908b21f4422480f90fa203a41bc88f106d1f5644787d48f2b22343ca4741911a1d02410c88d10411c0e453870290ff22ac381486191461c0a42fc8a90e052176452870290b7227c381467390fe19ca42cc8810ce5165e42e85968f2f216c2cb479590b2165a3c9c8610b2d1e4642f859684231e54108478d8f2608423c0c79704211d4e3c882108e9f1e3410841a18f02068202cc75300b1003e3a7800e8e971d2c00747478e8e003a3a0c741001d4d5611c85710b06213444a88930d621b521d7c40b075d0ece20583b2876b102c1da453b8ae614ea278c57509e113ce2ba84f2894315dc250449f8aee127a252c577094911e621e847888fb10f423e4477887a11da259c43f096516062b885808aff15c42bf532388264c8a934c57924d14bf620892fca60f096498352df8af64b7a98ac25b26294bfe20992fea6a7090c96252a38e6e4a8a95fc657257d4a76205929ca53310ec94c52a78af24a9a924c56524910bae20b82ea85e3105c17842a384b60a8a153c25b054d0a9612d82a48a7f15e429f448588861212656c25d19590da620a836886db10541b6436f882a0dba1e4c41307910f0e20983c28783104c1e0428184b2)) (q (ReplayFast.packedGroup 6 0x13be9db854f0e4e08d40768cd3032e1ac4a108d030186187c68a84ef0ec231b407244ef8aee102c3eb88150e9e216c1da83b30946129404d85f7061e13bc2e7847d0e9a2162a10d421197a340c061861f1a294ede18193b718da3f2c3098495233d4ede2ad8d1f03321abc9db5429864a0daaa13c06f01cd5096061861f08e2128c40f8c6d0ed60392a11d36301cd508617e8c35283a318a68ac57708160c2c1d987df0fb220741088861094a04b409781350cd211445c28d150a36140aa0fc6b10d5e3332a0ec38b25562ede3838709176d4ede39382350c2602d49db541ba76a0742a0cc7890fbd1eb63ec87aca7d3188413285d0a76f4edc0e853598d72349a923c61306061ca49a9935910a21be492353c990a221d444ac2f711294e362dc844ea6ab01149325337816a0742954c0450179486e2a8935497770e2c61c46b98d722eec5ed830315292eee39482390aa22fdc426886d17762c345e0c6130db51e5e3a28796977708e45fb88510ece21343c280ed0aa21ae45dd93c919e202d461c81d501c20434087806f17120e5c99b4bb184da0bac174871717612eee10380d503a11e4625284a30b961e4423e4bb784da0bbc5d8c22506d91ae639486c925522eec5ed8a95271a15242a58bd11762101430986c503662f042a280c30c3e11c435c4bb1886610b45d8838b17352ec638280ed176250645db81b327d2486aa0cc3a906164534a0bc321063e04149535415896e49da9c6c2430e52160c426885110da21d49c652a98e5208e42a88bf7109a21443c2886d0ece21d495454138ebe1ff2954d2a9161a4e36309938ca55302d495454118bd2503e3a287f4995301bc654540d80864b1c015540ba58e022aa04d3570b01501e1f393fca80b1f8c0cc86af0422138429d5403827606329bcc24526f15006417884ea7ff20fc42653fda47e07449fdc7890fd94fde06180e4a7e74dc422753ed8c3e4e8e0619286a72f085c219537d905a212c2c24ca5832e32929a6c1a3034a00aa654c265051d32961ef93ec994306a40fb436386c60c8a64ec7670f191ae631b86b90945323e4378636990f069c97c4c798dfa18da5a8c1f5045e050c91949cb834604840fa41698b0a4d340b447b38c42030440f88150ed61ecc43789ca958f1884060884b10a24ad43b3887513974b349f980e4938f1c1c38786f081db03b456383031949271614a910890f719f439146518c46128a231c6510e450af6311829a81db3284563887b194a0af45a88733138a2b1c07689cb138e4e5c65492cb0ada321c64780bb0172122c24a937d079e31e40d386bd078a4be42a286f10c9a0a7c64e870727460b3c8c9919f0a5a118c8cb53a3993a19344e589c7212a423c296909108c7199495f84bb099207ec2d981470a06118c015537d90f64df2647c733158e21ec0768fc1191e187c061888f250d4e5e07686132746124c2458495233e45f42a583dd193a31e40d49396a74703b47e08fcf07d20f742488c8718f24e6e12492f696a32b1c43d82bd194a32844e280ed015e2d4465492cb0ada321c0fc922d27464fdc63c81a70d7a4fec9cd82cd213212242a28c9d211e14b42679090a7371ccc9c087eb10ea4e6a9fdc2d105a642229fbc73301da0ea41e793810fd621d49fb92f527364fe60579388a7ef4984884861d27e70afc31b53a3a6f20b3484a4b51815e32846528733158e21ec4e293a3190e0fa42118b5126f14e8e652861319421ccc4e280ed049210cc38293a2a5af17a43a2879a96a32d4464bc7ed188f214c2c247918e9a1e4243dc24319410af66238ca5158e03044e28ca10e664fcc643887b01ca4fac9df8761256a0af4966487ba7e6321c3998621192e18dc437887b256a1fbc96682bb2701325e16982bf27024adc9664b5181da1524918850725ae152c1098247193a2d442858c9727eb12dc2a1870f0a014fce39992cb19524fcc057861327d54fce9658ca904924b5c9a9885110ea225296bc0ed0a92152c96b81f6a7d703043109286a7830fac395923ea6df4d8c07253338e2e0bc25fbc551175b1ca42c149c5975a27145fb4c718e764cca4e2cca1158e31c464383e7158e32941828ca10e6e08d49e0938f0a921fb43f5881d10ea2714057937c98e303b49f5821304962d449f98ca90e7610bc1c58ca518e204bc20680ed0ace323c9b78199032e327463c926903f64bfa9b7c0c30c3e15c411a878d0e9e206c42584a326a611c42a6936ea7e732949f8c3f327914fbe0cb93ed8d620ed29f5c571046a03b4219842d0e0a1cec1cb838b194a32a45a88c710aa21034097935310962054647861f01861d3c25181950332065c2388c9d18f2151c9f4c1fb07894f9e2ff82a4904f15ec413539d8ce6165a9c9d23f0dae4e2e43687e6a6cb048c08e802aa6a34cb4117466f817e081c9c940ed958e0f2c6528ca101da19bc1fd8c87048a0c049c787ed0ed24d94057935101c94d96076866f07f6321c1e58ca519420914180938f0fda1fac43a881d26f215244e249c9a6ca18da337cca9194a32841e58ac7048619bc6438305271e1fac43a939c938b2b1c6528ca10e66323c30f80c309464e2c31b466f81da2fdc1e589cb138e27244e283f5049231e430983030d624da462393590a92152c64e81a927c24f8c9e292ab16a20e2c6388c8f033704bc20583030486) (q (ReplayFast.packedGroup 6 0xbf431b44efa832073a0cdc4ef033633c450b8aed143215a45aa8413034e317c52283a30f4e4e7c0578ced0ad2184c18193e10e4e285c50c8243248e4fac2a58c5519d215e46649350948b317c5228391182929162b48b5515da069c9f08a4498f30ba414e814298bf2bb42b48b550606069c9f0872718be29165228b6698bf15a450b8a19024a1e9c9cf818d031202bc283806f19da090c9ec4a45948a33b262cc3192659291611d8727248e152c67486c50a8a291466e84710b0a030c30f8c518946313640d885096ab2bb45aa8cec96bf068c09081f296ab15a436483ff0606184c923917d0a9612546508ce8948b285c50c85070a16267c6714a4386164a724d1c30b076522660a385028cdf1f4443f419b8ad2066c47588ed16122c34337889907ea069c92192f703ea4f8438287090172048409283c70056184c4d18abb054e0bdc2ff917c93474cb437e48998cde104456f89a31132152c5818a4326d22aea521c56903524f842bc88ed11d633249968c5f045e1e9c52283a491331ca456f86b10c261b5c44c88750c6e187c57949a395be1ac433788ed11d6104430982f715762aac1cb838b150608fc3ee854b160606a42b493e113451f7639493aa8dfb0bbc1378279074919be47688eb0ad203b421692ab07ea1c2c56f86130cde1bf42a58b0303524da49f093e315751bf656f86b10e5223ac076919f0dae45ac690889b2076214c0928a83047e0dd42c08ad70a0e142c5aa8afa8cdf10b41fa8adf0d62184c955872911da23ac2b482f715762aaca0e8ad7061619bc3eb88910dae152ca188b028cdf2b7c47688eb0ad24a741d98b03032a50aa0cdc5690dfa49ac337819b14ae29643ee83f5034e490c97b830327c207d43828709017204841e3802b0c26487c8be85ff054e27f699682ee8fbb19bc3938613186a0c0c66983710ad21044076839707162e1465e830b025e1f7468f941722ba290c0d489fc9487334c631829527ce44124fec56927c2296452b89a3999229123eec30319a64a743ed87dd0f9621d463c8352833715a42a583030c26066c1fa92f7092a45f20cdc6130606090c393856908221b240768a430af206a495393e119920c94523819b071a0e5c9cf89fd015e02e43d393eb005608bc0678be4833706a42b492a70606332419293e1082203b40cd83a513462f949b48c0a9347291c4bb8c5e8337291c309830304861c9c20886c9071627f4522819b16be314456385850a0e142c665899f9a0e12dc38785428337184c18186b126d2267c4d18b3f189a066c62c49fd8b5a16844f289fd0c362dfe185915c948f111422185409487184ca0f8a43072e30ba521cccd1486291c5bf8c2f071632e40cd8cfe98bf4cb462f4cc9835215a409084bf03e6122c2a04c5f8af208bc0a1835d276e1c441774a458af24cb41178a450e2218949db802b0552019c1744a45a4c20bbc97a826f0a8212dc0a4466fa4d610b41fa866f14ae2964669830326d2318c5228b85024a1e9c292818c948b10b41fa8c35283a334c076942f19791eb614a92cd0f5a0ed2337d2ab0e121c1421683f50e4e15a4121854b060633243589369285250b433781a90a8a122c9cf466f824a090c62f8a49148a1e9c0c681890a0e01bc2c2884b10a21f5c3b3866f01cd50a61819369085a0fd49558569285230bc5f2897712f250c2664c3030e0a15a44fe89ff199a06a42a293e1199211c49f180c30c3e128c3d98c50a85310b41fa92ab0ad203b49b49429285e32e462689e713ca50c60d4942aa85f0dd418586b9229550a695587050e0e10b41fa8569283a26844d28c5f03524a9c9db854327c2050c25f9428a85b15a448e891f16be2dfc9b481a9167e50ae9f093e2a4d715a4923926b28560c0c8bc542b8e4e0fd466983030c261ac436b88910fae50ac1c58c34a857334c0768cbd06164a748ac94171a3d49ae39380ed085a0fd466983030c261ac48b5919f0dae224495a8d21207604945c28375197a30d4a0e8c63052a4b32690c32b22b22eee32692d48dfb1bf45c4852514be29843d38125031a0e5c61c47a78ad2087409c8137273e4f8493546fd9a4e1ca407687a70a0e1bf4955924306e2335c6908bbb197d348612185070b0a213c3e5812f06160d4c33885171a311bf612187290e0a1bf4690854b0d5e50962c09421909a21b436a47a79a4e090c3948a6114be15a407687a70a9634840d493e10dfa1c3c38286c52556335c1b88d071a3204c42858585109e1f2c61c838b197e0c2c8d5c67106a5341e25b85410a02120c92646fd8352090c2b485450a86341c23884a7096e030c68c81310a161614427884b105e205427886fd09451e9e69385690f4e4aac9218c39071603b466b8cbf06161ac412187290d7245642c1884b109a1f5c43683b105661b5a3d3cd270e161c1c121872914c2297c2b48411235610a48fb850b1a321e9c0ca821d0352069c2808d21283e129c29d883d26b3212c2c147a78ad207dc9f081f50172493409087a70a06019401551ab94be10b41fa91ab16aa3464285919905ea30e4a0e8c64a357335c0768cbf06ea0c2c8d586b98c9a0c82277c6b917ae1ae458486b926b213bc67653b7890606c42a24d15803a04aa636c727046a184c42cc0b5250d1d363c0881e89df08d49db85490a9e347c27783030d8a06cc68194250a89) (ReplayFast.packedGroup 6 0x39dc2dd94bf299a21547358ec1057236d2a81ce1b29f700fca79d4f31c3553d60ad81169cef35fc74d8e1b055a39da1dac2f3076939dea5c8e769c3753ec70d94f51c1153ee7048d7f1be653ec71286310b6e105420b805f05061714a80c5e729ff219ca7ec7fb088d53ee71584951c3635e401c8e089c37386c7044c5385ea0bfc62954ef8b96179a70dcd7f29de539c712844f0fea1d14a6e8e1b1bf953be6bf94bf29ce38947068df31a8e172c02888810ffa1fd43ae874500ea179ca778631092a38aaa79ce8929e635faa7cc0f3022d53de0f592a8a9eb00fc0198d46a9e70ab4a5c8e66a9e31d5c22754ef9be6036c6bc54ed8066113c3ab80749cc30ab4a5c8e60a9d700cc3fe87f50eba1d1403b837d25d953a6a548866a973104c20a8417054a52e415154e7a9ce16ec2dc8e08a9cf3c2c2e08e24a9cb04c4a1f94e3a4da0592a70c2fd142e1eac2e84e1ba97e3834a50868f08da386aa4bd49717cd536601f94d904c5537e0288076a90300ec0ab9480a9b7135435454af8b52199a760c413082253547608e091d560cb4a4c8eda9d833b04a6a8df729b637f42098411295e36e41978edea95f52bc70d94bf1c1a53746a38051006638942e5844f0fe6133c3a18e1509ba116aa6dc41308220c9c76fd4991c053b06209841129b60cb41948edf07fe00fca5f8ec09dbf00fca5f86eb1d833bb476f8ec1089e53346ad94dd850a524aa6dd4d5082610447198e5d056a526475354d98f361d14a5054d780a2055c03b54d58826105420b8321063e169400e82828557028415554d38e2a104c38f8415082e53442d1860b0506006c15154d18826105c16282b9054a395aa67c79f0ff62202a66c0310b96014420a84110ffa1fd43ae87a10e8a01dc03a88550bce17a40a5832906061a241d18e7ea9970c0c9434db58826104442a82b706620cb46da8de51bd63bbaa64c413082e182405582aa988f311c3e754c78e92201296bc5bb25ae215257bc50d0a1e2bda57dcafb1506142c58454c5882a10441cf54c38aee032c10854c194e60dec53b527181e20cc493854bf882a105ca5ec5dd00d60a0aa5dc03b066e055c93854b98b4652de00d8282a96b058403b54b38b961152a58c09b0bee11f231dc63b096538f6678837d195538e62098417294d38ce209841727cd37ae0f583fc9b7b146c0c54d7f9bd6394c7198e3d065a38e41988dbd082610441fe83ff03d61bac6bf54af882a10440bf8e4d8d4a0e8a71ece4d0b7638f4a56c03f29574fcc42a54a98ff6113a1e9cba317420f4c5d754a781420a8a938c11724e22152a52c5cb00a2116aa51c03b293952862e592eca93f191407b84b09ca7104c20a86b89aff394c1688d7ea93b045ca4dc76f0f3a098aa4cc6eb07fd4cee99d84f2a92f2c7c1bc8beaa92b0dec5f55493882a105c02f827c942f188450b54638a1a518aa48c3e5110d523e20586b110b552363e387e4a9171cd412083052779195612d825905d5118e32a8462a9131ac436b54878cba199497454278c62509c2374651819619422cbc7490b2d521609e818aa843152c357872904722fdc1f8942098a3090c0618c510b09520e125842ca90301dc94b8262a8ff013ca3ec03300ee1d5c224525f845e040c92f547b82621cbca3cc23f28ef05943bc884f0b0951d60d986c50a8550963949424a70b4e1416e54738a325052a38c1970d620ecaa37c68306dd51b6394854b0b0506e611a884b10a21d3c3b381b901c1487e384921f05dd4fde12193f6a8d719c409a8354a8d30e64a2c546785de4f0c3849242a7df0fcc14a93eea8cb15440e85463826219ac27854618f961f6a430c7d910c1517e5998613165d51762e0844ea8b74d5c36d54598e7a4aaa68dc50f0a16346a950c0a104b64a829bdc239033215349bd8580820f0df4083545786fa04bc3368354a8a348d4a2894530d1e5156a2a82d10596425aa2acfcd058a3e7aa29d4531f7e0b147c8545385a20b2c8435451a89a1a3c8b7944f9fba0b0c858544da1c646841619000a89719aca1f888910a620c42c281ff09e1512630987dca46b48d4a2482d1058a3f22a24d19d05863ffaa23c61f10b551160a38504a7cb08fc9f24b1d8a962c72a21c6af0fb9510611f8166a87f19ac3494107825e50e2081c107020608baa1ec2cb21c150ee25b84fca8731cbc11f850f27c950de11e83e50e560dfc21054358826069c1175433834e0f1a93ac1a909021512914c2470f4e49d21b1d22906c550c62b493e116be00aaa17c7330c261abc2a586d6a85b0adc6f953b3a1123f0415b9108a35704d48d55381879e0a549d943b5852a0f3c35a819f27020ed43ec87e6a8570284a145411a822113aa14c5ff054d4ade95b829a990f0fe4643541f848a4e02a0cc19f0fae0ed29f6c56d0de14f660d392fea7570dcc56b535184824b3439a92b50fca0b723d6c6b50f59323e42d8c8ea5ef030c11a926b97ee348692780e49a0f1ccc12193ec99ff033c13c82ee99d3047c093802a993b32740724cdd848615c407387610ece1d3c428814f0b09334e02080bc999b12dc28040d5832e102c11a8ccd0396035406d87530ef2058a666c7870f061de43a780d702c5332e2e186669993013c1354cb9897e1362650c2e9044a0dba62fc607055131560e7820502c52d560878233039d291635786d6942f)))) (q (q (ReplayFast.packedGroup 6 0x39c62ff861a9cdf0b446dd40379b66133c01b8e6f1ce20adc7114e719b66133c01b8e6f1ce20adc7094e719ce20adc7054e718bee16e401c844f0fe61ffc6bf8e19055a3a52737c713044639a47378e711cea16e401c852d089e1fcc3fa87ff10421d146bf8ccf1dd6163472f8e790c9a03f419283c725aa1a249764037815e00dc24c4eeb8be235fc1688e18806f133c0578db30436088c2bc80371c16388c70c8e130b7200e4227852d0fe61fe44108847199e37ec32680fd064a0edc0fb8e070392155c1f78ba6806f36cc26784d5006e16ec2bd82cd2a0a3b747758ee71dca3b8c296844f0fe6495c3ff88211afe333c2c685951d5212cc2569233001613741a28ee1265e09ac71d55058bfe170c9c9550388924d8466752558fee21ac3fc884724aa15542a982330d9a13aa92ac23f24aa13aaa7dc88510b933ee2878cfa8ea720bc3a9534f826208fc2858729269e1602a79c5f1104a1d2440787f908fa000c96154e780824992a6ec061258153562de8446a9a71fcc22354d18c96131a187c30f0f2953363648666a99315e4a56c0ab29571824242549b81fa4b4e32683249a2300d4079843f256e112a275c4eb09d2127424d929a8193006c05e40c5818a03243a04b81876e0ffa5bdc57b0af2494a58bcb171a222dec2a88b809a2315342a78b8697932f343098bc8857b032c15e4bc5978a15ec2bc8d110a9a2f325e2c57b0af2152c2a88bc4a56f4b4c0894f378a2620de41b87f49d3b032c31192b69c5314940c548618d6a21845214db39c523a7479b82c31b653cde16284951e6d526612287370d5e152c1f29491288b4e2c36a4f418ffa1d747a053fd9afa170c6c482ad058236146cb93a38bfe4e4e375861a9e833d04a6f53198662363a649c50d1925494e22292be98d7179c63580749e831fd43a287fd0eba1fcc3a185cb08b201442f380750c3e0c0c11d93a29e1736849978d809e0f1ca436d4f018e561abc9c94efb84960e6c9554b1d84b20a2258cd31d0d252c5e58b8b1d16313b6e1c8836c9d7b503c2f34eab8b7235ba753caf715f539de1d482a89cbb015c1344e538fb20eca712c2b71ec520a62ca84b28f7b20a43de4e218962002c22d4e158d7614fa701c0910e8137f60c28175045d37ae0d485469bcb1734027826888b3172c02884589b9f0d5c1404dc78b9a33226e1c5cb0bd136a61ab83229b471dcc08b4d918d0a51126c1c03700623d026b9d361089d0eae1d58e531b0635cc6c893df065a0cc46e74d918b8200fc6e38ea706724f6a6b9cd830756394c6f285c1007e104c2088d731c724f7ca4c8dc29b1700fc1314d739a9e362c6b98d9101e20cc41a382630f321e7c3dc87710626045c322815b1b4613246d44de58756360c2e0803f1ca637946c58d7301e20cc4a4d8dea9bcb0eac6c18e531b7237926fbc7311bdf108438a86929bcb38e49ef8dc39b8637941988ebc9b8737bc15c8dc29bdf0cc415c8e5c9bd7104c20a84110232045c0db814b1bd5360e1d58e531b32360c71c8e671b720ae47874deb8802374e33083a29b73104c20894989b073aac6e9833100763b6c6dc82630b7e3c3c6c182b51ccd36e676d8eab1ba603c4198803b0f321e7c3cd88210ee21d1408c8117038e3c1c0788d4f099a134477d8f010c8a12c428694e724a63c2a6bcc74f0fc9351e11b93fc99ab1704a564ccf81ee19142594cc382b201da635c2fd04d130fe2e08bb5807e113a38ac7ef11150eae7298df71af2351c38a8db91c060cbc6a78413082e38e46f783ab187d1c567298e091af231ac6a38e031bfa37dc38a870d082a104473b8bb507b20eac18583cd1bde32bc6c184d70de12ed6701871508261c341108411099e135c70a85431c4238940928cd5199e1bc46f58cc307c62ed266ac41308220f941f88bb2999f333c66a854d177138967048d4f082a10441d1868929ce38942e68edfa9fe4bb273bc4131a8e380c7298df71af238e46f783ab1a9e105c61fce77187d38462c5844e8f270c543df87929bd71ba42478e210a5a38426a3cd790826104471c83ff1bde1bac71582b31be531ae6fb8d4f068e35e46a385bd1c5637ac6354e0d8a5a12ca6f5c32b1bd636e2635cd831bde104c2088c6b07563b7a635c413082a31aa6a3cdf71a8e35e46dc8e0d1bd7104c20883271bd6380a706cdb91c1a03dc2678e14a617113c3ab80769c1b36e46a78347099e385432283132632111a6a3cdf71af20cac01e80f11a9e0d1c6a38041089a383498554a98ea21ff2985c14b06e2353c13282890115383602480611c1a174c1358ec1a9521e926a3cd4f021a0dc41328227043210546a38189050e055c5904e7785ae37ca735c5cd2615398622793610961386e02794ec9b6b013c03b4d838826105c2ff82aa9aff0254296847c9a9f386ca7d8d7f2972353c6da8d831c360ab47508e1b055a386c73b85bb1afe3b0442a879f0ff6113c7444d839b0653246a78e1b1afe0ae46dad4d51cb9360e3068e1b29a635fa6a7ce1b1afe353ca5c8db51b060ab46c34db59afe52e470d82c3056e395a6b7c68f0bd1353ea818e1b1cee16ec6bf8415082e53cc6a7805f29ba0a0c2d194d11ade398419494aa9adf386c73b85bb1afe3a8476094aa9a9f540ca798d7f2972386c73b85bb089e36d46a782b9092a35ba6dac7fd0f4235fca5c95031c36) (ReplayFast.packedGroup 6 0x44a5e4c579037e15ec22292bf1c6a11cc71f85b90962113c2678dc50c96131c0788097099a14dc01080150ffa1dcc5e28113036e02f25e2c5b90a1a504229bce4b089e1ff43b987f30e86116c00585371b02224c0db8119066237b2449c021002a02f229bc57b0436088c05781c503e6044c5e38bc50a1e19845e544b1807e37b20dfce3f0b7211cc04b8e4509ba06fc411874910021fe422d849b8002113a0dfc4731c8a137471f85b90a0e224c7218d31012e15ec2b78d391b0200dc01a844f021a03cc3f987f509b212c425787430e8a18f4359853708b6115402a80530936159c2b484911caa2f240df821110be1a3431785e29a7311cc26e8e3f0b72224c7218097088e1fcc3a187ff08b63884004847d0a5a124c72545978b2e12c2449d4c91c5e122c6c08721856238c2176c70b0436017c14283571b9e0e842d2832108660d5c390822d05d9164e1988337067238fc76e8ec51d5e0a14326871d045a017c1ab827d06420edc93044a9805e535a239c47309511646a6487130e16088c2bc86f1078e17f41928021090912a62bd8e6e88e712a49448f17087e16446a680310b76025c239952b1dea224c3fe87f50eba1d142f3928b0606546c03a44a98af63a3c9978e3088e734e49448f170b22353401885bb297611cc28384a90b260cc49388263029a1e643dc88211dc112a62c88d4d1a7252ec71b84730d4a4a2478b843f006216ec04b857b0c9a3bd444987fd0fea1e843a282630672370496a84a9265e3a3c9458f1c8953193496a8e3b1ca911ce2c88d4d1a7252ec71b810d25123c5c21f80310b76094404b82290af6086c2bc950903160564938949d0b260ce43268e41265e38c414582c316562c9c5968b291e16142425485e910c61e542f784731e2939066e08e411cda3a3a944c5911a9a00c42bd8579088a4afc2c984cf0992371493881592a113c56a918e429deb15eca874ee18c8a0c4c258946b0ce24cea69cc0f301e234e478b86570b2538ee72082d105723c2c71780a1076e0aa419285a3003a4b026e0c57b1c751d4e2dd83372976002ca40459188d23a3c2348e0f0b2254ac3a9459188d2383c77a8dc11dc216ec72085910b4a4f7419b83311c6e164c736c2ad06ae0c841db8e6c9b8311a470782c11d1d0bb61db82ec9a7315ec2bc80eb01e6131c78b4833812e179a2c8d4dd1c1e20cc2c98d391c6e537472080970b7637042c88dc51dea00fc26a95091d631a3ca084dc1a9ba370273cc0f329e939de3dc82570f2a0c542f78e76906753747078833066237062dd93dd1de920ce01b8f0b1c1e3a3c24a8753858a3c7204bc5c50b9a172c04b8d4d29ba39044198dc51b82164c3a98f1b1c6d37062e285cd0b96025c6a694dd106654546e295391a7238dc1998ee10c9a526ca9683b72a320ae47364d39a9ba550a419c5cd0b96025c6a695390b8a3904a8a859186620cdc2c995411c6d025ea9c85cb0b9a16442c980970662545204bc5c50b9a172c04b8e410b22164ca9c80371b8a3c2ca8a832d2511025e04b857b265e141c9d24753aa720ca4a8a4591812e141c03785cb0b9a17142bd85910c9a542c11487191c820db4960801d064516463a995390c9a164419c95148b2317342e587530b8a164438e822d1c823b841ab8323064200741db92610505164604b8159005e16442e295370eba1ff4a9a47538b9617342e280371b8a54ac78595152a3248cc1ab8e41059e4a222c9c57b1d61025e2e585cd2a1254440198d390b92161c2c785910b2615ec2b784d51b821344264844f1cf23c5c3f980f3104212c4259852d0a5e3c54a64875302a6053427988330f02012c3a080972a3d1d4e2e685cb2a12132478b84d11cf2163c26a8dc101e654440198587089e1fcc41084b30a5e12c43fe875d0ee634e42e4856f022601ec03b8235009a012c3a984f29a7315ec69c932f1a61550e7209541850a017c6e7553f8cc2101aa9ec03b022d38ee770932f1c7554ee3fb886b0c2954e6a8a858727ba5442758ceb1265e38d278bc57b1c8a4cbc78b5537a582012602480769a9b15ec6b2932f1a994a26022857b265e4b0471d801b251138de2bd8ec7265e38da785c57b1e1554d64499510aa670a149835531a4ae1d52a8ac57b2a2954be05082a6aa5b1c2c38c94db25a954ae01b849527f954a63449410aa4f13546e24de99bd20ca41998ea89bd33b0c1968ea490131d744044c938af62d265a48c9316992d26284850f1691343e2bd85790d1e13746874dc5806e35dc6e284951bd154961ab8320aa4715e405184849b8b36ec1628dc48f2f1e5c2f3525184864942a8ec37f01d9348e6918bdc806f00dca64951d1be20ac46fa5521a81e4bb2a8fce6d265e38baa8cc57b0b9a172ca8c474b89521d2a691cd230a9a34a2a8ec2c3006e532415b8e5a9bb70b0c74540379bb6135c01b551b8af6014402795199e3a4cbc72a55178bfe0aa2a8ac5cd0b9639be6f6932f1c1d376e01b84911cde37a26e0c57b0b9a172c6e0932f1bb53c562bd85cd0b96390c9978f148e9b1d342514e218b2a163471055138186090c9ebd3d701cd54462bd85cd0b96543e71f932f1de9543629985312535542e997846eaa1315ec724932f1e31541e2378f1b82fa0a1498d4eeb85863a6273cc57b0b9a172c725932f1e3500de01b8dbb0586371273ac52d199d)) (q (ReplayFast.packedGroup 6 0x1fd43a28b7b1e4e387c079844d066e3b4c17686892941114e07980f11d6506e607883310899024629d86fb0e9d023e1c6818c80a7023c0488549023202c423985b9007a113c3fc88390a22145428987fd0ee6025c3f9874308b6002c089844d0d1e1a240298055099a18ec08681bf045215ec10d856f0af206e40c68ecd1a6e2f245ba41b98af615e414282ed184214dca1086ed1851024604784cd023211cc2dc803d089e1fd43a2809709ba3a542f3863109223cb2047c5110c7601bc08c80b108e616e401e844f0fea1d143fc88390ffa1dcc3f987430af615e4048808908b2111495f864b012603ac22681130a6e06e423984e5023216e4288803d089e1ff43b981130fea1d143f987430876025c2b7857925da179c344850925aa3064615896b154e114c30f8199018a08d43a0808f08ea1c843a686311a6906e604b857b0ade15e422d851300aa014c2f38c21154613a49a98d3d03711166058810d09b10246058810d01221364049c57b0af25342048c511023202c42dc803d089e1fdc43587f50e8a1ff43b9810d01d600a422681130122024c5bd84d88127024c75c83311c45024e29b81b70b7215e458b86c90dd6024c22c8e2d091618c470985f10c29024e04b833125163afa048c10d0af615e46fa833109b24afc73e408f8ade0024049808f0122025443b88330e9a532469948338ade024404a8d3b0e99144608c85b9007a113c3fa87450a2220ca5ddc8850d25144605885111d2e18c47988e1f092a0b0c6d64511823211cc2dc803d089e1fd43a285110a1a5282288c15b037e18ec08c84730b7200f422787f9107215ec5dd85111a261c2c2bd821b18460a1474092ab15ee0c1466f4bbb8b7200f422787f50e8a143ca50463b816211cc228846e8b2719346d444e9821a15ec2bc85490a9a1364089864b01d6131a08cc0b108e611442378119016215ec2bc84e91dfe192c2638e0b01d600542dd803b0b2652740df805f1e0a052c0ad8ec5050a022a274c11901623c1423981bf0af61374705859309d2056c762828517dd13a62dd80f3294504660588f0508e615ec2bc80371b8a54ac6ce84cf1e263bfc26e84d71e12122c77c852d1d1618c468640b1816213a4789952b016213a478985c31c1616ec2648eff01e618ec6ce82cd1dba1bac08c8641066e0cc47628eaf0d4a20a632686668c8300ec93982628c7702c427484951e2514e62368d6089d302c470584b1858a3a2a08cc1c509a23c22058c4e9016220a425885390b7200f4079844f0ffa1dcc3d084eb1c0e35f419a81188a7300dca958d7d1b2e0b3c6db44e9816212c429c846d09d114e62dc80330a7200dc6e2952b1afa36dca67826306520ae46c78d85076e526a29cc03308e616e4a7894d689d316e46a08d4b006e00d49f984ea88b335f40e28e22829b0edc1b540b1896205340588d9305863a02058c14d007e12c42dc81bf0d4a13546e2844f0ffa1e841318339066202c422c82d1058618ec6ae8d57177635c222ccd8f05da3502058c14d007e16e423984d51b8a113c04b87f50e8a179c3f9882901e60944258843b00a253b43a08303016236220a6c4b1029a35f208cc1c30231053623980970b7200dc01a844f0fea1d142f485e70e5a1ff43ae87f310421d0c41480f30a0e15bc697846d1a96014422c94df08b653b430f814d02a613a4a1f80c31106222c3c0885b0a7219042594829896213246d38e1905863a52275c33704c512c62589527007a132427585b9089e1fd43a280972516125479644eb89923a52258d527096213aa31dc2ed1cf913ae01e84730b72113c3fa87450ff2211c3fe87a10ee61fcc41080af037e025c2f485e70d121cb4390848f0b8613ac2f185370c9a199c36486e90c760cdc19c8f411d860bb46ae472188e6025c2dc803d089e1fd43a285e90bce1cb434487fd0f4206fc7168263066e0cc47a08ed91d7e0bb46b8463b9c26388c317852d0aad178e2e192d50dd616a430d44eb891e03cc08c82631c26125c711862f0a5a18ec96a44b189d613546e2803d08e616e422787f50e8a1fe442387fd0f4202bc04b87210796134441484b10bc6179a698c7950bde548a2f1c6311d32122c748852d0c26155a258c03d0b72113c3fa87450ffa1d7408785e30c6211b425845e38a0e025c2bc85e31a622f2c2928b7c9a6314945c14bcb8e5e4dea390c4d51b8a00f42dc844f0fea1d143fe87a10eba1a94385821b08661c8429b8829812e179c13186311be91c8623985b9037e025c1ab82ed0746052c2f394df0c62354a317ce23038e381a29bc5371bf60ce4754453786620cbc70344eb8b72025c26a8dc5007a113c3fe87f50f421d142f386311bea098c19b8e808963537c6a941bf837e3924a9381bf1c9212c42688e4a896311cc71f84b10b72113c3fb886b0ffa1dcc3f988210ffe2f2c72285371a6215bc39088291c8614b425784b30b2a190423e84770132125472a925502260704275862f0d9a1852414cbcb1c8a38fc25885b9089e1fcc3ff882109161c8629b8d811052390ca6487211c5d20a629688291afd2f2e0df84c91c912f2608992e70d1a066411c8bc58e9e4d6229bc57b0af203cc0788e4524a638d20dfc473012e15ec2bc8e3f0b7206fc22292bf1c6a12c422787fd0ee6133c6e284cd0c96392c263853701e22f246c081c5178a) (q (ReplayFast.packedGroup 6 0x6a4202552795520bd45f1551f95020bd459e551b958a0bd46224c7987720c9262ccc59044a31e262cc71f0e3a1c5c1178c5906dd546664282ff158954563e28786aa1f08fca87551185ea31946258b3d2a223182629cc5315d60bcc55c55118486543e28792c18cda2c663978b190b091a5e55f8a71158603b4097866d020e1ccc287823f0b0a213c3bc87cb110a0594a2b8697005e4b02a61c71f0e3a119495d801b2985542e2878bcaaa130c2c71054fd954e141c396823f0b0a213c442851729eb50fc55154f18e4a1a4a452c71f0e3a010404588a5268d4a6e336812f2535539602f805d06dd5386397823f0a1e1612064c011019153661db8b74a9af1d74a6f54d3a95239baa67c1db01794f0602293c0a98701a49e1928305d152ee3d28807253152761ae8280992f091464b548da1c641bc2e6846908da434486590dd00ae34f43d29257100e218c94c850d25d95206a2b948d084151c68588631215d51ae1de80a9278551961de82a8a7e708f49f947938e3e1c7419183210772040411743ad8c86174c1d68792a89b0284174544b894e02c2a21c21703ca49941745411821e51daa03c3f706494fce2878c96a7d703e409553bf86420c8c1fa93be992f1cdc64b8840a4bb497403a53e18b9a3c829dcc2e30e221c74384871707fe101c0d381e5277222aa975c6b525d54f060f5812b277f008405e53b9a6920f229c8c0db25cd2d465a893b927214ef61368e44a7730b2485e53a58cda19ba98ed31d0b094e465a890e28c6b214443a8634a64b4c94609537d90ce1fec718536998820fbc62b535185c618a29a4c10106454b9e01992c1809e3794a988074a43730ec1f48c1296a3167c2cd871f0e221c7490d92e705920acc9449077092602845ba90b3054e0b8c172828b20d6010466992c1034e00f41e2900703c22d42973d21b0b3616d494490bf055e432c84180a1054e0b8c973533ba9fa1e9275ecebd089d4cc602b8ec11a7949562e69254a5cf41bc14594d30b36495c157908301420a9c16a8d3d08d2015c86852c18b9a166c2da85990c5211a416a90b5257f015c7608268a51717342f3521ba4364a2694482c9058e3e82944cf93059642fa93ac2d50c5149ce23491eaa493166c2cc9248a437166c38887090926122c3789273243649d461d83f3173149d61818aad07e62a1a939c7110e121bc485d90bf0c620acc83b8b75243630ec5cc854f277230b2938cc1707e62e4292ac0331c6231ae02787f30ffa1fd492b875d0e8a31aa924c2e304fe006c153521f85c60a9290dd325266a304c793c30315413c862dc94109e2f1434a724169847e05a278ac50928951bf606786fc9e170bf49f547b386061eca563c303158d3c2612093bc9df7152ca214ef5807649c2770c62129c13b6e2dc94d886c7019c1b14ed5a8aa51325e0c72717813ae611c94648f4f08543d34eb38e6a4e42758c3dd26d13aae12093be9d230f6490d48a1a9262282740c2f51179244e11c89129a67090c69947218a9a1c82058c509016113ae01d84ea9cdf16e49a24e6d8b9a3aaa730c039089d395620794c29ca30c149a84e4b819e487a724c56927c1391609d8eda9b0700fc6c14e4387be51c2720c56324e938fe11b93c097ef08e45fb444b8872112a420c737108138ee2bc9248837f06fc7284e3587fe101c0d383c89c6316e444048a58142016c02f88a51c5f4f0c15148998d0a22626e0c55f1b81388633683529c1b028404e92609bdb160c62684a49b8312dc6dbc1a90a85362612393489b0b087410a81f29b03180424241458e3e1c5c2bd81450a060196032822e8943030c2504d7f9afe411c196900e9aff0ce419790a29a9b03c43204d3d8b9a09a269dd305050204e499c4d3988c60c9269bc2590882177435b49138a9a1602488c911122616ca288c5090a21295e2968e750aae21144124a37946e142c52b4d3586160cfa699c2fd018234849a94d0f84721cdca034d0d8c261c9c31b4bc98186187c2524b7581420aa2419c73d1df51d3612484308e4306642cb46fb8472073a31dc24328d9165e11c81d08a231cbca1f411990ae1fbc95140b18e5e08fc9be946280a703cc7064009816211cc21d8097023216e402980371b8a54ac26780090a2236b470f8f311e4e3adc128803f0c8a4cc42f785f12a463c82288c00900a637142678037023216e423985111b1e369c6be864501ee137401f8e608a2300240298dc5099e02c4239952b023216e40df8451012e11bc2458511007e113c3f987f510421d1478d84cf012e4bb434784d71d9a3b2c7528e751da9144621d8dfb1c3238b4709825709ba191407b85f10b2d11d626e949e85db07ac9aa400980a63714058952b006e04640df923329360d5c176800908e913a62cf866688eb16e404b8d7d1b2600fc758400988e602c408c80532a563714a4d81bf24660d5c26782ed0b72025c24584751bfe3b3476c8ecb007e13742f8844f0fe61d0c3ff845b001211f429684d71da911d623980b10232014c6e2952b099e06fc91983570916526c17687190e161aa423a8e191c26343c29684d71c4511d634785b9012e00fca0842ed8b72387c7988ed3007e113c3fe87a104c60ccc15c8ee7076e39ca029c0530a2204642dc80b105da3adc078844d08b30cc470f42ed8a2206fc31d8119016211cc2dc803d089e) (ReplayFast.packedGroup 6 0x314e92b8d3c8d5b026462982910d59319663282f51619544618182f729fe09b455d8aaf070629baa7fd4ff2a2229c41bb8a72aa230df41c18abea9ff2b5c076837515051ab654c82d50b6a499c5298ed5249254c46f285cd24ae218c2f383030c621ab2a4ecaab060630e2a38cb2f18b330e41c18bf498a702645a88c5305223162992ca8914de043c5574f4d9e9a03b4637837d169d3d367a690a787060ddc5ac4f4d997e0dd45c44c598e124aac1248a990496084c05783cb0b6a1c44249848b0a8a316492480a110fa4aa49928f4d20d330045fa8375165d3d368538f4d215e49548344c5998b232345f18033089e1fd43a2947118662cbc5cc8c2d2a1617b2a38c30328e218cc5368aa7150e2a940b0937a98a702641488f26956b314c180830305ee2ad29e7cb65070633c27d0c0670501294e5298fa0a77f08f49e749bf853a0ffa403c0571a79026604c93bf050a166c2cc8469011211b44df95112a6218a402b8ed50b9648d42da82d504d21e9492b880710c64a642f494ef0a1a142495fc30314fd26fe5a88099277e021c0448469050a166c2da93c1137e551ca218be3191a4afca46d4ff29dd4afe64685cb05ee5274a9a803d257e41ba5f1cbe32195510e83d82b321a126fe04c93bf01120a144df8c5305ee52324dfcb5101324efc0448087050a167ca218663137d5236180830314ee5234309954b8cca2bbaaa4cc6705ea2c3aa67c09f299d551e5ba83f524c9550e58682ff19e126fe33289beaa4f549c8655541834a06bc202552785963e52a88cf97059643429dfc09908d22d441b8859f0b3a1c7c388871d0e121c5c7938427153211b43319511071a05c40be80851142140c0cd822f05ca03349968cdb277e5504a935531a0de0b2c7c45527987230942848c32a77f3c9c9df8cd302160fec2539527187630e46128c330e4a3c52a93c30315562a8c553872d1e29544654c82d51e4e0e9444c88a5246a53f45978c390a1a3092a7eced5060655043188a6d24925232452c04129fa2292992c303293a2a6c536810f150d2a66a93830305ee2a62793d32506023c9aa7ec7110e3a1c24450805f071a022aa40c3f519a52f8e159907897c32f8c18082f717c14b060d983c8991b52048714be398260bcc5f148ab8d4a0e9a3cbc75700f51ab697390ca81332d4445583710e121ab46468099278a0e2c1cc8a8115aa550c586409996a202643568c8d051622ac62982e319b63164575837107962c1c42087e90f8a2b143cb8343161a05641ce8a80991b22ac55446ad96a222ac04c837107961c2496094fd084e4f141c5839905160bfc2cf85b50b321c4430e951104de0b8c62c92e501ba035c237845119b63234a9886650d5a2e2c5c18b6f0e5237b42a8854b163637045be54fd96a222ac04c846f08a2198c4e052c19156026430e93251836030c2138371079630cc121846f08a22fd42528819102a1f14442884b068604343318c390e5e14442c28c250a1e52145974cdba1ba0acc83f48ab81321c2466d88ab05164b049e2839905ee0c0ca7e8abb14de143c55b54fd86060b8c62c954127825274017815900f61d743fe866508922a1430990caa93b404c3189014a5830bdc1818301156a09b417195411543167433293b891570c0c17b8a9906022a84213809919b6166438b8aa708de198c4558aab2986143c53692df099e521266dd0db0c624372455c30306022a843318aab1536109c17b8a990b321c4438e87090e2e492494992452a8252741c693c1115629b40ed850f150e043c807409986e20f2c38494fd0d4a336c04c8b0d25824f141c58a8115aa550ea878b06a583141c1b88aeb192e2c1a04cc59b0b3218a4a7e86a519b60a2caa182ff05c6316406e838b0e124f1421386a50a0e0dc42da861d0342551c04c8b8325822d6204cc5070a2e199404c554787963232aa1cc5304da550a66dc6a529fa0dc466d54fd8b361664181846729fa18a414585b50e1209b41718c592a8202bcaa293c5278254d487190cb21a2405431980331e8239baaa2c6a52a8714941d154fd8d4a0dc4555852529fa29b2aa0ced50c623e8684182b11f4154e6556953787ee2dd2a9ac63129030acc840544d819a51323d1c5cd1bca1e8c2f34c599eb20acc7a44a5385960acc7c54a4f8e6208f4a4049bf83360e8c62c83fe8f2f0f2c2cf8aeb27e626fc54046ad8a1e293c5298d01197634a42bb80c3081a19b439284a51032206c3e287cb110a1c0c19e94570d22190c35685cd0f2d54c664f850f169d323633280ee93830bfc2cf861d0e8e33c4675850f16ca26fe9148665080d026611d89bf149e294c6808d13197634a4098866b081a02624dfc72f2a1e161465a85f5909e0eb63358bba83430dc4384861d1382321407689bf193e32349e2838b0ae2090c39780c3169e31bc628858503421034097866d109e212c3e5874f10b6515c71080f50bea0eb266dccdb160e2c34a988525150154c63978507047e161442788850a2e51aea1f8af899b7141c6198c3904861cbc2c2884f110a141c28b943f184906860768c9f191a1cbc12181a08e8f0bfc6758cdb19e2090c061872f0343129462685848337087ca3582e881df066c69640998e4a030c2bb823b0d262224441877d103a0844a47885b02ca059c25180ef01321abc087811100e206843a3552d8366))))) (q (q (q (ReplayFast.packedGroup 6 0x2e641f680b50e5e143c087937b0b0a3144616884d08e215143c2854903a554b61368288aa230c0c5535509847e08ec55354b7a5661602a21c72f18714f3e2858c2690130144a52880900e94efe9e782f518964efc62753cf95aa2b749dfc12f2a114ee636986f70d254dd69ba8f91055a3eb29bac2c3056241d2998cb0705ea318298fca9305ea2e7a93fc73327c949d6087816495770bdc1818abaa4db0bdc1818ab0a4ab0c0c17b8ab6a23f52ec72e50a795020bfc5b25063870a0de465f505985820b1c7cd4175847e05d27e9c12f27c93d8e10e836e9eb704bc71040078b86001a760cad505fe32aa748c3e1192d339e39b93751081311e6788b6519d62a8639789c0953f19ac27949c1847e1172403c7330b0918d6399857e8b6b09b41d1445da8ae143c62340078b42001a131c19b045d068607c814882eb1ccc31a8584829b1cac9df40998ba61172003c17501321c240d0923b153e201c0038289029a0b8c10a92ab1569001e16282c304c63b5491d88070b3616d42cc82851f5217342f3886310ce495c3fd927505860b14003844f1fe5201e2cd859905160a441718ab5054e0e2ca5b47938a1e1cbc0b3926d0d250b9e0a3836c84c7166c2cc82c524760b0c17b93511daa16d41458fa908d23fd47f98807007e3b020d0c1750132166c2cc89c11d22068416282ad0c521c249e285b505ce0a1413682e3225645247e9913b0ffa1fd401f87a10e8a098c85385ec85cf0b5438484691eb5068638493c5083216742da859905220a2c1c5839904ca339c14182e305ce0b0416282ad22622a8421393c10f2640a488f8331158a2d3c0ac81a09d2305d404c89c10b3616647488629058a0ab4236846905ee1c249e287171eb60a1417186a92a2244aa7adc0410b3651348318cd32a8e4cd2748c709278a16742cc829105160dc41c5839919ce0a0c16a82e305ce0b0416282ad060644c421393c10f2640a488f83310d2d339e38f871d0e12004400d806300ce02f499a824924fd2a867b182e31eb527062cf89c102ea0204748808915422ad416a8099055a0b14160859b0e224164a268cd308d2124c245854520c62dd49248ce705fe2c1c5808b0f048a3bea673caeb19d62d946738cf304763bea924c7110e1241a61fc86f0a0c743ac8a48fd3227e015c62987f2a0b302242da828505c644ac8a48fd322761ff43fa803f0f421d1413185ed07021a249e749c195422ad404c82c5055a05d414582e31ec600c41609131229209b4148859d0b6a3f4c3fe87f50eba1d149dc94ef0cbe0e8c0a589c100f52a8604c81751542167c0408e9106060c040448a77058a0b04388849309162ba42a2823f15ce3becaa54aa1956a0ab416282c105160b8c1368aa122613f4e61f913a9d23010404f931f19a539762e98e5c98f3041463c4a45846e0fac44348a58ad24e7a3c3c199283629120ead52d0a89074e0e981fd03a91b6e39387870f12221444d92f30db61bdc74841758132229454c8f270e123f4c82c82c1058a48ec1618a9f2492066c646817525563f7443e824b20d105d6172859f0b321c7c38e8427045e418c4138171027205d4972506385ca1c7c38e8427045e04b41b88c1b0aee2e645548711165e043c06a8f871812133c14e84d70a86360424c505995320b542da82c524760b0c1818ed51fe6492401f8fa925ce499c23493311fe9315611a855117ee498c427884d01b61de43c28c54a03708140e74fd39e4e16742cd8709266a490c64682c524760b0c15492f500420c947e983311f0e3d1e0f684989a7b152424c4c8d991a2fd254fc2c1058a0b0c7f548a59e4e026438488a5085e4aac118824b04924f041e580af1e4e166c54f8bf518662cbc5cc82c5055a043c93190292a6e30ea54fd3c1079602bc2cd8c8d17c60b14156830314da2a9c08792632a7240a2452c099153234f4793842728860f2c2ce859b153e2fd416282ad2a622e6433188a5071a30047a383f716ea3024190830b223d3d1e61c8c3b0e4a30cc2a8945b17ed229654c8f270b6a2294597810f20c641647a3902924aa492480d55318796166c1fd83f518762dd460490290d62198c19883b118721f5c39294ff91221b4a54fca991a7a3c9c21394430796166c64682c5055a0c0c54f866517c60c0c5568aa726af15445fb935717812a7e1e583fb07ea2ab45ba8a9f0e4e40a435883310da649041d854438e3e1c749e081eb255205b4066809f045d498e2a88bf725660752748c6310d2134f6793870908664cd41098215042e34f479387090866092c99a8e9117ea2e6459782c1058a043c8284e9197c6323416082c5060641440878a6c9a7b1c7c38e88a9008a00849314c8d86062a6a5f1c303150d2d463948e908d5b4cbc95d82e881331c245a880990d5a34f4aa792ab042a2f8c5298289029b166c2cc871700be0b8c90f814d05052f8e2cd85b50082551ca988c8d17c611a4236944319b6172c3478ede9a33349c5c4850b1a313d36a7f83031e99554e2b48498aaa32b341bb8ac0aa9f02643568d3d156a1c2438b828905c63234a98846d0d52336c347954daa8654d6180830315d954c685894fd856641d269ec6ad01321c2469e8f272556092c54c8a53249221f416a806f0e121c5ca7e8b2f186630040838c3908da1aa269ec6ad01322d443848f2700824aac12592850849) (ReplayFast.packedGroup 6 0x35462a8cd71a5a14d61fb84330426193497f40ef883203ba03ad55b00ea0e8a088c72f05aa187417f824316ca311ca9b850f109e56443a340758e5e127caad83712b420b5420c853515022b545628307047e143c336812f0f6a1d6c467884f0b0215244698af92b2e14443c98111111201d4418805109e5234e28b84b909b20434acb48cf8cda2eea29ac72f093e556c1b895a10ae2187438b8243119e2d645b7840d0cda030c46985070a122ddcaae84b908a214042528ded025a087440f881b0a921e0438192a70a6a2df2469c0c30e5e187438b9599109e212c1d6881516ee557c25248cf8a1e090c39783710c3a1c5ca9b884f110a15f434bc66d0d2515f612195371096205442788851966030c25284510a22557465a449faab60dc4ad082d50e221c2430e871706061ccc2be953515062bcc56b8697047e205c2838afb097255742808451043a0854219849f0b0615249538b0328da153458892cb1529127e1e5884b109a1f5c40a886d093e11c42a38b03148650bc56f83f71621205e11f87332822161454a884d2596490c99a886d16222b7c1e58613285e52246db8b028afb1ccc18183012ab60dc416a861d0afa29dc56688cf15c6234c11f850f025e041ca9b845d28ee013c427884b005e1f2c1d6881500ea388488f84a50eaa03c4062457d8e660c0caad89c106e25684384861d0e2e05d45388a7314f254e4283850914f612e4aae850108a204b410e821508660f2caba957b040208e42be84a514d6205c965886d17822a12abdc5830a924a9c53e946d0a9a2a149658a6aaaeb1c44384861d109e212c3e588151c42127c185847114ea151c32e924314fa2a14a108a6aaa7329cc336840d14f20dc42b887110e121874a9c8a7b075a2064427885d0b0a15fc100823104721524251843314d611c429892cb03aa29f2a9cca730cda29e41b882d50c3a136ca9c888910a6161410081ff2af505d60ba850f047e1ccc18195372a1e213c1d68ad082eb0c0c38b84b90a2e1404384821508660f2c16a869702ea543c309865d15b1556e4e0941d2a9a2704ad0941d04da0dc4abe90a728d75464397850f2aea2bac1f088410fd22214aad946aaaeb143c11f872f0c3a1c5c17f874708a254dc42788852aea50fc670557d8e5e0c041818a77047e143ca9b884f110a556ca1f8ae4938356ac1d245f58a1e1cbc16a861d2b3217d4287872f2b32030c600884b13822054abe55ab86e253d4597837129ea5274ad0955b1552143c39795990bea3092a7ad49d0e5e5684181945b047e143ca9b884f110a556ca7a55a9921a0df44ea55a1ab42001c38495a92b564ba4ad895ad2b660c0c4f1837d123556ce464837d116d56c6530830311d956b6ad689e32a1e246aad6c3031192543c45b55ab84b6096417482172b5a56bc95583712b5556bead788e705fe284aad7c30106062342ad6ca5f060623aaad5d5ab13c2543c48c55ab8606231ca8788b4ab531c5ca0e8ca125d2569ead38a1505fe23a2ad3c30106062352ad1c97506022572ad0c0072b465684793870904b6096417482172b4b0e9495555a38e2e3284ad0d2e92b3f22fc18189749943096c12c825d19412f8e5f18b98ab3b30ec1818aacab37147c96f559984861612314c5a50b5218a2acbc12f0cda538a6dbc5491b6d56560d782a6ab271ca40878551203556461d6911e99531cbc654558f842610caac6c725047255faac5c7830fae290aac4c0450255561e2fc861aab0b15a40fc558384b209741b455818c0654baabfc3f12afd406e1198581109e21343bc878520360592abfc5510def1bdc2c044ef9c860f7c0cb84eeaafb447c252557b9112220c40e87c7094a447c1aa55798fd21f1419f5575828e55d46c855778e6a21826dbc4bd1b6d4ae692592b8aaeb195c1b755739096201aa08c12f047e0dd4a08557189721402ab7c26d07260a3aab6c51f0d3155ae222844109f955a632d85b2aacf111426c55658e121c5cab1c5230d5150761c5941d04da21f2ab0c51d0d5132a64e08ca9020d557e228955caab7145caad46f3a49a140a34cc4b925bd1a5634c86f30d29557628b84b909f9556e25c9276aab306a40f9555781a208ba979c72f25e555562b08544aa9f04f428d8ccca5e715fc37bc84f109a221443686930dee4bca91dc0a5054d336e91d8cdaa76b1abc0cc86d5276a073a9f9c38527e548ee15682c5228d294e91d8a52aa9729bc1798a768acb15949d054e3a9c61a4aa9cc37107161a4c3368a72a813043ca044a8b87061cbc2878a8aaa6f143c3978584aa63051c1b7540987e2498a783d4091e0d53fe3929326a8b70c0c53644f1826a13c2a26c3ed26ad4c9e2a88bf707e2516a56dd44d27852b3e55783752a1d19be336840d0e12187492192cb19a234a418586b10e4a19bc71040efa66a4b2c12483cb01dd2a2e1f68a8a95971c2430e924325962b6c5658b0a8db719b439683cb0332218456d83f71616153c36d81ce95971ac4a4794fe82eb08fc39987090c3a143ca8781750b0a490c965884d15962b6443686b10da52a2e11f8585109a1e14087947702d2081406d81ca90c310344304809a64e160a0bac7332a1e143c5458acf0b0a05d408783ed10962134a3b8169102a1e141048205026212940e5802d10112abe17b8303155d4dee64687110c3a2aa46198c391836)) (q (ReplayFast.packedGroup 6 0x2ae63988420902f102c40b4a939a322ae45498b829573143c2868d12952714245bb4a8d8baa1192545c64d06452a26397873119d529f65ac837b16c929e68318e3c828b019c0a24a759f761362379d56b0de529ce539922301da0e144804a73936228641c1890c93830f341f183e5177118d697285d508dd0eb611c9262828b1c7c388871d0e12270203ac709000e01d41d681450c6a189c3128f27049610cc955838d030e05c40be953304c60ba40668a730082334c0f7959f11a616cc26c84c1265929ce3848f270866001c52986eb2b0d209e04f809d045d051603a83ad0c6a149423785250e123c9c12592ab071a10cc313871f088249140cd94c3028a521441380cd19d2234e4b983031179098e38f871d05c60b9413148a78e3e1c7429a923b250518d654c83ad800e1c2403a93c52b5e2ad4ad392e90e2e4ef41d682ff06022c3456a8ac50b2e18d4284956d15f118d61bd83011d22165a1d6c0070e1201d49e295af156a569c9748717277a234c181953515c62b345748ac1075a142445343ad86ee19b420685770e5e0c0c388861d14e60eb440c884f10ba201c31a8201047215242518a8d08e214c49d08ae694e70c0c38b88a691a7001c3848075278a56bc55a8717277a33c46758ec12a322bac539850911a529ce1bb872f2b32213c1d688d293834c1414148d38e2e2854670956d25d1233e28f92ae914f55b4572487d89b2192c333486185060a22418c38317d520be10f83c881df156c29f407581de01d417a82f7150101d603a80ef14de0c0c59e45f5aa960bd417f8b368afb4fbc920948881df01d40778ab4897b16e4a7640ef81de01d463285f50afa0bd407780750979205e2b892eb122512f6998850f0e5e4b2c549823315321c2438b951b0706043c1f6901b0a92153425e8b0107164aac2178213042a0fdc9348fbb06d517d62fa80ef00ea4cc22fac5f50afa03bc03a88168def1cbc37b48178e5e15c417a840f0e121874a8d8a93161e2a641c1824924864aac56e838b0d624efc9d28ad48beb17d42be47b58a9a0664453475b8ab651d22fac2f501de01d4287872f047e2c3ca8d83832afd15f603a857d01de31822bec57d259601d42fa80ef173d17d603a80ef0be91d1e80182b3202917d655c8a8b188915f607780750afa0e0ca8d457d81de01d4384861d0afa17d46308b9f18ce312c2b8872f0a1e490c206866d189e1ac4467885c8cdf1544a5b8eb88afb1c242be85f598c2319c287958d2a3515f65cf8a9904920e2c95540ef80ea03ba29ac603054903be55d92550a6a0c0c17b8ab501de4b2c544850f047e2a643848717159e201c936884f07161f14955842f042a0f2c1fb836b15662abc184810f0afa0ab419d453587062aba077c2f706062af455a870901de0dc40ba92ab04922a22077c2f706062af4287823f0e5a201c0778aae8973006c06793c280eb14d425c80750b2f33ac17f8b068a6b0c0c18084b900ea2ba225cc535097201d45c14535897201d495f44b980ea12e46938303097201d458444b980ea165c25c8d010aee14d465d941d186514d63848c9f04924aac1b8812f0cdd12e625c859700ea327a25cc59700ea17d4a0e853509711b6e16282c31f0d14d61c180070e1229545ea8a511a022c1c65d92e9021e0fb42bb812f01aa14d466844b98bea165c03a8007283a0e0c38b8a5517aa29446808d29160e32ec9748233021e0fb42bb8725025e565c78b80d50a0e344c66884b90a0208740a092dd05c60a7490b828a8beb165c03a8c328b2f0c0c03a859711c617d22cbc597283a0c0c03a86db0e124cd41e592cb0e5a2bc45698b0b0aee19b43098aca8db7165ca0e8f4d00ea1cb418187090c3a1c5c5788ad315862a442bb8233021e565c2838af70972140410e821508661b6c57f855b254d17d61818075000e2394974459780ea54422bec239032e201c90983ae89e30b8c43e44c3a8a6513a24fc2c5055a40a20bac3f326ad044611c8583109e21343e5878506aa08142cb40ef909a21b4427888507de184c9dc40758e1201d407781112a8630e4955842f283a09245ed8b0d016a2e2465f812f0796090caa185711e9a03b4087940901aa34b41fb8cd6822303bc03a95a10e221c2430e87170e5e05d40888a8116b22dbc17f866d16ca4aac2178213042a09241e58b1b016a127cacc8c511796213c2388b7d105e151c25384c309e22dda24fc5070a1255c45bb411182ea03bc24f8ec106fa0444575951906fa143c39788cf07c21fa4420449f8a1e08fc0ba872f01de01d4ad087092556092424f8a93158a12f656a837d021e565a24fc61d0e2e3d3424f8ca90af9127e2fa8c1a82eb03bc03a95a102ea2a0417f8b2f283a2d920bac23f02ea3c9c1369519070651aa0bac70925565074109824926f503be03a95a10e221c2438b830301de54d4a4e92ab283a08545418ad701da205c283957115f503be181830100ea568438887090c3a03bc0ba8a7714e64aac2178213049229ac53883cb0cda1ccc2b8944d150a0fdc53a886114fa12f42ae854282eb03bc181830100ea05d47938ca9159905d60778f4d01de05d4ad040ef86060c04077945b283a29da077c30306025684077957d07062b02077d41d191a0e0ca7a4075ab4215c438483712ab6127c03a9543161a32fc5c4812f01da03bc5ed83ed021e) (q (ReplayFast.packedGroup 6 0x3c3c74482b31ccd1f86010801302551f6e7448e331cce0ab470447c1847a090453f41c983923e040e38fc08d2300e422443b19c460ec4348447b88f630fa348ceeb1b5d0ec624a8f35058a3a621a8c6e90dd63f9a19ec72b0602184c9f1811a841b1ca478341ff965e2e640878bf482670ddc18586b10e4a2df43e08891067a1b4c09987db05720ec2099c6b10e4a0c2c1bb8b7d11221b4c36a866d11061a442db87c11a6a53c4283833d007604345bb81ff110e1f2c1a88f5b1c421734096820d02661f843158b01186633ac5c18397251d2c062a881131602179a0ffc377061607fa5bec7c70fae2df2952c07b254a4f2aab4c21525554ede33195688ac3105c3138722890315849db41b183621202ab6c13d2abf091c0c5555d896e1502a0dd41b0da9556e1c7874caaa30e6c1258430a88b511421045fd8886170c2fe4481835a00aa077c48101dd4f1e0d993c6aa97157470a55438ac214fa35fc6bf0d8616ca001c5770ae6000a2fec5fd0b6554e62bb85730ae233f267cc5770aea15c467c400390061d0c40787f308f2000c2275537814200aaa9ac5770ae617c423b54b38aee15d4a5955199072144aa88d3612a1b15cc2ba80f3095d03fe07f802aa9eb1d0ca5254eb80a2115aa68c6450625530e34785eca9831cec21754b78be211f2a00c5cd009e1fcca759257199113ce403940109e5339e1228ce6a8f7105433d8722a8ef19a438b835504ca0bba91fc2ff247d487690e8282a8d71a04281545b888a12ec9964c5f877e317aa08d41105d5514e2318320a89f1674343465385d6498406782808c9f194c32787228a0b19f439186530a09504606682a88c9319243238722a66f08d41f99336a80b1af41e4523f84820fa491f4859846a2162769c12102524cb2767ced31d9e08ba9f7c7ed10a6566233ac6770cea16ca9f1c6f90da54f6630f8636a79f0e549d753bd8cf64ef29e5c30519492a7e098850d153d01ee399959880f319e4281400180f6000403c53c38bb21c8a9dfd2db03e5048e091811d082e4cb411781a526c94eee4d8830513854ee632a802b265a017c17742f184b20bc29d5c24122214ea62218498a6674ccc1b753a5a9a213629c7c241247d4dee09d8188a6e34ea4074536d8b32168c30d536b87ca1caca22943690ff17ec30d41ff83fe07f443f4b778fd21f943e587d716ee0d4a91cc13b074d00260048db282371cd49dd841e822b046c0028114839307140e4902e9a53110491c4d1d9a3a34a42a78bd4a6cf30dc2a78b96a22b3f3415b9114a6af00bc22753518b7239821b1c10106c50ed612283b49d630bdc758500194a640028a3c603228d40a62e09028a67319f4ab84a898e5a2a227adc37d1eb54cc631193caa43f180c90f531d806221522b2c6bb0ac94bae33e956c85cf1a141734e418d863902972c3f927b14a9e52393e2a50715cca86525f8882497a92ac57328094906284947a933f291c4cf523d97764b9231acbbb0c6948e62ea85b2a44745bc7df82d1210d48661689074a42f1cbc2c05079a2da33548435001a472445c91e82b71f9d3ec67d882d1057e41e27d8cfb105723e527a4d2191e913ae68718eb920013d267a48f9305723eba7a4c2d11e9148560b8822e984730d4611850d1659484e0b3936b08393d7602f8f5c908b154c42287f69fff3e2415d90649d4f3a9c7ff4c6798ce33b2905c73326ce18da8e4d1c91662142459451c98a1e4f3a887d10f19494526597850b1849451e2eb93509fbb42c47ee82b72255445e91c82b924793d2615f82d320ed3b067a48ec09d4f3a9c83f82bf1f353d2615f82d11e913ffe8a38fff056e4372888d38f221f4db462e4fa3859a0ad47d150df9f1a40140e29094a0c70b5c973496d923228cc2858a5092c723dc4b1850b12d9418615c9104a05316f42dc90e29f6f16ec2df85c124153d762eb827e9e870ae480e480ba2220ae48ce447b901611ea79dcf6f1e960ae47ae4ec19e760ae479c4eb9856e4522712cf431c4a3d62753c2b91f6d394e2f8910e9c7b403c0ab90ac8f2f220401987969b6f3ddc8fe90bf23ca34660198e3126e22152569ccdf15a5344e84b911505724682678d10b0572422a670d08d0572443266fd215222e0ad484c4cd7a2120afc8be4cd18576486488b4ad3a21245f415c9088959f2b4c5674cbfa316466c8bf8edb212532ee0cc854d0df512f602884bc9967170470d4ca99f92424c15b9110994b1cd416e4c6799be14345b14ad395a60e14ad44c5d8e6a18da62dc733139131561228c478e6e1614952941e988b1e240e54bc1a646565497f4bbb888211ba5dccbf724263292567cacf123d2e7e2e18828961b1cbc284931d0a2121fe5868e208fc3102c3368377061621fc3e887e116fb38845bbc20507651c5638a94f0966f015c1354b1b8706143cac94b0d9ca61f22581c3d707b22ef2580c77310d11f363d787cc95ff0a441ae828a95f71c94120838129221c54a1f4af981120a2a57bc2450b092bce24986f0828b1c7c38e814526720a0a576c51724ed2afe55f955115d92afe579838106f62afa579d3ab01d9026602b809895af2b5ca60838506fa2b3256bcaed15060de456b4aeb8a163172573c50f0a1a316a571c14b1d4d2b7e7dd949b09b12b4ead4837b12092b3e50c837913cd2b2e83090df066247223c9c23f0f25) (ReplayFast.packedGroup 6 0x25a41f688c492d3111422193c711c250bc4b454498e6615241ed89691bd7184ca4449698ace23c2083c8d90aee1524221844512d22324206810711da1cbc33688e90c3e5124425885b0d5637ac47086af0ada23c2a24c72f29c215fc45b850900e62372083c73d0ada167c01285ab24864cd430d82a903de400206ac07101aa23a408388e5106622dc39e823f2be6576c9659243266a238447888cd07961ad42a59448820f23b447488d9117e5074464810711ca23b439685771192103430f866d2bfa216c42594e10a4a22da083cbbb020e2392afec5af0052110c22286ab0a7e238435a86af119a23c4191958e820f01bc0448107116d25a6a0e88be81ab01c406a92cb12d157eeafd8a590e662982afdc72d0e5e29524b4c969049251a427455f98a2e1a1a4b4d5db12d157de92793f692d3167c2d5861b088611144ba897d12d2567c3099193232e14b48cf44e98b5e13a2a2cc24928b157d612483fb25f9035603880d5004a006405e4dcf9b9e2972af9c5230e9700a400c84450e9557be1be950e81ab03549d4859f0b56186a6e7c54d14990d4628588f481ab4ea437593a90e76183406a844118e210cc986823108de141c1a8893b128e250c5f195f086a302d46e78fcb06a20b047ce4dcf8e7610cc10b94c118e200a400f85a70032110423786a52bde563c6e782ef025601d40e455ef8e7610cc10b8c71005200942d580190552498403a812b2bdd385622184451c2957c630f8c5a81ab110c24c95f3283a16bc014859f0b5600644f18a27128e186c2bb873b0646270c9e2958f07da04ac48d89fb2be204bc087837501a957cea0e85af0052167c01285ab00324ea430d873b06464f14095958f05520c0caf8892d126624bc18591051f7a0adc842558f8e760fdcac792feabe302d4af7cfcb0dd60722af6d5ed0a9e154451e55ed9286152c49f55eb8ad224daaf4c5671439579e09e84feabcb1474aefc6792ad5275622084450cda19ac4ea8d9114152576aed8a0c91630b4c16493f68e9704ac26c4071942a2354181807088bb159c24c4071942a281c46a82d512ba01bc0388523177501c650887330486187c0618441143201c40398a0b0a1216144e488510ece21d431c8525284d01ce2208445027a147c27f40719432284439982430c3e11042218445121a5384287807100e6212c42889c918a220543b388750c1a17c45e493f70c7202bc04a85cb0b6e12643a584db1b22447c22e89d48e97243450c8a11116210dc50580b10ab62834255874a92bb281c50a88d512ba577c50e495d91aa28544ae95e5140e2844061824301ce1d9c4288089121a1984a708a18abcb281c06184411422090c073876710a201ecaf1c50708dd577eaef8a10aa97110c222954aabc327bc35793c71419577e061824301ce1d9c42893530c762fdc2a48a0d2bb624daaeec21d042a07d2aecc2952bb1576e0d48a46abb34fdc9e982bca44f489c99a55d7a5a63eec0829268abab0e3c33d836b042a10d2a1fc19704721cbc2848913109e212c42688850fae1e1494e81cf065650faa01c395280554c6284953125d62a8aae9d059217157461239434aab3091caac55cf8b8657029a0c197268157361c69320ab9708e42a688088fbb154411c87dcab8b57144b94bfb86fe0dd45fd55c9a5a60dba4cfc55b133d571e2fc85fb0e455106287812f06fa5102aabc8272aad2c6e1f88b1aab8b256c18288bcab871c1c95555c1a5d216cc2ff9260ab7f42e41618fe4a95f166ca5755bd98be10a439155bba8b6042aadcc689074956dea0995b5821249da8e4c4bb09b131be63791c906f20dd464255b3858a4a22864c33727bd40a638b87090d513ede7db9029219616dc86455b18cb2197c2d955ad9c1a334aad5c73d1b5d56a65ed850f17a9569e60183751661568625d957ca3932d3c1b98b64984747246114c6f98de2d641bf8caaab2b176433c8464ab2316e4223553784b6018422080412a6d55fe0f59588aacb559403a557d8cf21402abdc2ef2aeb001cac355218bfe5482ab8c44108be4bac2d9555b8a1e2cbaaa8c5b90b9a3af2a98caa70a1e29b2a90d517054a02941775343807a4d0aa78c0891689148609e86790a421402a68c199153552d629180eca8c308e42a68582a84717fc5ba53418d6a2a6a668d3410229227e1e592ef113e3342447c3cb111e0b04944488f911e42641668fcea8271a14a9853ffaa4238c29f6c24b26f5290e1ec830b148651848d553e38b9a35ba9eac04f29694f3e1128217010a049c0c553cb8cf64f3a9b8c24107ce02d49b847878a9e1e1a956c73d2aa12c0e39d83fb27d92a6e11c854d258a4ffc29d49c194e2022454d43d387a627045818bb2a51f1bb424c513b97120c0c5414fe78012192243dc57b10f51d6e25b875a9f630c148884f358c26482a25fc1470d0a49ec1b7826d074d06b60d684bf0a81398627d8464840329e45c440ff8b823982074c04301fd038e071820101d13c3e206812f0f013c1e061948a9dd7030ca118bc89d33030c9564e8985ea03040724e678d7a4b3a711c3ef248d04ce1ec81329c131cf4aad4daf871e19ec3544d998e662b1c03d4ceb846a4f525bec0f729a106860d0822e96ef504c05b42f184b60bc2580c089031d220e7d8913b21960adc7f947db9d121f6c78788831c720b2c6cc48838fb6)))) (q (q (ReplayFast.packedGroup 6 0x111407695df09b219844da810d02fa273c3a589012bb626e450689bc8bcb1e643dd84d71b163b6c2f247bb8f7616ec2e092068f771eec7f24edb807a00ec86245e59db61eec3cc85e5058a0b0c9ed8ff1092e48222f2c799088217948bf47bb84ae111486a86450f753b6e76d8fe5a12642e4ae982c9092e437276dcedb05820b3c166919d092e3f2276dd177058a0b0c8fc84971fc9362e220905b20aa403c76d905c8f3311043cc825f04c20cc46c584d720aa416c82e8ff7a9d252826c5c79904c2097c1c395671b1639de2218445239e47548e98a2d23b1362e3cc825f065a09841988d7f177600a400c844502fa04ac0f58e771b163fe416191949cef00640148bbb02fa04ac0f584431fee0b0c8c84d8b803200a45dd817d02561e6412f832d04c20cc46bf81eb1b163fc4161917e9b171e6412f832d04c20cc46bf801900522eec0be812b03d6113c3f988211cea3ff416191989aff110c22291e323e647bc82784d71ae747dc516cd731ce91e661848443088a434c86a879921720fb41f78d7f14ae135c86c4799888a435432282570f761e623e9c1ed02551eee22090cf0886434c862859f0b5610dc26b86ed201e436c2dc85cb1cde1fcc3ca85f10c3643723ccc44521aa110c86990c50b3e16ac86c8a2d1cea53cc9c990dc870f00942d58443088a0e1c1958329201e431486990d501ee191426b90d9145a39d4415882529e61efc40790dd296241fca1482a900e20ea41b98316870f0e1c73b8441212617968c58edb23350e1e01285ab088a1e642f28071070e0a9c3e987b916fa435415691408bcb39dc18085e51cee1e64220844521aa433c5be87bb0e8a528486d4799868a0d1c6c5879900e1362e01285ab245e0a9c83682ad21d11e661bc82ff13822eea2f2c0250b5611142e082ad1b161e643cd87b90e8a1794907914501ee191491345e5804a16ac220844529421794906913d0b1e03dc913c2a907520c5273bc01f004a10dc2d38441088a47fc90190c501ee19149138345068e440c141917f00e2481c15683010b9616ec89b85e51cee218a913d0c5088a480c22091ff16fa1eec3a287d5070e481c8bf85cb0b760c042f252258cf60da2910c1a70781470eafb807aa37f110c8c851bd8cc2296225ac5750ae612d2567c431159d09ae02b85d304d60d141a39233236d445e06189b29b9f20cc273497d977602244be4d33872a0c8a5a8c443088a470c8df852d23792cde03882a6945b110c22290d30a5a4352337c7290cdd287639e842e9433172c9ff4a158dda1362508d4f50fe528362a5934e9417135c24c4a078b7a22024f7c61f14512756948844e927724ec71f8a2c936314b4a58498b8ba62cda4aed4a91cb924de4f58d911475235617f937090e30b2c3eec0af0da3183488b44ed881a103c4c244e79422139c50e86d11c2a283427680af00e2489450a898b11aa030401285ab048634cc072854d0ec224dc95a92cd054e0a543ee44ed94221b4427647dd990e27ba276c8d5048601c44c58a150c4248942738a1d2752183462d84ed0cc22862368d5e909cf1b4450884e7126e15242a5895c8da3139c49b85690da21834508872900e2262c9d480af11aa0304121858310a21d9c91080e48da3284439484e7126e21c4038898b081e1f744d895db141a152c50389d51432579450586d11136214c3f185830afe07f426fc4df0a75281e394857110b6224436849b189ce57aa486c2432415139e2738a1090e3110c22286b12bc1139e3ee84e714321c944ea80711316103c22184450ae208e42a884ed0b02212c429885f291e57823eec0711362262a276c5090a1e282c039890c89cf21c4038898b081e28442b8872904721544af28a0b0fba28340cc86af09da4954503862310be137c273926f0a7513b60cc95e5141608e42b880711316103c2c087b5109620f429d84ed10b626c63108a1490e301c44c580c111a91f765088443088a4f1c4f78b511361041e1c693e5076e10b206ad5ed1b9e2532038c07101aa1f744388569020d38261fa9226820f24940838399072e252447a95ef1285041e0838947125a16bc1a280290646152401285ab0032250c9a9884f0f9638244a6958f29821bbc15480bd200138264a184451c124aaca34842d0e0e25241e583772bde4bcc47a85070a124b7c49e4e099286085c12588f5025e0dd4af7947712921cf4ab148718fba01c443880d49bd70d7c140496992d2247c4f38949071a57d24b4c5af005225a447a892f255a501c995496987f63824956890490e321c44b4941d259624924b4d2cb125d21c62d7859f10e21a24333487192d221c44be4969a83a24bc4f38959849251a2438c9690a9225e44b0892512aa38241f783f52b3e25d44ac87270c3e21c46f54969935650744a947dd80e203544b487dca85f143c2858a292bca287a9f2c24b071a04ecae1836a977315c42bb8a2293f7142c9f247dd820e02d40db8025003202f411a85490b3e16ac30d87dd06063f3c3098a2d018603943b3885126a629723eec0b5088611145138a6507e650bc52093c713f6295435892f70fba0acc5dc542f846a06640e88785109a18ec52a4787939e26e4393861307e61e1a4b4c56701a923362208445025e04c44ef8d91146121c64388d0c820f23944748107117608e42a487330b0621344369449119a) (ReplayFast.packedGroup 6 0x1c1c387812d043a08542a383d10bee0d4c3e787c70fca1efc48f8a49145215a44a48233033239544d28071148a159c53447bf80b211042228d910a0e577c0ce956b0e0e13fc10a83d10f7e143c3e988978ad223d23e9c507033a143c220844509fe110cab5890f043a1c3c2a389150cd204b42fb83530f8e1f943e78239033239543dd88fc8f7f0164283956b0cd211042228d912bbe067438384ff042a0f4409685f706a61f1c3f287cf088608743878547122e28f45118569128608cc0cc87bb1caa26623ddc07107ce2ae22fbc507088211140ce95df1b2224144f3850f13bd0f461b88ace80b3141c02c95df0dda13a202cc5af0b3e016434486ed0ccd074e2b38a3a80b30f2c2a480290032110c22285f706e2016408681ed02561efc27381d3072a25243e987ed0f120f443dd89ff278e29223e9c84114b1074e00c81ed005204ac3df84e7021a0dc42a485af195a074c1ce87d312c9202e221844507a21eec4f993c7145d1f4e3e991ab12a91f4e27383cb0a921f3c3e387890fca21043e988970f7624923e9c3cb0a9215744a18a3d0f7708dc0cc81ce83a70f2c51c894913ce1eec11b91ab0f9e1f1c3c487e503a60b0c20e47bf872e0e6c4bc40598bee0dc402c85af0b3e1bb433387bf141a202c44b839b0ad223543e98a2d8ab628ba46ac55b1229225e1e584e7113a28bc4ed91ab0f8e1f944208a3c901701642fb86ed0b5e167c33387bf141a0dc41e5880b0736139c5168897147623548d548978a92526441588970f9646ac5184a2d93d652644ef48d58a921f243e3886d0fca210452e882b8d5e1cac36a480b80b217dc37685af0b3e199c1b8880b124620ac273839911f1202e02c85f70dda16bc2cf86670f7e0dc446a84e7073215a44b287d39016142c3e948d58a56152441588d50db128361b8854926560e3c273889d0db222bc415892311ab142c52e48af922a142c51e489d888611149e3855f080120ae2a494990d5e4dac48b47bf8b5e167c376866706e20f2c2a48029088611141918325072a0e3c9e384e70ad21efc4a68923149a043c0cc833f2a2a2d523dfc7bf0d5e24fc48a810f2af229123dfc72b26d61b5447a889d0fde291236cc5af0b3e16ac2d38911145e28ec357936a8bef016428385af0052167c2d585a70db215a42fb83230f7e28e4488866109ae500c12584068f7f16bc0148325076e110426b87bf115e20ac15b8fd7066e3e0a415d123066e408a3dfc44509ba1efc4158445066e3e1415b9026915f110483d8f9705624232415cf9920fa0afc24890d68f7f11148558fd9056e44922fbc0590bee135c3df45f780b21bb42fb8a3a8f7f1104222880b0f760cdc8d284dd234d1eee22084452142137484f46d980b216bc2cf86ed0cce1b642b4850b02961eec3df87d310171104222904509ba410a3dfc7bf0fa7043c4a147bf888a110c2d78029064a4f1c37683cb0a92250c51e8a5d04664ed43938a548f7700a400c87d28db301641e585490b5e00a422184450db20c9433093c7147628bc357936b09ce0fd449e810f04664ed43d4c72914611b6602c86d90edb15a449e46d98296141c0148019036e043c095904106fe0dd427395ab13b117de2b4855b127a28c4a108a2e8957102420780711301024641e857509ba139404842558e6e572a0cec441088a579a063c2ff016a351a02cc3cb0a9216bc014859f0886111437684d70cce273c3dd8323064a4f1c1db89b90d5e01641b88395071e2404273872b047a511202cc9cf088a110c9e389b90d5e0ea428395df136a22bc1e58549086e11040ce84dd09c212ac3df880b21523e5c80490cd20f600e40ad8095057e17dc73c89010db21db40c793cb11361ea43a0806f04ca016406382549017141caef89b509ba11042e0880b1fae3e0c412c15b0899202e28395df136a202c480850b1379202ea018247118a02d449647bf88823fb486082b7226506762228443278e26e41e5819d226a3fbc15b90c2833b273c3578549088a270c97087bf113642ac7cc900d0fc6056c01c84490a761ff40ce8da28f7f167c2d584450f7e3ed430d82b91ff51efe2cf85ab088a0adc168861b22851eee28385af0b3e111433395df136a1efc26e87ba8f7f11048d9909f19aa46ea3ddd1b527be42823a8ccdb1016424a2f2c94311aa23921bdc2230e4509ae1358387064f1a2418ac5af0b3e159c333426b870e09ac18a8bbb088a13641b88441088a04340be89bd12021cbc11f95971e2e26ac6c889b4862b09ac1c3868906122eec2d780290b3e00942d58019088a199c36484d9021a05f409581b725ca0aa418a825f065a09846bf92d503d63a9a18ac443088a434c86a8a5721b109ae1c386890b5e00942d58a0d04d60e04193832b065201c485c900f054e4b54a7b8ea684d7283418a8443240248142229203088247fc1c3801f0b4e39d441584d90ea21efc1358b7d22060d141bd807105050c5601285ab088611142f290d321aa436407b86450a5a12cc41588250f7e203c18a94b107520aa483f45e5870e1a2422284d9145a35cc2f282c10f7646fa6b9c5af004a110c96a94f7093128b61c386890b5e28b48fb92d524220b148cc4a2d858246623ddd1950f3300fc2e08a2c8bcb00fc2e08443088a47cc6b991ee870f0e1c3cc85e50f76283685691cf0b8200fc73b47bb9776)) (q (ReplayFast.packedGroup 6 0x74a063c971086e073c02c80550a0e16bc2cf84450a12031c4a484d9021a03b43338e15149209541e581d084ab066412a84e70e764f144bc40c7839e016428380c703a62492063c05909660f2c06392ad09ce0f8c33089ce896712cc02a84450a0e136408684df0a9a066437d8785109a198411c92c514c9137e2a682390e524ed2259c05909661cdc6e744b38cc2016402a8507088a136408684df096615444be44df847201542218a4d1372498c9fc9326896704342218445278e291c29f949b032a1aac99586fb0f061e243eb889b0daa273c50189a313d510de0e7805900aa141c2218445127a136408689b5146208e421b86611476154439483f1276a28bc9e389f3293613bc995830b13b110de0e7893d146208e4222850700aa13644da810d0b5e167c51c86670e5e385451781990a9a0fb440441cf839e01621f5c61f1f61073e02a8507088a049426c4059839e28c402a85070e9610dc02a95db0a0e245c51e83eb0cc226f42738a5d0e7a092402c83f513ee36bc4ef837514850fae02a8507088a1364330810d122e26f452e8131047a50dc1bf87e90ef2058c0378bba839f015428384df0a160fac3a586612bb6248c48088af0a961ca425984e7048a0f940e744b38d5e1064124807100b223f41e583f50daa12cc48444df80aa141c2d7859f0b56169c488850f14721d2c33095db147626d4517854b0e521abc36c807109ce2644124805907960fd436a89f30967224414a9418893b074c4b8447d85020bba21bc9170a1a29621f5c5090a16247a1e8ca23285e243a02ac49300a90d4610e818c83a702245dd40cb906e1122063c3cb07d64ab42734055886e0154283844108de01bc4728a23018e0d440618235019601c418293871c7d032e061832707a231b2062c409081e01c44cc4055818a015418485490a0e1104284850b08de01bc065824326a6074c42888570ece1fbc07380c30182263c2b38569127601c221bc0c50aea01541848a550a12142c530891b0ace15a42ad932b14ca251c52089e30332103409a823917ee23a4513935f10950f4617b8998864f187c51141d3860a0bf403884e711fa20cc4d240cb8a1614242ba88b711da4cac2b385690ab6232447888bb11c2103433886af11b21ccc30f8326818b141c06295df033a032c0e988970a1e0d462b4894283a715a44a440cb8882141cab58443088a13fc10e870f0a8e17dc2068669033a577c2b381d32bf6032c52c8a4914d229844f785710d5e0c9e42f885328c1032e119840d0a1e0df451e8a2314aa29742b981990c3e1abc94d885b01961f943dd899883a7245c48f8915121e2ee4491872f0d5e518448d9447109503fe18282fd01fd070e5dd808912c903162d7859f0ace199c5188055018a159c0e184e7061215244da889d145e28ec36c949926560dcc4ec41c38ace28ec1e585af0b3e16ac2d38833122226d43b6823f0e52152408793b5145903160e986c9018a070c51c40c58ad224f402a8549018a139c0e983090b5e167c2d585a707d626d419389d926562444087943727f6202a193c72b07d6110c222830b06e627cc52293c70fce28bc43686af0da9031639e856714761ea4062821308620e644b240c58ad224f420c8567147601c44c880550612152401285ab054e0fcc1e08f490afa27ca02cc73d086501561e880550eda015402c80918ad2159c4a6405980aa016406280910ad2250c1938509129103162b483511285024604880c500721efc04a85490ad2250c284894908924ab43fe84e70ebe02dc17f937887bf15b44a14327a55a139c1f2892c83a30f8c63884e680ab0c9c02a41c38d1213a207fc071132101561e885490886111402a80ff146228bc9e3855d13e628ec3588e430e520f7c3eb88910da903fe02a805901fe031401285ab088a070c26e8f9907ce0ad403882a71f69070e01285ab08823e5c15a83e7166e3eca07fc0ff038611040e884dd09ae0b3480441d189ae070c22282cd201903fe22084450f7e0254048803908921fcc3ff882108fa52dc2ca80ff092247d207fc4dd096603cc26b904c8123110422291e109ba477a02ac0550122288a063c56714b9024602c83d103320154048854901fe236439b80c681ff0f8c4d940c5888211147f084dd1fc502462738a1f0a1628a4956890e80ab06642b983d100b215242d7859f0b56169c2b380c5047203fc03884e7012228e451d8991255a1abc394946d081e188c06589111096215c6f6883d0e9e216c787853b00aa173c31e8673100a116a048c50b047206640e880c3086e4ab449188fd0e52188c0488dec886f08e40cc89a514c257ec534840f0c461abc26f84e11535074647692ad116d03fe07f8a3b07d61cdc11c81cf8b062134436882a81ff1cdc2048239033215cc220844507ce03fc04891e909c22f12048c09126b103fe39b8239033211043df849d1012339c85a90c923bd03160cc84370882296451888b314ba1abc3e98409046e0fac3df86d70f121f8c92a81cf03a214ec24e803501e642d48ef80c50fe603fa36bc3eb0e561fb444d8e3f0dae1834ad944df8ae608443c7885f107e137a3e9c6af033215cc03884e713324ab420780cb122e04c4119878f0f1a20fc40d853b09ba4cc23dfc441088611148f384dd23d90f4602c85070882110c2228d912ad613fcaef819d0cd2) (q (ReplayFast.packedGroup 6 0x7e039814d071e139c00f8441088a364400c8055123628d44e1823d02620d045dd806f07c2484a0a6c0730a46006402a80250b5642b40a68071054e49f20a6c01f123611042228d91146a04c402a8bbb00de006403989c30cc20f840a68a64803f007c03983950032015420c81d30a520224ad1916883a713b40394019803213a200fcdcf00e5006603980190a52074a00cc3430032245c0378019116e090c02a890f12361ccc181801e89d301cc02a84e90a522eec03788bf12e225d4acf82430e66007c4b044ed8a522eea274c01911f112ae18083cf188d007e06193d6803300640a58371004a16ac1548343261a007c0388bb106f20dfc4d5401f80e6052c1a1930d06e212ac273852300e61cf400f85a71b5e2182255c07306fe2674291849d80e61a2402a8441197d0d0e5dd83418a4601ca135cec11c49073e42493d30ba103563ea879a803300641bc837f135600641bf88c501aa00641bf823d039e106402a895313864eec39a826b00de039c3b389bd10a25662135d56f00e5073e0e780d500320dfc1b8898104d61cdc4de426b80e6102411e844508864f1c2208d9104aa0be431189b5026209ac4dc8055068206644968343057a1ec4429959913790d0e1498c87139e01541e689bc8683188c17c823d08121d3c3c687e50f5e4e3c14d83cb05264be491f89ce84d7065410e878d018e1ebc13282de839f00641bf89b281ab00641bf911700320de4464801906fe03541b8952d12a5035646280c1130100661b8807309ce1cf400c842e818f19ec1b6401986e2139c039873d062a09ac2228443278e0f2c00c853b127e2534357805501aa50944a14019888a110c9e3844100e2139c1b8826b00e61cf418a83411b22095400c8025029600a409583cb04660d0c08780bd093a06640e780c7135223c420780c1016a1d3c3c181ca893b265447082f5016a3e020e7c23300aa06642a78b550f061e14426849d119a073a24ec7290b010d0e2228443278e11046c8826b00e2273c4dc8981136a04c42558055137a231439480c10f690d061e58341068608cc276807313d6276c4d589850a9e57942b9819913b22d5409887830e9e0304464434384660dd446289c3016a1e1a1a0c92d06ea24ba18ac3f50e9909ae27383f729810736019930a83871cbc2bf416589ea1a1a08ccfa31ffd031617f93f681230c0c31b407380e62964039809100e22694476805509662982048c0c500e6296420c809100aa29cc64b40c580e60f84076409180e614945dd808912f101ce04880c500e614940e140ff82322bda062c0ff09d2145c2b38055177601bc220844501fe3644062872f09d2552c014801909b248cc135812b16a2059448a8fd313b503fe062809109d216bc2cf85ab0b4e244451a823f0e5e5384428876710ea110c2b388dd143e03fc06180e527f24f62062c09109d228c40398917088211146c889df06fa04bcaa58a3d00aa239411d80c50eea059c037851717750316472819d0ae603143e3874f039e38840cf830925ca27da048c091039a149424e41cd80aa02442928bbb011213a4aa585af004a110c222856709b204940bb92a902fa126496a86e30862139c79381cd124a46642a689b884c30f5c2a6943e839b09141c08b0c812302440e68900839f250c06288e5033206743a741cd8262073404884e92a960154255892d137223144de872f222e1ed20e6c09109d224040b289bd016308fc586409189d20244058891702ca073c02a8e9082cb0dc4afa8a7281630244274831511ea245c70a891500aa1cbc489884f110a144445b80b50e5e244c4268785047215340cc8bcb066a0732048c09109ce19ac1f0823d0e620e0c02a8dee812313a49658131070619ac274809101620594119894282cb19ac1c18131003200a409580b1083201c401285ab054e1b2402a81650eea1ddc3be882d0f862224a318a9f0ace3c5c34a872d0a5e110c1a0826104be151c8109025089e14b4422434188860d041a1900b07da295a2a3c26104be0ad419f844329de218c43388210ff639d422790528a5f172c82b90110b7200fc75e40b180aa1cbc11f94e2812313a40878943047e043c45d80b1083201c408789290182103c09883830aea01540488e15127e14444448853042214bc90b4091821e1b24048453b846608ec45d44ef87ea488221bd375086d13868839087057245ba259c2431b3110de8839087056e3efa1e8c61b20010f3639493ef247d0d4e9ef920884ab15d42b98a2e833b030c51140c788821114098812f126d01663a8805580520064222850700aa01640ce84d9021a04ac28380592bbe13a42838059033a577c22084451b2216bc014832325ca031c1b895f51681031e06385070882111402c84ff00aa55ac0ce844307a21c3c29f812d0cd2577c6c88255123e279c52480ed13fe08fc0cf830b06a61f3c3e48e550f86269469a83cd00e1095606385070882111402c84ff00aa55ac0ce844307a215dc387853f025a19a46c8850f0e5e241448a89011212103435a830b1c421f243e587c310ba34d431183cd03a301c447e40c78a0e1104222805909fe0154096819d2bbe36440148019122e29644ef837d09b2043491980c714ba04ac4de92e513ee0c2c71087c90f8634d41e681cfa596139a063c50700b2577c2d7859f2999016606380590a0e) (ReplayFast.packedGroup 6 0x1ccc0e9825904b61954174861d017e127418280b31e1221c488840b384ba074c32a871104b60964174821f07920c140598368893b09740e986550e22096c12c82e9043e0f2405f861d09ce0d0446b88cb079e110e122844311de0c04309911088870c0412e825b0792232c2048733283e1fb43f287eb103a21d4251863908e2110caaa88de888715c435a885b0d161984475411987960bc41b440b383a602cc78383cb079e0f8417889ac8167187c122873304b2096c05981190c220b4c16882bf283e41943f687eb0ed2207443a9259179218e488f85090a164bea08cc0af0832074c12e825904b64444887849d07960f3c221811905760b342a482f1245a48c48399333068e274229dc0af103a4dfa297c0af27ed139e1a0873304b214ec58e84e715f2242a273c1d30caa1c5c65089d306e214bc12d825905d208940a583a3051601bc2348fd300f2139a29dc1d30caa1c5c650825b04b20ba410b870925564f14a3483710a8e14ec463454784b609640e982e9042e19543849469278a0974388821f07921c5c65083410046005c2a388ff120e240c48e830b0266248496580bd11e60c0c05a8fbc8a8f096c12c81d305d2085c32a870925560dc4a34852f0e2e32841128733051601bc23485030a8e543ca1c813113ad151e4f28a371fa514be12c846d05150d060e9825904b6239c32a82e90e2e1c2410b8ca113c20d0450992ab278a51a41b889192a1e297a1a0c1d30a5e0ea45128419068114ee45a950f11d50d061a080c30486096412d865505d21c5c30e8711043e089465089e10a760dc41bc82870112246229dc737081221046738c970fda1524283881d094a128c22884710a0615145198a3f0ce204d4941452f84ba096412d865505d21c4441789f889db50141fe44e98e5648fa273ca0f1216142c504449d83a60f2c178849d079e27d224ec2452415110e1e582f1088624d41ed89ec88870f3c1f389308883286c1ee89ec86d30f3c4f8434194260f3c4fc42f184ba096c1e083c3043e1c4417841d3933625fc1a0836903a62624220849d083a1fac43a84430c1a263426fc61f18b912760e9898905fe2302221c443088b096c8004443932e074c4c488c105fe0da4220897f068210743f68769015e4fdc4c6444183a62624122899688630cc40e5438784b60e1c1e283d79f260ac483b43c5855a0b0c7d7438784b64eca1b4c1d313120f844bf434183a6262412c837f07020dcc47d89a12796260a0e9c97f070e0da44c183c511f6074c4d0837d07ae0d044c3830b02663d6c4d387c907f61f0c493810f1a690e1e1b4898307ae0d044c3825d04b625fc185909d22360ab48a641d3929e09640e94369870e097412c836906ce1c1cab443c584ba09641e295cd13050f7e39386130da50f1641983d70682261c2d8825d04b626841e2897f06160ddc8d1911921364b5415c91ac87af0d044c3897f07ae0f644d392cb124d0e1e1c5894e8683097412d84ef124e16c42d0897f06824c8c1e083c304261c142188667070e0e6c08788fa870f097412d84ef06824c8c4d3892712fe0fc400f838713250f161cb894e870f137c4cb4341932e0fdc4d3872904ba096c27789270472007c4c986af0a9e0f2c0cc941b016a230200fc1b3003d0c9e28786f684ab0c641e4420b95562a8c2848aa684130f141e086072a5d081628c807883a32d3c3098b5283931a6c3508722833b179c22381698b1a54ea0b3c3f903e9046e2e685bb0bd101ce2e085b9212d015601e805480e319dc2ef4059807a03cc02ad2b7089d00a649589bb0a9a26da012c1c92651007e12e825b0d8a0f2200cc34102d2127400c80730d1201542d780290b3e00942d58167033a007c03884e7054e4ab410290ad224e0e1c15c91a903a2501c30d401f80b2215c3f7801f00321cd4180811a833b016442b87ef02ce007c00c8073073a0e6cad184e70e6a046e1f0841e80b3167c2d580590c36046c0ce80730d1246f202cc11b033a06dc00f80250b5608145dd805900de0a9c03887350bc90816039852902cd067600f80550472201a08dc167003e01cc2cf85ab0236186c0ce86130a4e07460b3801900e61a2402a85af00520e1c8ed8d33238d067608d8167003201cc02a8a5d1d22373a08dc01900aa067408d892900e23a444a1411b833a01cc39c8167003e006402a84430aca081427383011d220f8419381d102360fe435e860d07be1bc2102c39b2be9074603981670b5e00a4192932b088a148412a801f064e26645188a3d13ee277c038867107aa55da0cec01f0032015401285ab08860b5417b82a7033a139c39a8e9107c2107c3f287d7128615946438a3d270227da0cec0250b560b5415381670296006403986890b5e00a4956839b12d20fec1fb940712660a54185911882cf0d0400f801900aa05a40b388b7122e3a4425981d082d3007c17b8303060201c4461416780aa2eec03780732bbe007c00c8167041208141058131119a23743998cdd02d1059e00f801900aa059c93f88e482cf007c00c80550476059c3bd87790ece213c073880703390d0e1218f0a83a70e64144401f92ea007c00c80730d1201542d7802908820d045dd8387064646a48db91c523720e6414294a109ce455c87d886305e6015c629414d81820bd4073401f80e605341c9838f2b46007a07fc73701fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2944013840f0e9e298c394876d14260fd44fc86b1052a0af43d887af10a6207438195990c764cc433484e30a0e28fc228943b14651db65288a250e9e298c3948027079600a462a941f26f23aac3f685490a9602bc40e8a3f0ca206a42388541114a12dc4b6474f804e0f2c01483fb07f2284c4fc941f052a3a723a5c02911ce03045288a25004e0f2c3a5874f14c61db450987370db11db6013802907ee27e405a95d88e9f02d497b474b91ce0bd401444319f1a10c47de47359d62232a38aceb113e901a62c0818a80cb01a403246fb8602444236cc0b505fe3c2236bc63f03e51b560558609054d059e0d381668d7f189434d467d89fa226433e8322891b51d424693c68bdb52ec4c545eb8bda161c2f546b7805e330a35ac6330d1a17b206ec0dd02ba00022eac5d527851aae1c087152921006600c95c08d430064ae7469b803256c234ac01913f903a600c80e88ceb00649db467380321afa0d8c019036119c600c93b88cdf0064769463f80324d3230ec0190ce9048e00c81228bef00649e645e58032521a2efc0192451174600c93648b9f006467445b3803250c22d8c019254116be00c92e88b5700643d345a7803250322cfc0191145163600c86b681f7006407d41438032050a2c0c019249515fe00c924c80570064015457d803216ca2a3cabb18c914ee00c84171c1a4ae4669452f969203b2277c1310e6e27ea273c2e314a512ae16182c51fe5128e01c8b77089d127687582b71f510dee110837a88f708e433741078496041a179cd4f1fcd098e13182f284ab06ac12a44458a325682220c5d91cc1107635d955487d714949e743c3871a4fb21e0c5bb09d50e1e12287c086d3028462f434980320b54014932c8687153c9da43418a2e11ba179c603114d0ba61f8959285b308cca0442998e524c9a11bc72f1e2905162eb814482330de452740278232009c9658236833f067c3d64237853208dc014825b2b5e271214cc23704ba096c01393230052232c17a89f905b227b424e8ad3070e4424120860d091e0a6414b83eb22e211ec8ba42db9f560ad47c642378232009c965823685b3009c9658118846f08dc1e7823704ba096c013932307c226b211bc25d04b6009c99189ed07aa26ba0e9c7330685046608c825d04b6009c991836904b62b4c24a83868233046415782ad093904660e9825d04b6009c99180290046005c05e88cb02320bd47d541d384b600a40118017017a3d240e9894111722514048c6210e664b343d5809083a70f6c1c3402784b6009c12c81d3092a0ba4013825b046e41dc89882c515a508de014825b05ae2b4a0e9c387004f009c0e9825d04b60fa41f98441244224d2013c1d304ba096c50d8027079e0f9c50092211295009e4bd80290b6209742d0825b139a009c500829522360c2c4f484450ccd009e01481d314360bcc12d910906920dc40e98a1b00520bcc12e825b0782069c4a58237083a1f943f6801f149615cc1a089e9032a0f0c355840f04b2009c1ce8a670e6219b442d82db21e1009e0e98a1b129608dc4e68029081e009c12c8017124204ac097810f04220b6480c43498052074c50d82f304ba096c25182951402007c1e08341034e292c0ca89e9129615cc11b89cd06e60d243f6841c8947074c50d825d04b2096c873911b22420d1c4f484452642299c1c28920869300a4207825d04b2096c1b991a321fa44841a482d904211276014825904b6422483b82d720d5111612e825907264892221c1a90abe4e7a1a6cd210b050d0612e825904b60f0c1e0870f1ec50ba6873906b057244020e9c1d305d216c42d0866685d30e6450e41d3805216842d6825b1d02186c5694119926202d446540b384964bf2014c0b303a604645078a5104ba008c12c825b002e1954174834d0e2e1c4410f8ca1079227744fa83410052125405e83fb14b626ec3098b7e868302cc471830314a100a6059825d04b609640e982e9043e195438883c913ea1c5c65089dd0232283c1a685a10b5a40041a084910c3612247e58fbd0a8a0fec1858028868302cc0e988e30232283c1a685a10b5a096c80080b50c360bc61fd8940823304640e980b31442096c32a88e30c3a294412082ff1e0e1f747d841198166074c1e582f113ea110c1e78a0e81670464059895f117a25cc469861f048601ec39989c910a218343b3852f088904661a081190887074c1e5834c86d30da41ea83ed12610da64d683db12550d3612c825b0caa0ba438493968683074c08c80b312b60f2c17883cf12ad0466059811912b602cc4b9834106061ccc12185070166257c1b4834d0c1a4f6443c8769103a49649d38bc8869b187c06188ad0e66090c2b8825d0046093c12d8017088a02bc05e848b01ca341c2778b030aca1d843b387690c22183c4ab86ab12ce1f5c40a887908161c0c0cf929d179218e42e784e30e9e18fc345834d27390da630f80c30b4216b44bd861b0c2634349238d0710f2152429d4341816622f208cc737048a02cc0e9825904b61954174861d017e04641a08f09015e25cc12d86d122210d060e9865504b60964174821f017e1c4430e88d70886239a08cc4192b8902ce05984e70232325c1b88b1c82330d040e984e7023209141e582f10956232a08cc245100e21440e98305254a311c1b881190ece096492c806f051902ce27382450682) (ReplayFast.packedGroup 6 0x4346d985530b8614ca2b7c70b043610cc55a8df48aa716ec04b85490af615e422393df0fe61fe43fa853706722084423874524a619344148ee50bd21b242c880f31dc614b42ab8553095e070458645338a92086c11181f51b8a36cc04b87130e161bc47db94af0a6615bc76e82cf1e2515be389870b0a921bc410d822303ea025c2bd8579088e4f7c3fa853706721d149298ee51de2179c26c82d10c2614946cb8b172a46043c771852d17a514ce389870b0a921bc42bd856f0af234bc7058e070c5e38b421c84470d9e1b443f98bd9179a2f0c5e98bdf17ba1e5439985110cd6187c35994fa8863152c5ca42ab807a33420a7c6fb002e36cc2a4871d045a15ec10d822305de1db46e285330e9e3edc3ba814f1c9202e4155828b010211b4015843109b204245498ae30e960c0c6fa8e7d0eef0cc49ee42ab8e261c2c1d38a991606490c6fa8ea3295e0aac15c8e5a829f1bec3a78fb70a661db46e28db3037e08b438e82ef012e0dc42bd814f05160e9461181ff068a10c43a58467088e1fcc92b8cc9131635920a7c0970af601bc23684311526053c3a5803d1e421a2c64987930a1a043c5e347758a921264a6490008e9f1db42a482290e16086c11187190b864b5437584952746193496e887d03e60dbc200846d05165692299c76d0a92086c11185790a661bac24a81f3162d14ce6e28db3037e08b438e82ef1f6e14cc236828b165e1d3c3a545338a9215ec2bc843109b24e945498b7b002a03ac01085330e951db66d981bf045a1c74177857b021a1354267952b08623edc5498c23051611a43a584470fe61d0c3b186311d2a1c5474747639e5a1c5478e474b9e2618c474546fb837e1c74116814b05de1bec1cb874b02fa1d3c54c8e8a8e9f51fc54c8d528e9736cc292814b0a9208a42bd821b0af237140c584d9274a02145bd80eb00421d2c2dc85328e97382c77a8eae8a67113402a81b7038a02f429946fb8a4a052c2a482290e321bec0be808909b20e845bd836e8df708b438e82ef037e0a2c5f086fa8e6b07cc202471589ba4a6237dce8b28fe354a368c5f10be6384ca648df08d57355c7188eae88633a5c70f8431058a16b4a158f308cfb3b3c6b581571bc119462a494c92a5e126231dcdb3001218e6a008e308c6f030c30f86132995188e01d92d68bdb01fc01545ad9b5a387c1618e968813102406184e9048235e22c1c2450a1219ac35545339afa4c646bb4473809e11ca298c23f07062c3222cc4591d6d138e30f82450df510f6027805108e510c674b8e73055a387a207cb7b1d5d0fee2d7869487a3004c00d80a90116060490a43518082502a1a7c34f16e214245b5434f8a1633ea1a5c1e524c90bf607e957e85f719f40a084fe85e32ea42a78c9a85bf02d49354295a4720dba127c247273e04941a840e78486039204dc7330c71005e01383cb0052188c31082f1052a0bf4060809b002e4eaca45941f0fca4ad415f92cc8137090c39987b2802f188c1e8829505f64dcc5e4801708e20bc414a82430c461ccc2b8802909662b1c2c185490a6214cc04d80af2712141c228802905fa1884207825d04b23b8431b8c8f10f219a42718e55025a0d3c1b7850313ad026e121802901820bf439985710c42103c9fb8c9d0ec2139495a885b05be0d3c2f64017852a188c1e882fb26e60bc412180290e66039c3d892cd002e52c44088ac7108e155c2c1401780520bf406086210f620b7c5e48057259a4dcc04d873310f2285c21e81b70052188439988790c7216dc2f987b105be15c4207825d0046093c00b82bf057202f43c88f8f0c860d2c42f42fb804e00a45158a0507f60fdc49c8ceb13e1039e121802901820bf4013876901ca039c5158a0507f602d449c40e78486030417e876901ca039c39988530b0601ec2b8840f26e62f2404a82fb09ca08440de855710861ffca5b94b101210bee06082fd0c420bec43792b5259a0b7ca58880d25310bee17e8621142e18e4a5b880d29490a561e8862305e21ccc013802911ae23bc17d88d107f60fdc45c88cb04720bdc0cb8295057a1ec4429881d1caa201ca309331025a139428388df08a2236c1dac4b709fd0bee1e888ef11ae0bc40148623004e0f2c17d941f0fda1f9440e92b50ca20af423883b511721b4414a88ca87a3188c17887330ae200a431080270796103c1e888d708620bec9bc8c55283e0914888854b0d96141c3f687e511be216c40e866926621144271943b11b510c601488d10c7622e49e48bf687a30bc412186230e6600a43098f0b015e1b242d085ad04b60f42178c0290c46188401383cb11c60bf41788431141e296c30993aa88630bc42188623004e00a452d894107ea1c52178c431004e0bc447186230052030417e8621004e0f2c12d8a0f275621c4a45463b804e00a41fa87348863238c3118431046a00a406082fd016a03943b092b5259a00a414a89f48863188c31d86d1046a00a406082fd004e0f2c05a8e8929161d8c3c28a5b004606dc00b80bd004e0f2c12e825b07ee50140ca8431135d1b460db8027079600a4011825b002e23bc1fb80bd2b5e23443688eb28c77188c00f80290c4218ec17e80c118d918ee3938027079600a446f86af0a9e184c9ae88948acb1e1499b43b5804e00a41fc856511960ed446f46238052239c3a5894505ea00a451286230aee)) (q (ReplayFast.packedGroup 6 0x185c982857c801300240498452801300dc00484dd1b66003c1d884cd012e386201bc03708d236cc7078097812e062466a40099b66025c00783b100124a643a187f31cde0d1a04bc00f076208a410d8097095211cc28384d7031912a604b814b001e0ec42668eff006e06240be8e0b1bae03cc01d953d0ede12a204bc57b01263c14705800f0762135c6eb81891b66025c5a4862289531e7442a8db2806f024c01b845388a6387a22cc74529dd114e2298f04806f00dc6b084531a9510f60cc95ca806f00dc0ac800f076213346d98189087a382c70c80370b724cfa229c18927bd10f60c48db3001214e498e42d7868a114a116d4d31315062622c800f0762133426886ed006e06241168db30012025c70c8e1f1c1600f42dc844f0fe61ff43fa87430eba1d1438a8e0f05ae53742cc84a885af352c21e86b6845b08b46fd81898312003c1d884d1006e36cc00485330a6e4ff416182d68a6f16ec29b856f1a8236b40ac93570eae11aa2b7c2d11ae23cc40ac947e8a6f14dc6ce4539a52e11aa29bc2d11e2514ce29981891bb63672299c189001e0ec426885ad001236cc2dd8189006e00ec22c800f07621bb4266844f0fe61fd43a1874502361a242998b9f10521664a6e876305a2369c38a8da08a67062422c822d1b1e0b4415b8ebf2a0a397a22cc00f076211642998339068d14ce29984591de20b14743453388b254ac19c8edd08b200fc00783b10dd2170c6d985bb012e08b47549529105112a641486890bd1116625480931c3e002422c8e191b66382c2dc8037007a113c3f987430e2a11a470744a9801e0ec42548d5d1a960ce426b8d448953003c1d884a909a2135c7738e1f06723712254cdb3087a003c1d884d71b8a1adc3ae87fd1c62382c19c8edc88e7003c1d884d11e0911ae0188db488b3003c26683b088a7052cadc443f80420aa21a3c4d71b8908b618480370a6e00dc1988309001e0ec46d984d1099a002422c8e19045a0d1c6a5804f0d6e1d743fe8e311c150d1e707800f07621bb404b94dd1c1616642d2803d0b72113c33387f50d12219216bcdb31aa63a2c74b804f0b724d5c3ab86b684a329fc53d8509150500de01b8dc48447004468a4189801e124c1d8414f8d1e3c82049c00f09a20ec201bc00f09ae0ec2007c2290af61c640a7800f01260b5c00484d504ca0db40c4803706ea0e0c65b8cbd0a16088a01bc1890126053c38c8229001209941b69233021a00dc007814b1bfe364c9e08de8831336cc0a781891bfe33547624189829e1c64114800904ca0db404984d505ae36cc111868f01d9024e007809304a20df41ba94b503110a5e6408c830a963222128c189012636cc0078dc502ae0944737853884a300243f99257131611b42338d648313024c6d980091b8a003c0ad814f0a663c142c88e6f068e1fcc92b898b08d23c62049cdc51b66053c2a48ec50b72024c26c8b7b1d4a1ddc6ff40939b8a36cc0a78ec50a4616e41148719001209941b68dff27ba19041988ea50c9a0c8496a83b71db20ae4731400f829e024c2398db30012114c77a8ea5021a16ec2bc857b24a63b3407994a30c821c64114826506da193419083b71cc610fc01d81891ab209442a48ec509b22ed423587f30ffa3b1c92b80571cba0a5c00744538126053c38c8229001209941b68db308e616ec12880971b8a00dc26792331b263b147668ea508722ed43cc86450fe634c47654093829e1c64114800904ca0db46d98473012e024c6e282d709aa48cc2b7868f01da0ca4757803f1e41024e0a7871904520024132836d1b6611cc2dd84eb066e528c3cf80eb0ee2024c229864d0ca111ce70584a9007a36cc2dc8473088d16462a484d916f63ada254cdb30b72113c239810d0012053c6ff81891a9636cc2dc844f0fea1d143fe87730fe6495c04b8e6d0bd2387c2358e0f0992262c1bb862e88e7053c6ff87f50e8a36cc6e280091cda135470f4189831212a470541899b6611cc0c48dc5012e053c1148719006216ec0048265009e0db403b875d10d213546b78590895318ec239cdb3029e3b14718803328fe1ff4a6b8e3685af053c385871929b506260c482d716f636cc0a784731d8a3a942dc80f1089a0cc46ff447383120b5c5bd802f00de36cc23987590eba1dbc3fe86ab022f03c4195811688e700bc03b84a908e50b5e0a78ecd0c763bfa0c4c14f00120624a3f8ec4831336cc0378009009e00bc03b875524ae37940c4852d0cd6532431d8e6905ae3a2a335c14f1d9618ec77c4189829e08a40048265043604340c48579051e2caa178c2f10aa2152c5d34651aa7a03ac19184528c8319043288dcd06663742328c33706723b0a320cdff1b760cd4703462f9c3253e46dd422d89ba1c54a63949e8447053c11682290436088c7678e1f0b2348cc2b7cf051d6e154e2e0832927b914ce11682290436088c33e414f829e099400444b1808604aa207c1c5268506fe2d193ac829f36cc0df814f0d121a94299811b10ce1fec61f840f2a5612c4789440f8236219c3fd8c3f012e1524086862309b20cc42074533829e1a246d980971c1608de2dc8ede829f06fc12983710a921c74389822d0e16086c0a782ef086615bc11b952b0de252bc3288ab515a508de6d985bb0a9215ec10d8223021a07d42998edd0672071c0768ba9174a190407982368a67) (q (ReplayFast.packedGroup 6 0x3e9c6f28e5d0f5e3cfa158cc3f0fea1d1401f82c105863fa42dd82c50f363cfc1588fe129de18cc7a042b1856206ac17085ff0bba009c2e186a10cba186a3cdcc3f0fea1d142dd82c3058206ac20b846d08d21eb43cd8fe129de52841818689154e54c42e1800f0ccd1ebe2348fe08f5b0b0c160846d08d20a143cd8fe11faa1eae34794a08f5300fc2fac5cb0f3d0f162dd937d29dd0ac61608495078906ae2fa82b1251206ac3d487ad055e0b243d590828f5b1ea42fa82b1251206ac85f82b320ee1eae55a952f0b52168c05082a315320a2c1c58283002200749328da91c111ea62fa82b1251206ac0208ab515320e643d582af05921ea484147ab8bea0ac494490bf056641dc3d4d52f24ca1e9e2cd85a92596199a3d1c4db25311e7e2dc8ebc87af0f5c15782c71f151e3e0c081710af510b60c08171012d0ac62fa82b1055e0b1c55a8495085a3e2a150c04f0b9a00cc2dc82a0885b10b40d5464b8b725402158c4950bea3e4c158907703562ad4216c5c30bfe0a94a148021153239c41cc838b00ea10b22facab5058a0ab416081ab15320e2c2fa864b05161254898952f0142168c2d482a30506004400e83231c124992325c2c50582125432545f5956a06ac54c838b073201d416083c5058a0b0c7f59429004217fc152842d058a0b041618feb092e0f12216c4110e761d8cac742a18f46179c17a925c83572a641488a990102021c150842d051206ac2fa9288892f170c73842a195320a4454c8081010e0b0c162842d05420a240d585f51fd506aea9780a10b4606ac151442d885a0a8454c878f217a0a4423690b9156a1a3c217873d0a8d10b615083c515320a4416282ad22621e3c044848f156a4bc4216842f2982084c382873d092e151c8978545225a2c5c1c193de8f3b08a414142a1858e0abc16082a11f160b2424a908285430a842fac5ff156a530420dc5c30c350a861508a988357009c015828303560c6410442a1911e0284a9782a30f3a0b241608e2b0f1e009c3cf85f519a601040d382090836091c04082a11681106e15181a70836009c1a382a1005603f455f81f505ea15b49b445f58f3e223c05082a32a5e168c16482c11c561e3c01382871eb21e9c3d485f502ae4054954804503ae082435582a10a711ea63d480bd0b02069c98186ab0ba11ea6008804526f60a0a3d3c88f01420b241608e2b0836085410b822f202a0cd456082f518811e7e44780a105920b043c7948325e24aa466990151eb20cd40ab8a7105ea2cd23ceca1d15691e3e3c782c1055e0b241639075216250ac7c8479ba0b256fa3c9c63f012d1e4607e802a8f1f429415682c5058644848e6942b1fa91abe0cc86af28351e3600b80bd0f0f160494642a186320a8401547839f3a50f484a477b8362150a3bcc8211ce9080653c8a7d04011dde670918e8eeb425488982b9233d1dc626192228edb400497a947529591d8e23183228e331c643b18ff5056e44fa3b1c2b905a23eca3acc605090919ce33985448eab424c81c833122ad1d3e7dd939924a51d2e24185408e47421c19a90048e3b0ccc194914c8e333e5c86882bf20f51c2e0d781ab00551bee10b93d08da3105409d809681df12dc07746b3876e3eea355c06700c6025a32bc1090cae36a2325d1fd23ca16e422387f50e8a099e85f927323fa16eca77917d05ee11b48fc91e5187e1fcc133925720a2397478d9100889b017402d822e84cf42fc2e0864b2202113413391f48c9742fc2e0803d089e1fcc3a1826723ea1c54939444da17e0a14226833123620d5c36886b2889b03cc01e844f0fe61ee4226814b0d660d141ab8b7d2361099e133817d0df64142133c267099e4142133c70b23fa1c641d286ab068a4794084864b1b5244042e690bf0b7600ec22787f30fea495c3a282668e331a2485f91fd0b7600ec8f2844f0fea1d1408d91010d660d5c38c46aba17e46c419886aa827f51bc09f84c68df747940a590bf037246c437d81fa837317040dc470ba17e479438581090e3346c4389c33127bd1c2e85f803b23fa0a14880917d19aa517419887f305860ab48d892571fd644c40fd9537068a262c8f546fba3fa43248e685c1068a00ec0a5945d1dea1fcc3fa91b124ae1d141ab91010b9a099e13385e705ee45f2368c05f0502169413e90bf1dde0cc419b91b1239a22341908da9030206ac04b82e122620ab48be46b3a17e54cc2d2805f050a1aac19891b11b52005404546aba3ca4f7c85f467d8b9a31aa335c0430c5d19462bf81291b09193e208835f06ba16b4324c0a9012d190633c95608a0711a423685028137030c121876710ea509c04d406596b62f9ca4a80ec80130024032435180120d422eac0090ba90f4600483d0839300240e4463b8012514a29dc0090a7518be00493ea8c470024aab45e98012571a2d8c0092ba116b600495bc834300240d045a7801237f22b0c0090ac1141600485048b23002469c41238012048a2bdc009104d15e6004864e8adf002432445398012487229bc00928f514ce004927889bb002469d44638012118a254c00924bd11ce004943488a700242d841038012040a1d8c0090b4d0d1e00492c6845f0024454422980124c1210dc009114103ee00480fa81f3002407c418980121c8a04bc009045d024e1238d85031900de3758406801f002412c86dd0dc6) (ReplayFast.packedGroup 6 0x1b6c7be82cb20290ac634e86a3031105262ff857c816f052416a8029011212541f5861505120ac4138826d058e0b04a348217016d0b1e16a802905620b1a30ac08100a60a141cc86eb00a6066c16a80292af6101c10b80cd0b650fae24a814901120b54014807507d60a24138826d1e9a0b1e16384368bf32b341818caa87d701d40a48053050a0baca9083eb07ee01d424b82ea897b2704231c303169d0fae03a8149050a0bac0299521076e17fc1778225042e0b5401480870d2a066c24a8089074651bc1b7867f0afa0fac248805303e64a521f5c05307d60484377840687d7014c5af929485ff0c0c5744069842e0e8c1f585250b9e01a208cc05307960bfc180811882ff0bcc96a4149851609bc138829100a605fc1cc8075029211bc23182252576014c99c92d488c711bc213841724c212f404b923d097a17fc248842905aa00a420b879b09f613e42d681890e96186414e86c682930a440bf839900ea014c2138429092a0a2c137826d04e2052410f80cd05c2145c375846289eb2b545408aa1160d118e0298075051609bc136827105aa00a420b85b3080a0f5c2e1887e87af06241e484630d0d0ba689d80ed07ae0c0c6968d2705d22f6a1ebcb1116120ba454a414987320e5c213841724c217fc28b84bd012e052401083d7055112362139541053a1cd21ebc3f70b5a513c738417f892a0a2c137826d04e20a4416a802902fe148c246800707ae16ba246c053092211bc27a8225257655f410b821f05aa00a424684070b9319bc0f9453b877e06220bfc05300ea0e8c0bf8053074601d416a8029082e13d410f8217044a0b840c5812307fa101ca0286e70f5913d616a8029016f02dc930431d85aa00a420b816d02f2048c04b8185877a0ff20bfc49105aa00a40bf8185008e13d410f82e1069207cc1fe8407063a185c30c857c89eb105c93085a7097b0ef4251c0a92a2d123616a8029082e1b9c30b86190af215f223cc5a70746114e34f86a70311111e6ad8e6520c63bb2220c56903e9108622084f508dd0f5e32c95868413028410482a2860f027c05e42b18c4e0ac2164c5db1bd50b1e17080b78bfe02da160cc6f055e0c041818acd06ea2b02157c2af0602429a157ca7706062d92100c20106062b5a0d5c2810c7e050c04b415d803a19c204ac21f042e07d2033cc11182a1424606405380ce02540ae805303560b247a790b320d600cc2de88810cfa42f20d5cf5920de432c0198fb721c619f44404095892a025206ec73b2b39035e0ac935700aa1ff4005875d0d6d019e0ae809500a606ac20b84950926035c15782c921063d6487082e100ce40540e390cb21c63edc71887fd0fea1d743a280dd060653bc868846721ba056435b800b00a90376a7682a100a2437423390d080cf028403392a881af0254249848b092a057402981ab05aa3d3c85f90b3216e42ec2de8a070fe61ff43fa87f70ffe1d743db874510d642f42f88e011c0a18c42f394ef0c2a17242e390b50d9a1b2c233885b0e0642e43f2881b01ba530c210830701ae1294680854b08ed0a860ac87f10eae00020aec2a105920abc04a805303560b54013846908da12548718fb72196437484190d1088e1fcc3fa92570e8a5284344868f00ea42c40ae8e5d20dd057605080410ce2007493282e1050a0572158c00700ea17e434d95868543014c85e8469216a172c859809503560b5424a90bf056618c483b82a129aa257483542a1812a010493280530356105c1708067200e00f43cf41bd8142182497a848d090905760208f270116092429d4153a4e20f9c1f48b9c812b009c0d5805325120f5c04a82c71f3e057479c82c71f2a0b1c16a81bd02a63e220dec5ff05c20b8c2dc82c71c621fd43a281bd1f2e0144a77830329d906f62ee80b7882e02da0aec053012a0b1c7cf81ab05aa11a47ca8f970b7205747c4933b1cb905760299289012a0b1c7cf8f9508d23e5c2368f9b02ba0c0c2dc8491088e3e743fa874529421a3c7c882852a0e3df40fc81c7150d05760298095058e3e7c7ca85b908d252347cb40b78b861a84319861a812b014c04a906b03563e4c85e82d5016e42d472e87a50ff64d4485940b788d242cc9c88f4e812b014c0d58f9325120a848598f4f01b642f425e90b505aa16e401680db08a2122423390b7217202549a8879729da05840a8815d0fe61ff43fa804b0ffe1d7c3db8745016e1ad404a8e011c0a124485d81bd04221e043f6881f08420c1c31684a508f2153457842a180a642cc02990bd25123e4c01c8469216a172c15083030f3d0a86234846d217a42d42e590b9007216e424884891e4242ec85b868f012a42942519507038a401a133c3372945014e15882c50582014c88081ab23fa0b548f282671eee054e150830325cd014e16282c105620b0c7f582ad226247940d582e1082e099c7bb91fd0b76028424584931b6e38c48f891fb0fe61fe441088470f5606dc0339051066e0cc48e691b10cae47d402c80530a5a05640a9858f0c7a155458c93fe80cf028411781e100ce114a3d5c0bd255200548288337066247342c991b084cf0b1416082b123ca30fc3fa874523fa11a4236826723d647e43d591cc8233046456a47ad81fa1d8a3cdc61b1a6e15f439d887a8c671b8c2b742b1892a0b0c1608fdf05820b0c7f481ab05aa30fc3f992570562)))) (q (q (ReplayFast.packedGroup 6 0x11ba0e1c23f14ed06d616a8029082e0a741df802b0312042c25d84c10d0d06c6159901e83434b74202418385aa00a435f807482ab1cec2024111a5ea126207cc4170baa4aea05bc5cf031501a6010813718be042c0c485790d0d001e341867f0af90006000828904e2001c05b82d50052014c0348a5301f2256433083eb0ce903e600080b700d2130c1488089000e50747a6406980020a440448087000e02dc03489592aca56b2034c05305aa00a403a95ad03d607bc034926108da136466d945b15260c0c074cae304a101a603a806900a50006003941d00a610a41cc807500020a1420b82eb05de03342d6822503360b540148087069203a41fa863b0552168c2d4866f2b761a1a074c0b7000e50740298429073201d40008285082e0bac17780cd0b5a03e416a846d246a021c1a48225033600a4074811107ee18ec154810b0b4616a4a2d868682230e5c1cc8075050a0bbc043834900a60bac112819b05aa00a420283b70216516c0aa40e9800e0e5ca0e8053073201d437e8001050a105c17582ef019a16b416a846d044a00a4074818307ee0aa42d185a902221a1a0c1c007072e0e6403a86fd05aa00a4000828505de033407480b701f211b491a822502220556549830315c612f45358a7f289a2a12088c46909fd03e603a82eb00a60104034d5ad0f4e551a000c28b000e0e5c1cc80750dfa014c213941d016e105c034811114a60b8400081b7246a499c0298fb70596035c16381d903da06c423c8096800302dc003839702220a2c52982e100d248d49338ed504e209941cc80750dfa0dc4a0e841700a63edc165846f0066070c22787fd0fea1d743a280f9058e056435b913b00020134025868b0606179c5ac85c706aa1f3c40e84a516dd03e61cb8427073218bc07c80130b5a055434381a10b5251920aacc5f09ee108404b83bd080a06d497a9542822301a4145827104ca001c1cc8075072e507405b8053278204440f78e0d05aa00a423784d904de498435680bb28b5044603a8e0d00a64f0405786fd08520dc420b80bd247a00547db846f0ec6124c26c84f7096e16b40c48cdb02321b7c088818304022c5c0aa8f7b1ec20ae47ab42019eaa0ab47af415582aa043cad4805307960c0c3188a91152e3bec547418380a60f2c07682010a1e060a088c053278202bc0ac913b162e060c565868d0d16044486382ad227104460ac80530796035c1508303170604445ac426f87ea076c213841705c216b45ba80970b52496a0d8c1d9034101a605b800700d2145c1458a5304e20e6403a805309aa13441cc8429283a105c2b786870b5a062436f848c82cb06c42a24069851609c40038397073201d437e80530852507416a8029082e383403481db07ea18ec0b29261044a014c0ed93c1017600ac264810a8387014471894ed0fea0c0c22c418388c629c20b2c427082e0b842d68b75012e16a40b24069800e0e6403a8e0d00a60e5c9e0828b04e209942148371283a02dc0349261043e046424584930a2e01d402980af0a0e105c2b784c90d0e15040c486df05d2060c58b81c3257e2e0a0e1c72f0386213c44286930a2219b45ab418380a60f2c0c18201021e2f541818a9084032ea46518ac3193608d439282f10d5d060e11f8aa1161a2b441818cb48233127c3a3406984e20e64214941d082e16b42b795f8800f0464144826d000e02dc261806901120b02070c2d50052189c3128674800f014c03480e10232001c0f781eb051209b41388041299e0b54014818325c6198433a84d907fe07ec14f83c88307148c07041738c0a0622003c2d50052014cad680070b5e1964203411980a601a407082d50052105c14286630d3a1a8c330865b0b5e0ffc29d859e81c301a405b82d50052105c029954d01c23b5452981190512130c136826f05c208043478083246a05cc0c18097077a18fc20192f5251d046608c806900ea0a1417780cd019e085c029819b01c20b5401485b2823301a40448075050a0bbc11280b701c2294c16a802900a60e8c20383fd076e0a7c1b7946f0cfe0c02070c06901c20a24132826d2a9a01bc04482af023217e4a2b87cf0efa510417f40e1aa9a01a403a8e0d008219c414282ef017e0dc4057806f01120abc1d1846d2b6e014c1e582ff0a1e08fca708c9728722144098876701c22b92034c0b705160a44136826f00d2499c52984e705c20bcc1ce82af14a60b54014841700a60c74291923502b20b1c0ec81ed03c6025c0d086510cc226fa23cc46f09f21db424c431d882e014c20383fd0d7a0ac2179c28b016e01a452982e109ce09bc136827104ca0a4402983a3063a0bcc222c1b7058e499c16a8029082e3edc02382cb0c7e035c2d3923485e7294c16a802900a6101c1fe829f0dca0bcc180c6650af901a6145829104e209bc03483010a4611bc16a8029017202ec232857f088a00aa180c053080e0ff435e873905aa00a420b86a5247a19e435f818880d30c04145826f04da09c414880751c1a0e8c255805303d6076c1d180751c1a11e41d182d50052105c03485a689574aa42928479a90a48f2180c29100a60794180839d04990c0602981e5042e084c145826f04da09c4148841700ea49841b483a307fa11e414f84aa85ff165c18082fe8957014c0f2840705aa00a4237923d0cca55c21f5c29f08090b2e2559526858f) (ReplayFast.packedGroup 6 0xbd4627417f86060bdc559415d855a0eba0aad26d02a9048eaa4830305ee2af2083d4af0c350376a8f830305ee29ba066caaf2a3501d6083951b2a3e043c98f4069800201d4066806880eb0374237852300022a642a38123051e0994292807482ab2b5417a8c4a824700042a38a9900d20e5c03a82650515041e18182f7264903760008a99297a0a2a067cac5016a2eaa066ca99016f0e2c148407580ea13d417a8c6118962a8459e407586060bdc55b8a6f15422ac2034c0011569018ea5c82172476168c29c400185f600040c18063259601a4ad6810714a50006034806305f6000405b80752aea20cc52980410116017c9a340b780d2018c17d8001016e49840668217043e0bac06e82d50052105c52995ad06a220cc08580cf260d042e2cc933c816f01a493080cd042e087c03180dd00020bec16a802900a602dc21a810b0b660684665410ba4c2085c05b80cd043e037416a8029082e56b41a880cf871a0bca031c0cf0306018c17d80cf020e4b2c39d8069000249846468be3042e0334955838d05fe043c0298a5329ee0462083c6eb00a5033e17d806300d2033c08393e510660f0c03a80fd24c20d240228a52820f0bec03181070a4656aa083c00105fe01d4034806324c20004ace949d191a033467f80cf05aa00a40298a5329ee04640878be303de122c05d802b035a0652067c05305f655d4031806924c2085c21a8225019e1c1c2148b9f06d5033e02982fb2aea018c0349261042e10d4175826502fd01c6003818880c7014c000807100d20bec419807524c20334112824b00c6294ca7b8e2880c7014c05b873b0dc2105c175926100c60bc205bd36d2aea194a038c00100d201c429180e126960baa038c00100d201d4175926100c60a042cc85a505f6085c229866680d30bec05b80711066092c03a8069071a4f949558707275e0b8436880a9020a02143384069816e0bec038883300ea037416a802900a6021403483f5259618fc23188a480d302dc03882fb106601d4000808504960b54014841700a6033c202873b255618ec0b8817d0dbe086c0cd82ef0d2a033408582a90976168c03440cf9066021403a80dd04960b54014805307ee0edc14e83bd0ce2160429285cf02160634266842910fa16640da4071800202dc17d835500a601c4100807501ba014c04580130082010c16380cf07ea4b2ca5782a8819f0bfc22c8be280e3014c00080b700e20bec12483f5019e0d5416c873d2556041c20b862505ca0f44154410780a6000417d80b700e20924067835505b21cf4955841701ba022c0098c5f0561037600d815c819f105c0ed835080e3000405b846905f6014c067873d01c201c4330840480e30b54014829f077e086c0388674819f033c1aa800105b1033ea7380b785f60b54014805301ba20cc1258075016e041c1c683c3027633fc955812302a902de1aa80dd04f602dc09285252502063c1128139088902de17d835501ba000413d80531daa02dc1fb92f5251e014a05bc833293a01d412582d50052105c02984050a4a0a741de83bf246a1a3c261842909ba0bbc11280cf016d09ee02980a129ee0da417d80dd106601d41258001082e09ec1fa81db16ea168c2d482c30d0e06242d68e4b0df611f2161c51f2ad909ee029800105f6037405094f7106601d4a4e8369015e092c20b9265002209ec39d83f703120bc45ba82ef0b4616a41128dbd0d0d09ee5f18c8d00a65674202872500a60f2c16582e9063a154430986af180230b41bb958d0a121d6c61240dd80a60bec16180dd0403575421a827b076e092436f840481bb000417d80dd06aa014c10083f525ea554a100c2ff293a014c1e58be304020fdc64692f50706043c174872f0a1e34f480d420184025272161c35505f6000406e82d900a6499c17f82c307ea4bd4291923502b23d1c16342c38cc200041aa959d05d22f8c17f805307962fdc2a8884d0f0a148c91a8159075a32ec16180b5154a156c3c142d99e9a0e94261420185fe0ba4215959c81bb0bec02983690402037413dc73d086a0e3c278853681bb014c000820106d20beca4e80dd043e0bfc1b783f5259607bc64692f52b3a07540cac38305aa00a402983cb05d2542405d8531064e152c610945b15d9037600082fb00ea080467f805306d2028416a8029082e0bbc13d82d905d2037412480bb03550376a4e82ff0a1e02bc02983cb17c60dbc0ca821308f6037495542d9884e193a100c05306d20bec00084170842066c16c8217019e0b9423c873d03124aacaca820088f3014c1b4845306de014c1fa8463a95e2dd21b7d49d05fe02bc02983cb17c6124c245854505d20dbca858303154910ae2158be288a71cecad2442b9636323216cc42100a6000405080af05f6519c56d82ff17c60fdc646959d05b20ba2210c05306d202bc17d8001082e0f2c170845300220bc4215873b0842567417482ff17c60eb422cc10f1919114e932834b08430fd40ed8b75012e168c7d043eb8e7214da0c1c62703050dbe5978c2d1732542c61c4355aa0a014a18ed4ff05d10bfe5368303165d0bee0008f2685e7174412388a51c9214943c642f184520a02174caa7060630ca165c239046a2a9a160c1fb05f509461288cee856717ec360857c82bb00440ae42af90f61a042be426f8cda0ddc58c425196d2142c672420188a6)) (q (ReplayFast.packedGroup 6 0xdae81492e307d60daa24ed093066e40e21b5c67b05b254fc1ff856907ca36141b543e5a0020edc16c42f5818e0ba4236801705ea121c1cf86a30a6e0e7c33d84150d4605cc26c86750a7a158432842f5818e0ba424c85692a7e0b62178c33122990ba61d383d10ee1031e234846d0c5a0ba434482f1021a010c98d808b00ba01e4329816307ca4b8c06385c30cc2196c24b8e7107d2127417a43e588da11a4045805d00f2058c1c3806f06e20e7c277867b29ca1984184849707ca55e444346539f92193e8bf80390d190bc617484910912194c23684690cc2170c81492e30c5a005c178867326da193a339c5c30cc2196c738849d05b5193e44c867b06da087433993a485e3524c02f864f0e720bc2346d19b22fe462c0398ff68c9f170c9b68e71260e4eb444c92610c9e4e92329c2e9073e1a8c32985c30cc2186a174c49108d211b41d383d122d245847df91630d221fcc3a182e9263643bc3d18c2285d310dc174951687cb125c1f281628d1716e4a50803929d11a0637594c08cff0cac8424601a10e40b4198914a82e718040b946718ab632e229bc7591b0214da01ac035007a00e47c044ef97de2fcc58f84ef17d50f461e886710cfb0e14a8e467190623052178c53705e119be1f983e7191119ae80082d91c5e078c23946678c0e180c1584655a02e0cc48764343821e0d0a329c4150cf617a2207c6a3081d100e9ca840280e31054038463d807e18f2328c6d52001139e39c84e68b3b167430d464f843e19ca177c5af05dd00d67e18035206118f601c8f8c8c674224317d3df22e118b600a9308859b00048498fc9059a45da313d03d212e0cc48ad440f8d3a17a433a42e9a2d6421c7df916122da40b42dd82e9076e452c0788331081d189600087748c3300043bb444d80361132007c619001d10262bb84088c2b0f9c36c4019802e0062305c0011a2518160008d0e894b0f84252406385c2018a2fcc6550d2917de0008cde8ba3000456945c780023432077c6c301dd16ce04380810b5b005c01544238002108a114c2650451169e000885886070c0c636433d882216b217cc3e90679073e17c81ce8b3f091c9df4597a7be11ea0eec1e703ba0d422bfc01325090bfe00082ff22ed15e606880968abb422c8c282d11f85151e0009005207e0b447c0453ba1f2463c38a91968a7340c48458331229d02a605280a90a65147e6088bf306fe2cb2288c55d099e14fa282cccf0f7a2df21b3c36b2b06050a100c20104b20d9a280d5830bed13d6082809689e32ffc61b8bf3186a04cc60343f197e630dc1f88b9689db15fc280410389b2040c9d242af855e0622273c61d0dba0622270c40722bd137638886f0883f1cc420f44c389da101a114cd4f0451130639586d3271650da25ec2f717460fa45d744ab87b62e8a252c3cf07ce2e8224fcefb181d12761918e3482c7058c608449798522ccc2858c3688071414a35857c856f44a47ed82b7215d05fe0a0817e835f02b431f81af080512368b0916522d6452c8b38799210d11f6209809688f700047e1908b056e442a23cc49d20dd118e00090e520cd118601f955088b30ae41688fb888a7056458b43d388c200aa19dc00106750c7618e83d2888b181c0c44435a2be421c167916e88573e7c15f9080884300046c38ea105a237ca1e8cb1f164a0e0459843c381da2fac5f993f3163d0ebe5fc8b33070630f21d6cfdd075a0afc90c43ad9f220ae47d6436f8a3652121aac89f0002335c977433b85964612193c0011e750c761f383f307b6331217fd19d059e424a15ac0011cae0ad46f942fb8002421c15a910685ef0f841f683ef17790b6e00082f505b60b3415d907085b7000416d42c39c660b0a17ac00127650bce00082e9a2be3efc166908685b3000444790891f820b448be42cb800233c2163d09327be45fa162c00109c10b0e0008e57285a361a156c00119510a8e2dc85b723090a7e01e900484f708ec5484201800e0daa0d6c041250a06b20fec0a928c906b621281ac836b146c2b786868363069c1ff419b81520aa20bfc4bb09fd058e592850b1819057659d8ae718c5055669185510a962f3a091d5b524f501d6387807482331bac06ec5c3019b17a430d40758c16001a034c3f70745014e36292c08003000454c80530cc2048a029c12300d2000455a839912b2022406e816300a601d4066840500a6294c26183b706ea57540aa4075824601a40008ab512b20224043816300ea0462091c0011532048c03480870112058c0008053156a03742a392cb07ee033403a838302ba0e2c3b88053278205fc0d8904a824701a4043808902c6000455a80dd0a8e048c06683830ee2014c0bf819b22560ab4858419b858a53f20bfd26501420fd4151412380d2000455a84110a8e048c043808902c6014c1c5842702aa0334099817f07ea01d408c9001058e52bc91d866a8233014c9e092650231058e02986eb03350576034806f0002014c1e580dd0a8e033403a8155025e05fc1858f5b0f9e1f243be87c30fb2058c19d81fd02b906b602094cf06a1066e0348001156a4db454c808108da066c1cc95ab10c1066e029849500d2000454c808901ba2ad420895750a8e03341c181ad0852066a0d6c497086d041e2e181068343186430b8006833715bc6654195953a0dd45364183847e0c9a0bfc17f15ba) (q (ReplayFast.packedGroup 6 0x11bc536845117922c9a17cc50f182a4a8c3f6881d047b11bc5558451179230720b1c195000230d45968c3318222ffc1f0841f047a1fa43e58f5b06120c2c603816325ca0be45cb42b78262065461182b702be0c54afa865d0cca0d0458983ed11ee11bc536845f107615f42a68472868304c40af81951846143c5cd83ed021e25dc399846f08be10f42be80ef185d0c5609882b702be06546118107062a2cc45998b2107de184c09991cd16460fd4a7f8b12862b143c61e861323ba3dd40ac904b099e13d48e890ff0b9a4ffa15bc131165a30cc15b95f5172e08cc17cc00108de2a9c22880b518322f24061936e856f30cc0ca8c23186e13c408383ef0c2647341fa875b06850a6661a8383165908361068b3106ee2c82106c38308e906560768bf30a1e2c7a0afd55b187104c6000815f25c640a40988bf317ea11340ca8beb292e0fac5fc83e918a9065658f873d0d5219dc0ca866117f10656309819507960fcc1cf8b8e832b08fc4a8820d0aa2152c5c78bf11c8219d2098c661053200040af81310a3e065459283e118a90656000823f06fe304c60b861307de08342a8854b0cc62e446078e410c364672098c29902be106439e95ab0c821aa421a8669056e04c45978b3307de00040ca807b048613ba098c23f06ea30045fe813108de114427942b7965a0dd423142998002057c8b4416389622cb20afc66102be2fe45f98b1f0a162fbc3208bf50e7a184c5f583e909c62fb20afc661056e0a640af8b2d165e2c9459984230fce1fac436887507bd057e1b9815f06fe058c6098c11182e0fbc3099473093d0a6600086610e7a56ac32086a9086a14f424b8b290cd22cb45978b210e4e15d42068299062a2c8c3588c8f0c3e2c9a15bc663056e0d0417c8b2c86830adc00092e30962142c1a08c13243630ec6129499185a37042704341847e000428e84ff0982184c60b8ca506821fb42288aad103a2f2460f44c1800245ba258c0011866304461b861307c208f426086f9221d0ade25890290e7a56ac320849709fe0adc5968b2f16422ca43098299062a18ec591830b23590ade39e864109fe125c1f795ab0a8a142c6128613056e3dd40ac904b2466133c8d691d723a2527c9b08e308a8b1cf432086a909fe258c30e85ef092e0fbcad5841912d625bc2318c330c260adc7ba90b102b216ec8259233235a11bc8e8830d248a38c473590fe89ff39c424a8436856f3dcc8ee91cb02b239c482493c1056d0d4e1a990dc86e72fec1b942fda38e526c17e84fe8a7b0dd45ff850b17f90be65978b2505f22cca28ec163092e0be600092a30fce21b417c44ff876e3a9a27ad277248a13f427f85db1f410f7e1f783df0b8d118e2318c1089df213462d886d07bf1be41ef447381de2caa231d5ab17fd11360009168886b10d41ba945e886b30043098c04820b04141e343f182020c921dcc00108690e7e39e874c86870fc41a141e9994a0b745448d2683cf16a42ce41df8a3a22620eec3590772025a0d6c6e30dba01c2063cb610a122d9a045c1e903be025a03cd01d200a0ae481f406188c643e202ec1e503b6025a02dc44d00ba148c02d405d8afe031c66984110e7a09240d6843280b7031c020808b00c2113402e80790afe334c316805b03c2079c0ee92e309164e849d241dd873e031c2bf8cd300b6079c02081e10426022c31684f480b7031c020808b00b60184226805d00f215fc669862d08e612c404b822f03ba06a49d24473818e0104045805d00b615fc6698473073e031c020808b09de113402e862d0cf65722277c0c700824c4203ac71700e9113627783a5089a10442bf80c7035a4bc4669444d9e4e0f4427783a522c239fc0638041011606b4226908722be40b419c93de8a6f0c94314859089eb122c0308899274a13642a2874f0e1e5392277c00109ea031c20a8041011606b4277844d07a240b48b0908722be0ce483c44f5874e13be06384150082005c2bf862d011606b4669814300b64cd412484730e0e4b4ca724101820213d2258c71b0e1a1aa223ec70f1b810dce590837316490d0e5f98b2d186630dc5cb8c2b0e4e08cc1a1436b8cce19d2174c5c30bd21b7430d42998a160a64589421b993e2d3c2858c94818f00042bf80c681ff2fac07f8bf283ab2a2c32680e1820a040423e8320818f005c31680c708220384021931b0962022c124805d00b60ec423981d925e210cc383873d2b920e92070c0c708da0ba40ea862d15160dac39e8fb7006a13bc29c8627089e1fd43a2875501c24b8c3b8821b1cda195483344ef818e11b417481d50c5a2a2c1b5873d246a03843208bf317de142c58f40e188da031c0ea82e90c5a2a2c1b5869d0822400416c8667054e038419e436b874a48d43b8836b0c4e1a3cad3447586ea300a1b5c0ed0d1e3b520eac2e9018e11b43168017091212441b585c30cc211d49d28e7110fe075416d42f186720bc223ac6610e7a1044320936d081d0dae2e183a50d0221f2174c46d05d248d423680c708d22264ad58c2285eb4234848847521090ba623684691132031cad5862d0b861224248887d0e761bac2198213083a4e92063c62d018e0ba4021931b0962022c02e805b0cd50ba606382e908da18b417a836b1f6e00d4330865b0ee20c8c91a855d0a8e0b6476a844f02b6101c3fe81b70ee61e8408a83c10cfd) (ReplayFast.packedGroup 6 0x1c7c11394bf298a04fc0c540dd8d3a1a8c06e413f8296049c092811f0bf2101c5f0829881f703ec2a781070dba1ba421a8261002e05f403f808508d20e8444c848902ca185c20a86e90cba039426c800f027d03ee08386e30dba1bac2e1854f086a098400b846f074210542ea8617034206b40c8857d01f62a3499784630971153e21a83a685330a641f545458d06158221ac5e3086a31c408344358822098400b805b08de041c36e86170e7617540724261892a10d408386eb0e764b2c283860d086608c437484d50002098229ecc990a16328a290c229050509860128260832b0654641424184824e1406f40a98152173a28fc61d2ac51476000855c8a231c9c31b42df80020b7a0c1c38303050bbe00b82ee8a0b0fd49cd442185861082031c21f00c50b9630182e48a0309743c8414984b605220dac707036906be00d81ae8137187c04d43d788260f5a0d5c259035506762dc819c89ff005c95344fb80b60e9c01b44f58a1e15345ae44f3985e153461a415f82be2f5c5ef854b17a109865cb8261173113c69b681e70031129605a8ba887ab0fb425283d5176512f633784bc89df0f841ea83ef198904a6094812100551386449958882bf057c2a8854d1a4904161918105064113060fa81a30352131a258c5ff17824f9a255c4fb012d08be11f822e893f12942558c7485cb0b9491d43498692125e2d7926084f333fc13c87170a010dce04285ec85671c1c1b9419584862b0207fc3d1032a03fa13bc2b3078d01b613b806c88eb11b414844739f92056479e42378b9a08da1ddc35b0776062221ec4290e7d064e0c98f6a856f078415b415d82ba11cc21e8b3e88e705745738aea88c7001c18d8f6325fd111e291846e888b145ca0a415f82be34aa21ec5090a1e2ce209fc5a524a604fa21ac525074d0cbe19782f1210910c61af83a2885f1aac1ae857888470e9c136828a863b52a46e340db863a353c3ed8e8501b6111a20fc21f042e07c220cd2930505100e14583a687e716d414543eba1e23da4a3f9170863b1044209831c87bf11445e443c9a46607ec26c4295852a0e82157c707055d0e7e0d48540855f1c3c38b82ae826f32b4191813703150dce38787170e360aba070c0e106450b7e12182de81b7356c74280db1b290d4e0048097014a00aa1a1c0a50c910d0605d80b90b010cfe0b781018af64aa200ec01d01a2040218ac6df03910c26000903f203a0afc7c043018c024f7a17ece39088a2dd217dc2170b910a6614c8c1707c22fe217cc2fb05fa0be45b142fd87060dfc67642fb81da320c1c28b4c85f30e045c242b78242075c004802a85330fbc1f48bea82d3113c0b4879e846b08d453f422f848608e4535415f8a9e347a0a9c551086104e62de953b258504c65bc8b870a122e32072c65d060100de09c82b701ca063c01b80e5031e049400080e5031e057c09c82b70296133c330852102a63da48b8947f026243c20c8c13d055e100c38b86991a51057e15b815f027203940c78037824a00da0afc02702be039409c82b70dc61b742e1865d0322019430b857d000e08a49d7419181ca063c000829905e6457c11782fa82bf041c15b413981ca092c09c873b255504e6072824b032204e4958815f056f03940c7812501ca0adc419953f05f10ade17e8f2701ca063c17c83cb0532043496c830900ca1b4411882b7186a30545cd8aab0e6e507c30a80b50fda081c62242b7862a0adc76a868f24690c563a8868f0c150c263b8822f05890bf6072818f05f24b64125929f032204e412592ab0e761c1400b82fd246610142e783c90142514217ecc35173630e455593f118790be62e880e505b20ade14c818f045f096c02280a11c7216041174299842e4d6a130d5f1172508f69ef8f4a841b06242ea868682634db409840cb819614520decf6f1e960b4479e41638c262e320afd36d247904c6949923c824734ac2868d1681cb04c4072815f07a251c40918bf302c608341e895f5171e2c7c076837d037a42e47a98e3d07ee1bb4267949b21b24354851854d0a0906f69ef91e327be1bb437586df1ef2481490481570a9a0b4415c905517e23fc489b84cf037a1442106c3cb2981058ea3883af0c26041c1a941238262057c14c820d07a203940b18b31047a57d458983ed02462ca415b8337065642e485183f70dda098459141238e7649ec091864d280e10ba15bcb1316620f4459482b7209e403c1fb86ed06522c8c823826184c2575c59542b796260f4439d8223099e197426b82f9056e3d4c86a90d9218a428c2a680332a050ade19482b685f303f4a4d940728ea4b448fb42b7a35e3dc48db86df28fe43ec114923c847b0ebc1f78613020e47e486e833706520bf482f41638262057c0728299047e0e0c11e88152ae5057e22680e5800204c4611819501ca0f441068299113250540af8451056e2cc45938a6d0d1e3a62072c131032a308c000816324f62264a0a830908a20c5417c80e4862b308c93d830901ca057c39982b7164e2cac536861f0486030c6f6854b0a9a2cccafa8b12856f1ccc11f850f183a30bc555861f018637b42a5854d187a57d45cd40e5986a2cb46198c190e5a000455395091792030c40c881f102a1f143b5886f24b203949ec815905a60cfa0b1c131032a000415b816305f3057c17c8b31164a0f8420f87ed103a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc299c49b08ad14a694894b28a4f15dc2ba94ea89cf18c43d441f5834e0fd40fa44c5a6ee557a041c017010601f422d44a3805613143bd441d80023cd21fdc3b706b509ce13a82730b1a0fea138c41d057e0b44801405584e201521f9c3f30521086610c84a2885b086421644ab843212aa042c21901090d0e10c8342855f0864157435b84320d6a0eec21903b90bc610c82f087f708641fd436b84320daa1ddc219077502a610c80a8862b086418a420d843208321f8c21907e10ad610c82b480bb086402e4173843205ca08cc2190231040e10c81028953086427341b5843206d2158c2190561108610c86aa835708640d54009843200221a8c21906a1106e10c85d4839308640e443c78432188a1d8c2190af50e5610c856e868f0864299431b843212a2177c21907610b0610c8346831308640c440978432025a0ccc30518a903560cc82c0803b086429b802100390156a0882ee801f086400740198cc24cac00c8561255a03eca4d84fd072a0d140a586890a9e457c8bd9089085e035200cc527072a10fc9e5805f003215849568055047a0e542a7915f211245c410c8017219213f405485d08033106c995831b0ac24f2c1ca85a30b3617ec2ff83c7043e0064210852925b1108600b842127591586419855d8aba0154a9f455d8cc20ffa1c4c05507fd03561c4803b01a9153e79393bd156911860009097059e4682208c3a32a8a104222dc219048e1e4a186c5190cf2333215ec01506320d9a09ac5d300ae00fc12985bd087230fc2308f2127be1fcc30782b90e86495c3ca887708b639744c582bd06ee0c3409a87cd1c4113f6000902e89e7172c0a744efa94a537c2868dc2854f086415344ed816a2e6226ed015200a18c4809442180fa020c38543ab8b7e16ec8d040618002018210cc421015e08641d544bb809e1ada24fc5bd0335125e0008f68885f457c844871d066e526c81740dd81ba1d3a115c15900b101e611580788593086424f427d8e360b220d0c0150341070e1fb8e66815b070c05640db8472036a12cc2810b4a09642cc849704f906d629381b4835f004c0d74415882a10ba0b4c5b702d107a695181e88693005c1a4432f87960cba080c219020106b62e181ac854f0d0c153442388460e8a209c2470dad1046044955e879f1a3c0b092fa867f087c10b81f2825701144498219067e04aa0aac1551a390b9605c802a856f005c0944221802e086402282b708dd08660008e39082a48cc10c8e39044210440f584c283e300043c18fcb05a2467a0cdc1c72685022e5ba819b03e102161238017010a01fc0b8808b0dad068e1988fbc81f713bc07d82e4813f091c00b81f503f24b6c04f81a3008217b2172cc89079e31ea07dc3dd07d231d2052c52900aa091c0c680fb106612f405240fb848e063410e8440814b361437683fe80ab091c294812500aa063400b85aa80f302941724055834e2294351869d09760e74123812502e216c40d38413068e0e6c0db80170296010404e802b01d603ec7db84dd05ca3c9c19d805500f113760d38440897714a400b84ba897b005c1a044ab89560622157c2af09f9089610b8225031912ee09285ab2abd12e6142805a867f05ec19f411d823a224a0dfc13b037d128e3c7857e893f4f040f5817902da04021e9d4ad09310e1e37981a107a50b761c382dc88c71af4834445996ea07f40f942e598be0b940c4443f852200da21ac1fb28ea505a088c111200110ce02d8036885710ac3999442885730cc3968c34863f40041f2843f063d10767bf8f8705723df220bc70909b9103e20e939908090d6e0c4835b0c75084e109919a85931aac16442f186be0bc21fdc18906be1e720a1c1430745082610481a7294d0aee15d8c8284ef4db4738827687cf17cc72943d585b2128c16d435389e62e6a06ac0d510a90cb63098b9c85ef0964035802a84ef009c13b42f1a28e0622174d02f211245c40dc914c8587146c09e818c8583153430242bb87ce2ea215ac70f0e0a0ba2100c3d5093d06fe99081bf040108dea3a92f505521b0c29f42359d7210ac22c8eb88427424c8ab8ef52071070e1c381c2815b0e1c056823b15d106ce8c293df2131036e1198234819b104c0d9835300a502b61c381c316c502462e18001012202b434486790d4619840668d4f0fb608dc74d40ad856a024407d80db010e02041428089020e197437186eb0b86005c234889902fe03741d1802b07f610cc25884950426085410b93170bfa02b215ac517012101ce039908b0b76460a14cd115212d0986876949f21e9068601084bb09d9057684b93df2305037644c82c08123024433080dc8123037406d846d01f602243068371002e170c37586e30dba197413083a30c2e12540d082cd0afa0b6c2b080e9152605741498e510122319a130c65d0dd21b8c37585c3050a0e2c21983c9092a085c30b958f05de0a9416d40dd892a041c16180dc84330ad474241f7865a40aa06dc0db0cba1b7437185c301f6005c30b826081b7005c0f3936d092a12442e18ccb081e36e47388221043207dc06d42618afa08a414541c38486070a11ec2f70979089e81782f1211104fe09f9180832308f47b541659a9a453a09fd3df212903ee07d866101f604fc06e8411082e38cc6dc94c517c205f472b8e8505760eaa09fc0fb0d4a11bc06e84110432) (ReplayFast.packedGroup 6 0x1fac0f480c798ce031c285850f19c5080e8ae9099066240fa0d5c3d3200105ce0d580010ada080c0b982ff07f20b1c26c8fbb0ea9080e330807d00da4b2c23a846d07460a2c1f9835706be4b940d294a70ba106ae03e92cb00da0b6436f81ab0349000e0018c9c836b000c10841aba46a11b40a141a58dca1b7c0c4409b90ea137c1ef809a830f1dc4843916103d60c020b9c2ff03d648d20a2c421050d050e148828b056210c2041c17301c901f6330808300fa0a4402082890e121c5c03692cb228e321c16285d116820794a9680b9003a0d9a041c07d051215b4924921f200101f62b69249002e179403e8535200101f62b680170bca105c0f281db01060a2c03e81448107105c0f281db00da4b2c02082c1078e374c00b8393028501f61458aff07621052036c1a5030e01b404181db048e005c2f28391028a0a2c03e8171078d06960368083030e1b941ca86df031206941c8839d03d64b2c20841a5873a0e440b8813d0d0e176c145418b83160a7c845418b807e00ec818418780da020c0f5818701121bea0c3c06d0106005c1a0805c810704942b680952bba020c940406d8ada04940d5818b030e091c0f981a5043e07e436f86e5073a0e446c29559002e19741b780470826080c1bd820d00da06d2101cd8108b907de113832f03ee40120d5c24703e6361410f80832625062e6c28247031607cc10f8082828702e41a08142823b075c0d383d481ef0b840d540ef81220db204cc01705c9003697a90008017172c879400581de0aca001c00304060014107809901ee04742338f2f1c3a087424580330aee15cc2ba82ab1c6234643f987fd0fea1ffc410875d0e8a12bc256800d001616542c7807708fe4bb41c18ec885570004749411d813204742338e1c823b001404c811d08ce3b4208ec0f7013213249ef833708a9001600280f788ce03da002c20f0132119c7978e1d0556087404c8f25073e377c0228005029605e40b6811d28fe0ec417b8e46855702641558455899e377a155c0991c6234643f9833124ae3ad40fd8657068a371c723420f8132000c10784551ad1071e0e382aa88ab119c6b1439faa2238c207bcf03013302641cf8e2681330e7c1078d6d013203dc0ac845e873f083c04c839f02b215ba1cfc09901ee00f42ba85711e6e4e3207bc00301ee3bca157c24b290903de2348d5f055e02640ac85750ae2546440840998132375404c84cf073e3bf415788110e9203dc2be8eac873f124c10e4099aa72153c00180991bb211a404c8de30132350c2b08ddd073e11540b08dca88ab15cc2ba8e310fe6495c41084af01ee03ac6e48a8b068a0d5c22a409988ae026479484d7187e1fcc41080f70afa3aea22fc5750ae23cdc61f439f8aea15c41cf851288af0264713439f8ae615d441a883910421fe470884ac81330264107c00308d2080e0008e8c813315cc2ba82031ace352461f87f3104212bc07b80eb01323552101c5b90aea15c4019844f0fe61fe441088390a26052c00285730aea385c25780f701d637e404cd49b0af62a2a002c5b90066113c3fa87450ff2211c3f98821043a02bc38085730406083c37a85750ae2000474984af095a002c075858f29da55fcac484d70bce06dc9438555059e3ba2001c0050006149a002c00501320e7c79484cf1bc50e7ea59800388ae08741cf848b0005026622b845f013214a4797409988ae14a471384570a52170461f85330fe6052c0ad87431dae026425c8e4e88af3c3422b94b280071d0c3f984831006203c2bb85730006162423b4483a9aa3c8a22fc0050992087422f848b1e3d117e00284c91dfa087422f84951e55117e2bb85750b7a54d400187ff0a6d115e401880f055f087424a848b0af23c42002c2af1046200400294b31e190abe002950d01ee0abc6ea44559b8e36fa157c57f1d5900162bb85730aea115425784ad000a0aba22ac5770aea208c3a488010ff2115422b858709350abe005858b13aa115a10ec5730ae215dc67e855b00020abc25a85770ae22efc22f84890906087415f854f046e396222fc499056a153c29f421d843a12d46f381c51e650abe15785730ae215dc67e81a919f2087437f8203090e07e4aac81f307962db41248cd9096e136428385191a060e146fb42af8ae615c42bb8cfd035233e42b1955c843b54e415784d7099e135429f85410e1e08746668cf8855f121c26784d519f249dc2bb85730ae232c467e8a2128ea03bc663858d055e15c42bb8487099e135467c857319fa51d466380ef144249dc658845f0cea03942c0458d8aee15c433186650b03322c68181331a0915fe919949b0af715cc2ba857109ae15ea2bed49b246615cc2ba85710af7133c26a947524ee342a293d4b30a4e35b225acd9b096a15fc6d2857d0a0e15ec6ba85770ae615d46bd8c3f0fe620846678d8d29360f24a3a927719ed12d62bd84d71ae903de32280f7096915f62be8daa8aff15ec2678d748afb15ec26a8d748af736c42bd8d9f0a52366a2bdc4670aea15c46d58d9b007a36c42dc844f0a521fe46cf88390a2605642348d3e8a5314a47374579aa6a3bda2b7c0011aa11586019803d1a8514ce2bb85750ae2144c41a88390e861fe4299454f896e33e204cc5770aea02621cfc60d0e0215dc2b9820f0dea15c4244849119fa340467c8af10b4e2efc25b839e8a6f)) (q (ReplayFast.packedGroup 6 0x26c2a48353273211c460e8aab000202d49b980f7a6c64fda04dcc39012e2e6c55580f71075001604b8b9b18160f6c0028c1501362aaa002cc0b1556307461c8097173633ac5f280b50ace04b41a986bb0cca00040cb840b047225dc0618d0727ee000c30687610ece4b3c40a88510bca2f2403d81a509ca0014613412d812e2e6c1ed8c3910762aaa04dcc39060a0664a0f85070fda1fac40e8c39060a026c60e40f787da03b204bcc39012e30540038c3d07d2184c2718c1c812f30e410586131556090c04b80f7114a069c09640f7848603da096cc0b03520f7477d8c2e812f2aac121809701ef02bc2888c1c812f2cc40e98be515561ccc1248977041e15242a58505185e03dc0d4809703e63924096810d09fe4b241b883a528f2051c611420f9c4603b20e9c61300023ac46058aab0c42074c48680af0a921412105c007187907e61ff800707f907d619b833309f906262dc818883d3125457941dd86ba0b8404b41db880e0b6201cc16d02f2025a00dc0391b06204c7a840118036004421294cf0581075623e954e8393114422341bf8d620c2c1ec83b2837b08a434341ad800211848bd414d8952186a060c621018205349e9829a8343056c133418da95e5362026c31d1c61012e025804d000503be36e80ee83134f8ca07938c830f092c047822503a905ce194915c82cf00749304149848e04941b7413b827a146c9fa4115883611ba07fc52b0aad03ee0008f6681ef087c17d40ef8dc60622074c0012059037e12481f4818f0e242034039807200cc01f8f38817f000439b83e11e1102b65998385182d029e119838324e90256292808e80ab16642cd8674804b0094048809528510096048942b00aa1baca608be10922530400380250cc22e3c5c88b9b07020bca02ac0910bfe0a9435e825b0512015413a80e4812b001c00d825b0fc202a4292843e811f092c09d808e81074cbc03584a2805702ec05c82bd005501f611e943301f501d622587fd0ee63444848811506561acc8424071800206f2033d22b0805017603386ed0dd601741f28ade80cf1bac376805d0932193463c86e50dbe019c35c8323086a0edc0108d81090a07242d1851707ad019e02e86ed08ce11b424c864d18f21b9436f86610992135403e926907a6019c19280211b020d6c7db83ad046a220c13587190c72014423c81cd02ae09c2033c6ed00ba193463c84c924d20f4c24c807d0a4a11b4372800707ee093403383bb03ba029c6c04067851a019a02ec6650c9a001c02e889306460edc63c825d091601c403a92a927820b24267809d02960d1cacd93af265e186419d832700a251f203ec6e50dbe09741148365010501c633086650c9a001c02e8893064603241fb83b718f21bb437286df04ba122c9cc8075034a179403e8071012a0a22038c35706c601c41e340959c8a0d6412683c680fb01f403393a505ce051c28183a702960cec193947f00c1019e29288ab00cd01f6114827e80e3093423a8b0080bb001c3268893064900a6927807a803b0b5401485ae800f4b2c003801d00b6017403e803680bb4b2c0038071003a01741fc8f2700b6005c23380950d12197c32c83150b5e14d419d83270c16286430c409591560f4407f916f210e45b4162916322c2488ca5380a103d607945ba81350c02168c05d90ef0d7209e407b406787a20b1202ed2cb000e007445580710cc20f441dc401d803a1b7c2928094803b091c2b581250cc2001c9658525098a025400e80ad010a093a00ec01d048e15ac09281670a4a02540d286e5000e4b2c33080c7002e0d0412384c503b60b0402080af00de052c00b83b1031a0174015837107420d6c13e80bf2b6e084c215820b0482019a04ac0072596049433084c5048e15ac0b3865d00e2005c4e381f9012a5774020845b07e20634a7283a0803b15ac0388661048e001c00b92cb0e1249242f2801d0a4a1c5c0928247098a3d7414a809306820632063c00725963c9a056c21f083e1bb40f94071812202b403882470b861bac37480072596049432e86610586272caee8095261e130424785b107e20104a118001069212340df8064815b01c437586e9024a07e2038c007259601c403ec661074d01c637586e9092a07e4003805b09aa00da036d005207e0b3c27e405585120a4402f8520800f01b42e186eb0dd2005c03881f924620b6c2ff80550c9a48cc0a481ad000e175c077405580da1bac36e86e3002e4b9425880550bca062202ac5ff0b861c5c3238055029101c624a806da5961b240db806d00fa15b4330800102e601c40d282d9015e02b42978a9301d2031c1f08f07211245e48b8825f08921fe4423834f0ab102b603e8071034a0b642e880a102e6141c330806d002e4b2c0d080ad07722d0444c82e701760bda056c1730a0e01c400b81a100fa06942e882d90cc219742b6806d25960e8c93b8899099e54dc04a80ad25ca36a414540ad8142529c1368e2e80e305cc00086610cba19942b6807d00da4b2c38389c708c602b4038868516820c840c34071a59601b403e856d0cca19840008173138e1c1c23180ad07961c3c00b8a9301d2031c06f82f9168201c40f480af200239041e941e99e0e0d3a06fc52f0a0e1dc40f58a750c0102b63878707015a005c1b883a30d0a0d8403880e91c8206ac0a180af00ba01bc05f80df0ece) (q (ReplayFast.packedGroup 6 0x3e3484b908b0d164232013c47b028e097cac88f210fe6172c3ff918d230e44344d89188804b00cc15a809100fa18cc844802722bd006604880010b860ad40df802500ca148c0a68661086600dc2ff814b014a0064419953f047a041408082e8804b06fc2e187170e12561c00e8119092a009416d4065820e024434080ef00ca185c0724065800202443418065092a079a063c73b2579029e41980c68137091c220407fa68603c40f540538ad218341fa8110803f007c053888b15b208845888b0b00a62a1403f85070a122bf4556824b072e0224957407f955a0e5c0d7405396161cbc336850f0d25007e0538ad904422c44577801f03061cc44458696803f149400f8247080d007e5888b0b044e142457e92eb15b2088457783cb10821fb43c4801f0586233c070810d024a01fc04d8a9700a6100200fcb111616089c2848afd25d604f456c822115de0f2c42087ed0f120e840448149290a04dc54b8401021a049c08f8cbb160a007c1da422795de2c2c1228b110e62029c42b8584814f2b6411083cb0fde029c57788411615029e5858ad904422c440538a850a4a089c114844c844f092c3c5850915fa089c114c3971559089e975813d07960b0c95780e1021a049408f8017152e10141a180539976014c58240a796222c2c3bf87d115b2143c0978f5b044e2a5c0538ac8844f0fd4564830b15c1088658883771591005e00b83728353005c0d4421f802e0e1a0a6c017029900ae00b802a8107005c041421d802e09ca072c01701c9084e00b87868423005c2fe420f802e18fa105c0170bc9081e00b831a83ff005c2e741f3802e0bba0f5c0f32382447415f8fd082a72dd430182fc826304c461881531855079e21b92232a0a0bca0edc03d02261dbc3fc8e6f25864682013c0010b86009c38e842f0c9a1c2c0078276834316ec0d041d589b648f20e5c05d0985035e2e080d6835306a4186899f042a39220e4c493273106fe32e81e68363184c61b41318a564d9c0a9854d1739048e0988d1b024505de29e8b5282d74dcc6269352820304940bb816b0202198c33081b11ce20b6a0d8c125255a19840bb816b0202076a070ccad044a03820d3c6bb0901060e5428b0b0a1e2c4209dcf43200904ce2a3807102b248d2096c52b07a5036e121834c818b4e649d083fc817f098c19e40b381b608bc13d40958ad207cc0d895848067024401992ab0e7a1a040834033849610cc34085c326da085c2788289083256ac083400d806630ec619800d012e2aa2006cb99001a00145fa80b3017e0e0c1bb8b2f1802049404a40bf806630ec5fa83ef001a00146198aa9048602fc597850f0306152c616826f161a30042228c24817f02cc0198c3b17ea0fbc5cc800d000a2aa46198243024a02fc616854b0dee141c2b4808f01be30040998c08817f00340028b99155230cc12181a90abe04ec5868c24816700cc61d8bf5001a00145cc8c33182602cc1c08583165e526461281d5185902ce006800518260e14619850f029600cc61d8aa917ea0e9c57d844d0a2e3092052c125014900360008033187630cc55480170166025c5cc8569034e306c2918bf5017e04b403785df006e2cbc1b8838f18020034057812927ee037c3b28adf18121f143aa81591a6900362b484990a0a003205fcaa9186600cc61d8097173203141038c1b17ea069c2b480b30002304c2749379017e1fb42a580af103a30b4221849900b611c40e484a0818b00cc5548c331876025c5cc81a70002090c0628c1b17ea06fc60984e9079a4de405f84090fda152c0578769185a110c92c8151165d06fe5548c33006630ec04b8b99018a306c5fa85230ad200041218017025a01bc2ef8037165e0e3c600840d025e000c0da80af0fbe14140df8c08825b0924619803318761ca45548243002e4964a89876710a251b46168e41035204b4724899f2291031655480c31835025e2a88096816700040198c3b155230cc121860d01660314616854b034e3c04609873d0492024495541a798760fbc5fa40c5816600cc72086630c3502ce0008c33006630ec5548b9909da4bdc60d40338cc2072c597800718662fd4062824b0e76159c0598c0925562aa42768b9917ea0fb41c6809118020c2c0198c2d2b161c82019caa909da000436484351f7a45748a7915b03a600cc0b440b387ee069c05940c59826001c5cc83e3186607ac42087ed0ed2001c6198aa909da031460d41cb98b2052c0038aa909da2e6461980050a1e2fd40ff83ed0396082c22641cb9866052c0038b99000a07fc287842b1552090c1d381a71812065c0e592b32b31082e2918517000a31649208c2483d70e04330800483af187c3998c5083a7086466941af8a4a11320d3c5670122070a0b1c163171104b639e839b0259024e0bc816d020102162b48093034e1494123812503e6087c042859e812704942b485250125069e0929584833308dc1e94129817206640f581e103ae10840944199817206640eb81e1058207ac094c0270251066614580b903c2075c092835109aa08820bac4bf074500ce019803f1e9501562d08054819b00ccaa84023804606ba045c4590115007e00f80cc828f000414c412d8cc6147a054c25b06d5026e12d80a8800b30d40028c38812f0b7c5fb82070aca2132002c005187a025c0ba8b9a800b001461c80971736) (ReplayFast.packedGroup 6 0x20740298215042e148c403850b15fa01541029339262e2bd422880a92662059c55e4053800e2c2c587873302960124577837105ba1fb4429823f100e142c57e8679007e0254027c0bb0172024a024c00712b22ab2021c0911f6e00fc0c580170086539c05e86190c160cec030808d0146124c21d85cb0bea5644129805700520f9c26c84dd0fe61e5406e822d0e820c4484240438122005c01f8ed50a8e00e428e95910fe6208402184cd05ea0b440d18cd48087400424c86090156121433885b2807f006c01f84e1006e006a01fc1290037024400d900109aa48d476a8097099e00fc0558a0a807f000428e863d271a1fcc41082d903da07c40f181d920020adc004804f05e9006e0489001003601c40be84cf09ae1f840cc401b81223b5426a9235007e0b6426b8053200201bc021834300be052c28e8e310ffa1d7400d804903fd017e28e8e310fe620840f89001012e000411184cf009e424484282f5293e176426d8464807f014c037809105b2400401f8179084e101ca9f83a7034a451c14540538122400476a8097000205b426b87e10a3a07c42678e31046e1fcc410804f2122421473a94ab211d013e11b8001002e0b447de8fc71cea52ac7e240438d3a1c5c3878179084e050c1d3403f8122400416c834304c6069419e8406807b024400b8f8d1dea3ef401cc09105b20f9402e81f900a61012018cfc91f9a3cf401c80310eba1ff47188fc280733f3479e847300723f1c7c687531dea3efc32b8fbc807303cc7e48fcd08e63e340d08ef51f7e003c7de864d01b100c625d8fa4805b03cc24f4017809e46748c2803122de426401f8017005a3dbc02191a10312335487c83330652017c8be915d00ba140404b809d2a820d1c9e04031a13200b47b78017099e3c6c61f87f30e8611a429d402d805a45bc01e9099002e46149ef809702e500b6027919d007a42641d5803100de468400b9185187e0b6480087f30ffa1fd43a1875d0e8a13bc8c7802d21f2032c1de83bf007201ac03184d7233d01ae1af83bf077a0a740ee82e304da0cf40bc82b1074d018e00b809722ba426432884cf23261e648cb403980d617741408063050600e417182b107e610a4213839509560832065c017007a400497a8a0a805b461401e8fcf213246840168cb2812f0f94a4d403d807a013e26a8016807b01bc00b843f005f04a402282c924ca174200bd1a121320a8c00b9185207e4d143fe87a1007a3dbc01788550672080c8be864d0196025ca9283570b26013c44981b707ea076c06b814b1c9a467204bd03f002e3dbc01782a3230a4d143fe875d0fe6495c01e90f90516025c9f082d71b8d032e065803d002e3dbc7e783e5005a549487c40cb807a06cc101864d01a6032c06cc3e52a49034e81f9185002e06cc101864d054600f47b780cb0f2e0a84a9283570b26052c8ce8e4d1126134406f40cb8546005c8c28f6f1c3643e2027c0f301e2465c0fd915c807b00f48ce903f002e3dbc8b78157005e034c3fe875d29be119c8c7403d802e3dbc81f916f005e00f487c93d50eba1ff4027403d807a463c8b7903f230a005c7b785dd00d6141c0ab802f23421a3c0ea80ca807b468481f80171ede45bc01782a3079d005e00b80d92309005e81f9185011200f40a591a105464e343fe87a1213206cc1e08339040645bc8be805d002e465c02c81b703a60f942024017811204247dd801704320f9206cd03f01b245bc864909881b3016c81f803d050a468484c81b321f24e3419c82030fea45f4326874500ba046c34494af01b2039c20383ff074602e418c85b281cf0e2c213934906420ec4a4040d987ca0c7c1c581f881a7461481f803d23420a8c227404f8fe24612016c5cd01a60364016804f04a63a7c151918508723c844409551039a1cb43f992571b8e09a40978a1710e621e43e581b51eb603d4701400b8b9a002a070c7f30fea20843a2928b04c1036e24581c881670ac4a5740979ede426423590f8810b02cc56080851746159c6418097191102ce07b8c89010a2e8c64180db0a9a32040d380e118fa003c33080ed1582030c64280010166039c0118cd32bc5036e6428c830e6631f40078ac1018605ac2388499015e000406d40f7810a2e8c5608c8518fa030c30f830281df1144775408581ee320c0038c89158202145a2823b18fa321430f8101052e027c63f850b01de201a080cc83000e32245608085168a08ec63e8c850c3e107207bc0ed190a31f430f8007191202145a28c8329c203be42888750b8d0216292808501de01b4012806f015e00042458c8315823214003925107fe4e6414b40ef800e02142a480af190606545608c89175a21443b3800127ee31f2070c0af1906198407680e11746110c9c18e3b168a512c63f40e79582126423881d70a0e143c23794f117d5038605a8ac0816706dc2288ba319062b0405a8c7d014b03dc5e4409f8a3206a2049c517043d01f60ec811c80db049404f4065824a084a01bc125012500ce0a580b2805709b410e402989ce04d2013c00100d9009625e8d88804700a40734019993e2b0c621819f1935003e00c8023012206fc00782888047041c00080190122148c21f80870cc20a249498033037e4db410886631ce20ad434480252a7e38d41ff85690792095433d85b30056008c19f8469099e00dc0138596806f)))) (q (q (ReplayFast.packedGroup 6 0x1574076404d8a8e000400b801d01e21dc4a2a85b7104a1472023cd1121210076000801c80730b3491a9505055900ce24c860d005648d430684cb0ed900ae283800f005500c62b484d880570b64000801700061474800923500561dc40188f8d0066151c0ad8075016a00d65428613150100ce00080311f1a147400b923508961fcc410802b012e10fc267846905e900c601587710a3a43242a38001002e0b442a980971f7900ae28e8001002e006c2a3802b05a200e43898fbc8057147400080170c7a3b549c687f50e8a1fcc018802b0b7a10e40ce8035099a00ca01ac0010072005a019c00121223b5400b860f1042000c00d92352002421417a82570c8a11a43ca81330b8a17840548162806300ac28e8001002e184c2de92350036151c76a84cd006601c4099803115020b4405a822b212100ce000863d271a1fd43a286130b7a12e401c80e12aa217ac28690671dea43b2015c0010a3a18f400b801b1daa00ac3098033097255447d282d120cd00ce00080170a3a3b542a3900100e211bc0238031019a0b448338111093206ac1df80ab010500ae0008017246a147400d85470c7a07c496187f9108e40040158031038a03fc0d5402b80b612e40438469005606dc021402b825a155a00ed08505a23ef200cd0612109000e01a804d0056001c001808500321984076852f0eb600742878c9f15860aec7838c8a803b2c545a680d516950066001802b000e000410083fd0c65000e01a8507009a159c007802b000e00040e1866101da14bc332865d0222224cac484d9094e12dc02b80330a1e2b0c5d48c7708160f6c0cb8019003a38346458cd30186000c0a8819080af2d3c58a8b4d16864d045a54035805600d45388b4f000201345a6802301862d1a02ac18b21163d2c84b908d14224b0a01ac5670002003c00b802b00ae148c26a84c9006a01cc09f805f059e0154845909101e6066a02fc4d50056159c00084c9001e122c236813f0316005c319805d00be082cac082cb0c160c9c9618d190fe6423c84887792109017e26485230cba005c00386e50dbe0694334853f0a2e017c1e181c3001a10ac5c78bf302ba2fc45f4862b102d017e148828b06be06f201ac65d0cca00ac076804d0ace000400780171f963e0401a8fcd1f863f1c96185b701e61fcc0cd87b910423f04372805d0dbe3ef432283131cea0df47e280631f7d015e026800f0056001c0008fc91126562400087512126539c7b681931a32466a026c00f009a015c02f404d800e00ac0268007005601a4287866101d901a653880b51629017e057923480af00ac003804d0002003c00b80cf0c220b4c15f80af0ace141c26a84c90932315404281c325ea0c241aa8883222601740e2807e809b1294561402b8002015c086802b03ee017c0038069210e4224845809108c217dc44794e711263d2c5458593068a013483340698002015c086802b03ee017c33080070672457c04885d105b2539c449806725a61cec35e81e88057000402b810d000e1b24376805d0dd6080c31385b70056097c16882b9066245648828e7b1f7a539c7b2853911021ff43fc875d108e122c8a980690eaa012c2ab852d09924552025c8810ffa1d7408781c103761e5c025807680d3000406b86b7054207040dd804a805701a4245805d0002015c086805f0c02189c00380690a7239bc3f9882103161974332908501e21bb484a86eb040616dc36f86e50cc21b2484785f11cea04e484884c90eaa00ac0ed81591e96016c25c804108d2010a015c057021a00043aa90950c4e001c29c8e6f0fe62084842908f1cea42443fc88390ffe1ee444980f1021e01ac1d383a303f203141a283a9098e0c5c26d81752826190c289802b29a25604a58907080d710e4449825707ee01ac26384db0a2a144c2f0830f09e901ae06481a7096e334c08a923c80d3015c02e8001021a017c30086eb0dbe1b9437686610cca197424c8063a002194498a92f50a8a01a202fc32b066a0cdc844805d2109015e00380570fc24aa426b800f099e0664800405780ae0004074900506520ccc815805d09f9015e048803f0a8e00fc000809100aa13f402e902b0dda40ec36f86e5002e40f42db8661000e0324802825f05724074a738f45206238c43f987fd0fea1d0c3ae8745091640d43cc903700ae13bc819841b08ca13dc0d281532b020fdc21140578002132481c40558796009a029c679009d0126024814b000e014c02b8cf501da0ebc1ba8cc1283a0154634405780a619f202acd2b1a5a08ec0a584b30a0e048c0b08d0901de2262029c371000e51640298cef06fe328a029c37128b20124007814b000e014c02a867b00ae0584128809f009e077c2b483d308d209aa02bcc1719e601ec4258851256a1d9c02b806f08da11a432780e280af33ccab7828f27d2315a02ac053000e0dc4a2c8caf06ea014c1b894590109014e024800706fe0de40298c7302c2052c1b8837f000e2fe433d8507000e1aa45db8ca702ee3124173862104ca073a029c37f009208ec39b858510a21d9c62a800f002e001c4588c908093001c58880550e0a1c1c2918053000e01245778b0b001e15a4564837f089a142c57e8dc1009e0f4c980405580a6001c0248aef1592148c585837f089a142c3208afc80a7001c0a5804915de2c2c11f8b0f0e660dc416e87ed10a6) (ReplayFast.packedGroup 6 0x11a4220868905fe423411881830182397200ac0012116002484480110ba20284003805b002e16cc07580270e46127c2499094800b001400480070006000401b803f07724bc414880ad00922cca002c001002e001c0018009002202bc013800505fe00547a58159006a2e2c5b9846f170e114405240158012001417f80270002005c0d685b7002202bc167803b1d06125c24991710c6645e402580d6800b00240138001002e001c00180110ba2028400a84d10a46145c0fb94af0552006419b83b900ce037c0028893016e2a2a00cc0090ba2004405080070006000400b8523004e0054a5782a90992134411b81f7035a16dc84487232116424484a83ed00ce016423380df00aa057c2988bd8802b000400b800909a2132400982cf0c5d004e844908b212a00b4848400d802200242e880a1000e00dc01784d500fa04840f082b7086607cc0a2400b89260042004c011000e000400693c1001211a402d818b002612e400c82c702ba002c00a833b2116028496b85b302fe2d2200cc009000e004c25c8469001a000400b801b0032005484990f70052462a00cc00700b600449e080030002182c00c86268037001c02d80112782000c000833b0a72006632680e7170100560088007001211a400984b90002002c9e0818b00b60104249800d002e000c790864b0d12184c0218123017247242d9401380120044003800100e64f040c5805b0082122c2348493001a005c00182890026074426c801501ba1d5429c8627089e053c3fe85cb0ee640cc08b915080270044003800900b60a2400093c103160104234800d0026005424e815b206240f42799032802b001c00893c100020b14300834b076e193491b83f080270b1c0ae801302b6421c66a91608027401466a9030801300340088493000e4f04001843f091611bc26c80090026005405d8407080a109c06d93a509ee13e405f8001002e001c0018751007a0c9c22986248013004421f80072782000ca678019295e042c00484fb080e0e8c211828b03ca02e420a40098022533c26c8001002e001c001846f087e109caa380090ea200f41938625247a056425b84f7009e2c5a00cc011299e001c9e084d9000610fc351869d0032101c2079265073204c43124019a99e11bc0f280b900a600241038635265e01e417580d0801b11b4006801b0d4a001c001810b002252bc26882c90a0e0a2c2338517087a006405083692a5e451c17883f3067a0e5434340198002062c0398011015e005c0038003007a182c19d86250c320c9c9a280510b9617d43f987f9039a4ffc3098743108e007ca52810f0a621562006c01b0d4a006400080170a2e00160038003001a001430981b1166602c4614401b803200440008007000645b484382c522c20bb423a805b01f634643008523031900661b88475000e141c00080170006003400c8613155a030c60f4019802202bc0008017000e000c0068613155a008c61b4011803600442a384d3000e000401980168023006c00884d1099251d40d54011800e0b6400e90010036000c202810d000e000c0fc84d1295e092404540078a4a00ac000801b001e005c01280410072004400380210b5a028401e82c50296062c19d85bd089e1ff43b98117008a017400c40458002006c0078017004a010401c8011000e00842d680a1067616f4015818b0ea200f422787f50e8a1ff43d082c5044a011402380890002005c2de801104b201842758e6d212d011e0478406808b006c0128041007200440038099004300840328892800f000401c801b004a01040b88181076202f4003804506d206dc0078017008e422c2df802b000240c4845803904c60ac421e83fb0a720592023c039004a06040b8804504c6006c1b4804100220ec42d680eb017a07bc00381b7299e10b4000800f002e00ac0a585bd0316113c3f987fd24ae1dcc08982b1016610f4a97804723920b5407c90171cba40ca022c01b001e00e4012804102e206041d880bd0056000400b803d002216b407581b70296076c19d403d800204ea012c01b007200ac96d8025112600f4249848b081e4e9415781cb080d00f6015818f0072006c01292db2762124c245840f007a101c21382af020500f600d8039004a00ac237836901921b9408a8465142a039427b8603034900e6292800f05b21744050803919a6124c03640398a4a00ac96d809b0a4a000400782d90056063c01380170296224c249803903ee2a2c2c98391253e0fac1f683e1172100e600080730c660b3c84581c7212900de16c93550ba100ae0158037024a04ac0228307255202741a3843e8057003c00d816f02f640041a184cf09ae066200fcac91946470c648401d8a46006e00d800f05b1006e01c802b001e013400d801d014e00e4015800f009a006c00e85470002005ca2a814b003e0b4401e404785c20a9a00fd001295e07f400d85470002005c0a58f8d003e015c9cf84cd008e147202bc407072e0cb4006401f836e02d42038397071a007c309800c803b151c00080170056052c376805d003a03c428e81db0372437a026c0390056003c800804d00be07e41df8125030a101c376805680bf00ac0929001018e092c955840509ae1c141de8057899e150c1e9404d807200ac00787710002005c2a394550d1e015c0c3801d0656013202bc001002e07e41f2801d0656)) (q (ReplayFast.packedGroup 3 0x16cca7382092a5e03f408494af0a4600c200ac46d002200242e894e7000e016c00680a10b66000400b80050c260bfc00a8a930ad2472200ac00905fe001c00a80110ba2539c02d800d014216cc0008017000a184c34e8019043607dc0848030803305042814015802200242e894e7000e016c0008017000a184c1dc92f1051209b46374005802200242e880a1000e001402d94e701020adc0048005000e000400b8015059e45c431981f5077212e40d690f1005211a48b940158022001402080090ba2539c003805b0002005c0018081041e009c03782930316422c2de93450fe6495c00a84b9035a419c0b493e108da) (q (ReplayFast.packedGroup 2 0x660aa9179059e4252006c00d0012004c17f8027036e00540008017000a15a400c82cf0d9e425200cc0090002422424b80d722e1004e0048027002a000400b80050c2600440d6849308ce13240099089092e45c41e29172802700140048001002e0b3c1f78012802b001c00180110012174402d80150142) (ReplayFast.packedGroup 1 0x78009001a00442e880a10002005c0038003000a184c005848b00260aa49cc80188027002400680370026005400380030ba210fc30186070165)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35534 : (runProg 6 (evenMask 217) (s35534,get4 s35534 0) p35534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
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
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h20 h22 h82 h86 h88 h90 h100 h102 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7034 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4510,(R Z7743 u98 98),(R u15 Z728 15)⟩,⟨(R Z1549 u90 90),(R (R Z5244 u20 20) u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2738 113),(R Z6189 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3856,(R (R Z7199 u82 82) u116 116),(R u100 Z177 100)⟩,⟨Z967,(R (R Z4748 u72 72) u120 120),Z967,Z967⟩,⟨(R u102 Z1905 102),(R Z5537 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3061 127),(R Z6356 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4068 u90 90),Z7351,(R u65 Z446 65)⟩,⟨(R u22 Z1197 22),(R (R Z4895 u72 72) u120 120),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2238,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2238,Z2238⟩,⟨(R u63 Z3244 63),(R Z6550 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z608,(R Z4316 u90 90),(R (R Z7527 u88 88) u98 98),Z608⟩,⟨Z1407,Z5050,Z1407,Z1407⟩,⟨Z2477,Z6040,Z2477,Z2477⟩,⟨Z3445,(R Z6887 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R Z7072 u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R (R Z4634 u103 103) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,(R Z5298 u20 20),Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R Z6218 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7221 u82 82),(R u65 Z226 65)⟩,⟨Z1069,(R (R Z4773 u20 20) u72 72),Z1069,Z1069⟩,⟨(R Z1999 u40 40),(R (R Z5582 u90 90) u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u122 Z3109 122),(R Z6394 u88 88),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u106 Z492 106),Z4118,Z7423,(R u106 Z492 106)⟩,⟨(R Z1283 u90 90),(R Z4924 u20 20),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2278,(R Z5866 u120 120),Z2278,Z2278⟩,⟨(R u127 Z3262 127),Z6612,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z643,Z4362,(R (R Z7564 u88 88) u116 116),Z643⟩,⟨(R Z1442 u90 90),(R Z5103 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2529 113),Z6068,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z6915 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7095,(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R Z4700 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5420 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2929 49),Z6260,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3990 u72 72),(R (R Z7248 u82 82) u98 98),(R u15 Z308 15)⟩,⟨(R u22 Z1087 22),(R (R Z4815 u72 72) u90 90),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u106 Z2119 106),Z5652,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3163 127),Z6450,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4174 u112 112),Z7474,(R u79 Z551 79)⟩,⟨(R Z1312 u58 58),(R Z4966 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨Z3317,(R Z6721 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z684,(R (R Z4411 u90 90) u120 120),Z7621,Z684⟩,⟨Z1494,(R Z5170 u103 103),Z1494,Z1494⟩,⟨(R u49 Z2551 49),Z6108,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3563,(R Z6948 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z7167 u116 116),(R u65 Z118 65)⟩,⟨(R u22 Z882 22),(R Z4724 u120 120),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u100 Z1800 100),(R (R Z5503 u112 112) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u122 (R u106 Z3003 106) 122),Z6302,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4032 u72 72),(R Z7288 u82 82),(R Z375 u40 40)⟩,⟨Z1167,(R Z4848 u72 72),Z1167,Z1167⟩,⟨Z2193,(R Z5740 u120 120),Z2193,Z2193⟩,⟨Z3212,Z6500,Z3212,Z3212⟩⟩,⟨⟨Z585,(R (R Z4224 u20 20) u103 103),(R (R Z7502 u88 88) u98 98),Z585⟩,⟨Z1377,Z5006,Z1377,Z1377⟩,⟨(R u102 Z2382 102),(R Z5992 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3392,(R Z6790 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z4458 u120 120),(R Z7691 u98 98),Z708⟩,⟨(R u22 Z1511 22),(R Z5211 u20 20),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2652,Z6152,Z2652,Z2652⟩,⟨Z3596,Z6983,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z7044 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z4530,(R Z7761 u98 98),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5255 u20 20) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z6194 u82 82) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3863,(R (R Z7204 u82 82) u88 88),(R u100 Z187 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4753 u72 72),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5541 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3071,(R (R Z6362 u88 88) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4076,(R Z7400 u88 88),(R u65 Z452 65)⟩,⟨Z1235,(R (R Z4899 u72 72) u112 112),Z1235,Z1235⟩,⟨Z2248,(R Z5837 u103 103),Z2248,Z2248⟩,⟨(R u127 Z3250 127),(R Z6556 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z612,Z4326,(R Z7533 u88 88),Z612⟩,⟨(R Z1418 u20 20),(R Z5054 u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2510 49),(R Z6048 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R Z6901 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7080,(R u65 Z32 65)⟩,⟨(R u79 Z753 79),(R Z4644 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1645,(R Z5302 u20 20),Z1645,Z1645⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6224 u82 82) u116 116),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7229 u82 82),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z4781 u20 20) u72 72) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,(R Z5586 u90 90),Z2095,Z2095⟩,⟨(R Z3122 u116 116),Z6408,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u106 Z503 106),Z4132,(R Z7431 u116 116),(R u106 Z503 106)⟩,⟨Z1290,(R Z4931 u20 20),Z1290,Z1290⟩,⟨(R u100 Z2288 100),(R (R Z5870 u112 112) u120 120),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3267 63),(R Z6663 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4368,Z7573,(R u79 Z648 79)⟩,⟨Z1447,(R (R Z5111 u90 90) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6082,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z6930,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7115 u116 116),Z88⟩,⟨(R u79 Z787 79),Z4704,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5430 u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6276,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4000 u72 72),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u15 Z318 15)⟩,⟨(R u22 Z1091 22),(R (R Z4825 u72 72) u90 90),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u122 (R u106 Z2165 106) 122),(R Z5685 u103 103),(R u122 (R u106 Z2165 106) 122),(R u122 (R u106 Z2165 106) 122)⟩,⟨Z3177,Z6463,Z3177,Z3177⟩⟩,⟨⟨Z562,Z4184,(R Z7486 u116 116),Z562⟩,⟨Z1355,(R Z4973 u90 90),Z1355,Z1355⟩,⟨Z2348,(R Z5963 u82 82),Z2348,Z2348⟩,⟨Z3324,(R Z6749 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z691,(R Z4415 u90 90),(R Z7627 u116 116),Z691⟩,⟨Z1499,(R Z5180 u120 120),Z1499,Z1499⟩,⟨(R u49 Z2596 49),Z6119,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3574,(R Z6954 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R Z7176 u82 82),(R u65 Z129 65)⟩,⟨(R Z940 u20 20),Z4732,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5508,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3018,(R Z6312 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4040 u72 72) u120 120),Z7302,(R Z379 u40 40)⟩,⟨(R Z1176 u88 88),(R (R Z4855 u72 72) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,Z5745,Z2203,Z2203⟩,⟨(R u122 Z3220 122),Z6519,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z591,(R Z4236 u20 20),(R Z7507 u88 88),Z591⟩,⟨Z1389,Z5011,Z1389,Z1389⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6011,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3397,(R Z6795 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z713,Z4466,Z7699,Z713⟩,⟨(R u22 Z1515 22),(R (R Z5223 u20 20) u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6164,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3616,(R Z6989 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7049 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4540 u112 112),Z7844,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5264 u20 20) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u22 Z2766 22),(R Z6202 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3873,(R (R Z7209 u82 82) u88 88),(R u1 Z199 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z4764 u72 72) u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5565 u90 90) u103 103),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3093 u58 58),(R Z6372 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z473,Z4098,(R Z7406 u88 88),Z473⟩,⟨Z1251,(R Z4903 u72 72),Z1251,Z1251⟩,⟨(R (R Z2263 u36 36) u42 42),Z5856,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3254 127),(R Z6563 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z616,Z4348,(R Z7541 u88 88),Z616⟩,⟨Z1428,(R Z5062 u20 20),Z1428,Z1428⟩,⟨(R u49 Z2516 49),Z6054,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3463,(R Z6905 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R (R Z7085 u88 88) u98 98),(R u1 Z38 1)⟩,⟨Z758,(R Z4680 u112 112),Z758,Z758⟩,⟨Z1655,(R Z5306 u20 20),Z1655,Z1655⟩,⟨Z2872,(R Z6240 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u22 Z250 22),Z3930,(R Z7236 u82 82),(R u22 Z250 22)⟩,⟨(R u22 Z1079 22),(R Z4800 u72 72),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2107 u42 42),(R (R Z5628 u103 103) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3128 63),Z6416,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,Z7442,(R u15 Z519 15)⟩,⟨Z1296,(R Z4935 u20 20),Z1296,Z1296⟩,⟨Z2303,Z5890,Z2303,Z2303⟩,⟨(R u63 Z3271 63),Z6684,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4380 u90 90),Z7586,(R u79 Z659 79)⟩,⟨Z1469,Z5125,Z1469,Z1469⟩,⟨(R u113 Z2538 113),(R Z6091 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3542,(R Z6936 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7126,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4710 u112 112) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R u113 Z2953 113),(R Z6284 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4006 u72 72),(R Z7263 u82 82),(R (R Z349 u72 72) u103 103)⟩,⟨(R u22 Z1095 22),(R Z4832 u72 72),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u122 (R u106 Z2174 106) 122),(R (R Z5702 u112 112) u120 120),(R u122 (R u106 Z2174 106) 122),(R u122 (R u106 Z2174 106) 122)⟩,⟨(R Z3198 u58 58),Z6475,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z574,(R (R Z4198 u20 20) u90 90),(R Z7492 u88 88),Z574⟩,⟨Z1363,(R Z4977 u90 90),Z1363,Z1363⟩,⟨Z2364,(R Z5975 u88 88),Z2364,Z2364⟩,⟨Z3328,(R (R Z6754 u82 82) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z695,Z4422,(R Z7650 u98 98),Z695⟩,⟨Z1503,Z5185,Z1503,Z1503⟩,⟨(R u49 Z2609 49),Z6128,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3579,Z6965,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3827,(R (R Z7188 u82 82) u88 88),Z146⟩,⟨Z950,(R (R Z4737 u72 72) u90 90),Z950,Z950⟩,⟨Z1871,(R Z5519 u90 90),Z1871,Z1871⟩,⟨(R u63 Z3037 63),Z6328,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4048 u72 72),(R Z7309 u88 88),(R u1 Z414 1)⟩,⟨Z1181,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1181,Z1181⟩,⟨Z2212,(R Z5750 u120 120),Z2212,Z2212⟩,⟨Z3227,Z6528,Z3227,Z3227⟩⟩,⟨⟨Z599,(R (R Z4240 u20 20) u112 112),(R (R Z7512 u88 88) u98 98),Z599⟩,⟨Z1394,(R Z5034 u103 103),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6024,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,Z6813,Z3418,Z3418⟩⟩,⟨⟨Z718,(R Z4482 u103 103),Z7710,Z718⟩,⟨Z1519,(R (R Z5230 u20 20) u90 90),Z1519,Z1519⟩,⟨(R u49 Z2706 49),(R Z6176 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z6996 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7057,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),Z4548,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R (R (R Z5288 u20 20) u103 103) u112 112),Z1606,Z1606⟩,⟨(R u102 Z2796 102),(R Z6212 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3877,(R (R Z7213 u82 82) u88 88),(R u1 Z212 1)⟩,⟨(R u22 Z1027 22),(R (R Z4769 u20 20) u72 72),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5576 u90 90),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z3097 u58 58),(R Z6388 u88 88),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4110 u120 120),Z7411,(R Z484 u42 42)⟩,⟨Z1273,(R Z4917 u112 112),Z1273,Z1273⟩,⟨(R u106 Z2271 106),(R Z5860 u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3258 127),Z6584,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4356 u112 112),(R Z7557 u88 88),(R u15 Z622 15)⟩,⟨Z1438,(R (R Z5070 u20 20) u120 120),Z1438,Z1438⟩,⟨(R u113 Z2525 113),(R Z6062 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z6911 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7090 u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4688,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5310 u20 20) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2884 u40 40),Z6250,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3978 u72 72),(R Z7243 u82 82),(R u102 Z282 102)⟩,⟨(R u22 Z1083 22),(R (R Z4810 u72 72) u120 120),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2112 106),Z5645,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3152 127),Z6436,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4158 u103 103),(R Z7449 u98 98),(R u79 Z543 79)⟩,⟨Z1305,Z4960,Z1305,Z1305⟩,⟨Z2314,Z5918,Z2314,Z2314⟩,⟨(R u127 Z3291 127),(R Z6714 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z676,(R Z4404 u90 90),Z7600,Z676⟩,⟨Z1479,Z5137,Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R Z6102 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,(R Z6943 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z113,Z3765,(R Z7135 u98 98),Z113⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4716 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5486 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u122 Z2992 122),(R Z6295 u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z364,(R (R Z4020 u72 72) u103 103),(R Z7283 u82 82),Z364⟩,⟨Z1141,(R Z4837 u72 72),Z1141,Z1141⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z5728 u103 103) u112 112),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R Z3202 u58 58),Z6488,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z580,(R Z4208 u20 20),(R Z7497 u88 88),Z580⟩,⟨Z1370,(R Z4988 u120 120),Z1370,Z1370⟩,⟨(R (R Z2374 u38 38) u42 42),Z5984,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3355,(R Z6762 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z703,Z4448,Z7678,Z703⟩,⟨Z1507,(R Z5189 u112 112),Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6135,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3831,(R (R Z7192 u82 82) u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨Z960,(R (R Z4743 u72 72) u103 103),Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z5530 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3050 127),Z6344,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4056 u20 20),(R Z7318 u88 88),(R u65 Z434 65)⟩,⟨Z1190,(R (R Z4891 u72 72) u120 120),Z1190,Z1190⟩,⟨Z2230,(R (R Z5824 u103 103) u112 112),Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R Z6540 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z603,(R Z4248 u20 20),(R Z7518 u88 88),Z603⟩,⟨Z1400,Z5046,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z6843 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z722,(R Z4502 u120 120),Z7725,Z722⟩,⟨Z1536,(R (R Z5234 u20 20) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2727 113),(R Z6183 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,Z7022,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7038 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4512,(R Z7754 u98 98),(R u15 Z730 15)⟩,⟨(R Z1550 u86 86),(R Z5245 u20 20),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2739 113),(R Z6190 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z181,Z3858,(R Z7200 u82 82),Z181⟩,⟨Z969,(R Z4749 u72 72),Z969,Z969⟩,⟨(R u102 Z1906 102),(R (R Z5538 u90 90) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3062 127),(R Z6357 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R Z7357 u98 98),(R u65 Z447 65)⟩,⟨(R u22 Z1198 22),(R Z4896 u72 72),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2240,(R (R Z5833 u103 103) u112 112),Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R Z6551 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z609,Z4318,(R (R (R Z7528 u88 88) u98 98) u116 116),Z609⟩,⟨Z1410,(R (R Z5051 u112 112) u120 120),Z1410,Z1410⟩,⟨(R Z2478 u40 40),Z6042,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3451,Z6892,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z7073,(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R (R Z4636 u103 103) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1630,(R (R Z5299 u20 20) u112 112),Z1630,Z1630⟩,⟨(R u63 Z2826 63),(R Z6220 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R Z7222 u82 82),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R (R Z4778 u20 20) u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R (R Z5583 u90 90) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 Z3110 122),(R Z6396 u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z496,Z4120,Z7425,Z496⟩,⟨(R Z1285 u90 90),(R Z4925 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z5867 u120 120),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R u127 Z3263 127),Z6623,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4363,Z7567,(R u79 Z645 79)⟩,⟨(R Z1443 u90 90),(R Z5104 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2530 113),Z6078,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z6917,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z7098,(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4701,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5427 u90 90) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2930 49),Z6264,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3992 u72 72),(R (R Z7251 u82 82) u98 98),(R u15 Z309 15)⟩,⟨(R u22 Z1088 22),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2121,Z5658,Z2121,Z2121⟩,⟨(R u127 Z3164 127),Z6452,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4176 u112 112),Z7477,(R u79 Z555 79)⟩,⟨(R Z1314 u58 58),(R Z4967 u90 90),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2344,Z5959,Z2344,Z2344⟩,⟨Z3318,Z6729,Z3318,Z3318⟩⟩,⟨⟨Z688,(R (R Z4412 u90 90) u120 120),Z7623,Z688⟩,⟨Z1495,(R Z5171 u103 103),Z1495,Z1495⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6110,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3564,(R (R Z6949 u88 88) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7170 u116 116),(R u65 Z126 65)⟩,⟨(R Z888 u20 20),(R Z4726 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1811,(R Z5504 u112 112),Z1811,Z1811⟩,⟨(R u122 (R u106 Z3005 106) 122),Z6304,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4034 u72 72) u112 112),(R (R Z7290 u82 82) u116 116),(R Z376 u40 40)⟩,⟨Z1168,(R (R Z4851 u72 72) u103 103),Z1168,Z1168⟩,⟨Z2197,Z5741,Z2197,Z2197⟩,⟨(R u122 Z3214 122),Z6504,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z586,(R Z4230 u20 20),(R Z7503 u88 88),Z586⟩,⟨Z1381,(R Z5008 u112 112),Z1381,Z1381⟩,⟨(R u102 Z2383 102),Z5995,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3393,Z6791,Z3393,Z3393⟩⟩,⟨⟨Z709,(R Z4460 u120 120),(R Z7692 u98 98),Z709⟩,⟨Z1512,(R (R Z5219 u20 20) u120 120),Z1512,Z1512⟩,⟨(R Z2668 u36 36),(R Z6159 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3613,Z6986,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R Z7045 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z736 15),Z4532,(R (R Z7766 u98 98) u116 116),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5256 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R (R Z6196 u82 82) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u72 72),Z3864,(R (R (R Z7205 u82 82) u88 88) u98 98),(R Z188 u72 72)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4755 u72 72),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5562 u90 90) u103 103) u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3079,(R (R Z6364 u88 88) u98 98),Z3079,Z3079⟩⟩,⟨⟨Z455,Z4078,(R (R Z7401 u88 88) u98 98),Z455⟩,⟨Z1236,(R (R Z4900 u72 72) u112 112),Z1236,Z1236⟩,⟨Z2249,(R Z5853 u112 112),Z2249,Z2249⟩,⟨(R u127 Z3251 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z613,Z4328,(R Z7534 u88 88),Z613⟩,⟨Z1425,(R Z5055 u120 120),Z1425,Z1425⟩,⟨(R u49 Z2511 49),Z6050,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,(R Z6902 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R Z7082 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),(R Z4646 u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1648,(R (R Z5303 u20 20) u112 112),Z1648,Z1648⟩,⟨Z2860,(R Z6226 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R Z7232 u82 82),(R u65 Z239 65)⟩,⟨Z1075,(R (R Z4782 u20 20) u72 72),Z1075,Z1075⟩,⟨Z2096,(R Z5605 u120 120),Z2096,Z2096⟩,⟨Z3124,(R Z6410 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z506 u90 90),(R Z4134 u90 90),Z7432,(R Z506 u90 90)⟩,⟨Z1291,(R Z4932 u20 20),Z1291,Z1291⟩,⟨Z2295,(R Z5871 u112 112),Z2295,Z2295⟩,⟨(R u63 Z3268 63),Z6667,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4372 u90 90),Z7574,(R u79 Z656 79)⟩,⟨Z1452,(R (R Z5112 u90 90) u120 120),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6083,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R Z6932 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,Z7116,(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4706,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5440 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6280,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4002 u72 72),(R (R Z7255 u82 82) u98 98),(R u15 Z320 15)⟩,⟨(R u22 Z1092 22),(R Z4826 u72 72),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u106 Z2166 106),Z5696,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3185,Z6464,Z3185,Z3185⟩⟩,⟨⟨Z565,Z4186,(R Z7489 u88 88),Z565⟩,⟨Z1356,(R Z4974 u90 90),Z1356,Z1356⟩,⟨Z2351,(R Z5964 u82 82),Z2351,Z2351⟩,⟨Z3325,(R (R Z6750 u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z692,(R Z4416 u90 90),(R Z7640 u116 116),Z692⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6123,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z6955 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7177 u82 82),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),(R Z4733 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1853 100),(R Z5509 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z3024 63),Z6314,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4042 u72 72),Z7305,Z406⟩,⟨(R Z1177 u88 88),(R (R Z4856 u72 72) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,(R (R Z5747 u112 112) u120 120),Z2204,Z2204⟩,⟨(R u122 Z3221 122),Z6520,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z593,(R (R Z4237 u20 20) u112 112),(R Z7508 u88 88),Z593⟩,⟨Z1390,(R Z5030 u103 103),Z1390,Z1390⟩,⟨(R u106 Z2393 106),Z6012,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3399,(R (R Z6796 u88 88) u98 98),Z3399,Z3399⟩⟩,⟨⟨Z714,Z4468,Z7703,Z714⟩,⟨Z1516,(R (R Z5224 u20 20) u90 90),Z1516,Z1516⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6170 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3617,Z6990,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7050 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4542 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5265 u20 20) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u22 Z2768 22),(R Z6204 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R (R Z7210 u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z4765 u72 72) u120 120),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5573 u90 90) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3094 u58 58),(R Z6379 u88 88),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z481 u42 42),Z4100,(R Z7407 u88 88),(R Z481 u42 42)⟩,⟨Z1259,(R Z4904 u20 20),Z1259,Z1259⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5857 u112 112) u120 120),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3255 127),(R Z6564 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z617,Z4350,(R Z7544 u88 88),Z617⟩,⟨Z1429,(R (R Z5065 u20 20) u103 103),Z1429,Z1429⟩,⟨(R u49 Z2517 49),Z6056,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3464,(R Z6906 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z7086 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4682 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z5307 u20 20) u112 112) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2877,Z6242,Z2877,Z2877⟩⟩,⟨⟨(R u22 Z259 22),(R Z3958 u112 112),(R (R Z7238 u82 82) u98 98),(R u22 Z259 22)⟩,⟨(R u22 Z1080 22),(R Z4801 u72 72),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2108 u42 42),(R (R Z5629 u103 103) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3136 63),Z6428,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4144,(R Z7444 u98 98),(R u15 Z524 15)⟩,⟨Z1299,(R Z4936 u20 20),Z1299,Z1299⟩,⟨Z2304,Z5894,Z2304,Z2304⟩,⟨(R u63 Z3272 63),Z6695,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4392 u90 90) u103 103),(R Z7588 u98 98),(R u79 Z660 79)⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨(R u113 Z2540 113),(R Z6092 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,Z6937,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R Z7129 u98 98),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4711 u112 112) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R Z5461 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2955 113),Z6286,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,(R Z4007 u72 72),(R Z7267 u82 82),Z354⟩,⟨(R u22 Z1096 22),(R (R Z4834 u72 72) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2175 106),(R Z5703 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3199 u58 58),Z6476,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z576,(R (R Z4200 u20 20) u90 90),(R Z7493 u88 88),Z576⟩,⟨Z1364,(R Z4978 u90 90),Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5976 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3347,(R Z6759 u82 82),Z3347,Z3347⟩⟩,⟨⟨Z696,Z4426,Z7662,Z696⟩,⟨Z1504,Z5186,Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z6130 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3581,Z6969,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R Z7189 u82 82),Z152⟩,⟨Z951,(R Z4738 u72 72),Z951,Z951⟩,⟨Z1885,(R Z5520 u90 90),Z1885,Z1885⟩,⟨Z3042,Z6332,Z3042,Z3042⟩⟩,⟨⟨(R u1 Z415 1),Z4050,(R Z7311 u88 88),(R u1 Z415 1)⟩,⟨(R u22 Z1184 22),(R (R Z4881 u72 72) u103 103),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2214,(R Z5751 u120 120),Z2214,Z2214⟩,⟨(R u63 Z3233 63),(R Z6535 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z600,(R (R Z4242 u20 20) u120 120),(R Z7513 u88 88),Z600⟩,⟨Z1395,(R Z5035 u103 103),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6030,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z6826 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z719,Z4492,Z7718,Z719⟩,⟨(R u22 Z1520 22),(R (R (R Z5231 u20 20) u90 90) u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2707 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z6999 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7066,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4550,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1617,(R (R (R Z5289 u20 20) u103 103) u120 120),Z1617,Z1617⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6214 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R Z7215 u82 82),(R u1 Z213 1)⟩,⟨Z1049,(R (R (R Z4770 u20 20) u72 72) u90 90),Z1049,Z1049⟩,⟨Z1989,(R (R Z5577 u90 90) u112 112),Z1989,Z1989⟩,⟨(R u122 Z3100 122),(R (R Z6390 u88 88) u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4112 u120 120),Z7412,(R Z485 u42 42)⟩,⟨Z1274,(R Z4918 u120 120),Z1274,Z1274⟩,⟨(R u106 Z2272 106),Z5862,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3259 127),Z6588,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4358 u120 120),(R (R Z7558 u88 88) u116 116),(R u15 Z630 15)⟩,⟨Z1439,(R Z5071 u20 20),Z1439,Z1439⟩,⟨(R u113 Z2526 113),(R Z6063 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z6912 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,(R Z7091 u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5311 u20 20) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2912,Z6252,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z291 102),(R Z3980 u72 72),(R Z7244 u82 82),(R u102 Z291 102)⟩,⟨(R u22 Z1084 22),(R Z4811 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u106 Z2113 106),(R (R Z5647 u112 112) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3153 127),(R Z6439 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4160 u103 103),(R Z7451 u98 98),(R u79 Z544 79)⟩,⟨Z1309,(R Z4962 u112 112),Z1309,Z1309⟩,⟨Z2318,Z5922,Z2318,Z2318⟩,⟨(R u127 Z3294 127),Z6716,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z678,(R (R Z4406 u90 90) u112 112),(R Z7602 u116 116),Z678⟩,⟨Z1480,Z5146,Z1480,Z1480⟩,⟨(R u49 Z2545 49),(R Z6104 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3555,Z6944,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,Z7140,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4718 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5495 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u122 (R u106 Z2994 106) 122),(R Z6296 u88 88),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩⟩,⟨⟨Z365,(R Z4026 u72 72),(R (R Z7284 u82 82) u116 116),Z365⟩,⟨Z1142,(R (R Z4845 u72 72) u112 112),Z1142,Z1142⟩,⟨Z2189,(R (R Z5729 u103 103) u120 120),Z2189,Z2189⟩,⟨(R Z3203 u58 58),(R Z6494 u98 98),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z581,(R Z4210 u20 20),(R (R Z7498 u88 88) u116 116),Z581⟩,⟨Z1371,Z4989,Z1371,Z1371⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5986,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3357,Z6777,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4452,Z7680,Z705⟩,⟨(R u22 Z1508 22),(R Z5190 u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2635 113),Z6136,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R Z6979 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3832,(R Z7193 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨Z961,(R Z4745 u72 72),Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z5531 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3051 127),(R Z6349 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4062,Z7327,(R u65 Z437 65)⟩,⟨Z1191,(R Z4892 u72 72),Z1191,Z1191⟩,⟨Z2235,(R Z5826 u103 103),Z2235,Z2235⟩,⟨(R u63 Z3240 63),(R Z6546 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z604,(R Z4250 u20 20),(R (R Z7519 u88 88) u116 116),Z604⟩,⟨Z1401,(R Z5047 u112 112),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,(R Z6881 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z723,(R Z4504 u120 120),Z7728,Z723⟩,⟨Z1542,(R Z5236 u20 20),Z1542,Z1542⟩,⟨(R u113 Z2731 113),(R Z6184 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,Z7025,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7039 u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R Z4522 u103 103),(R Z7759 u98 98),(R u15 Z731 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5246 u20 20),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2743 113),(R Z6191 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3860,(R (R Z7202 u82 82) u88 88),(R u100 Z182 100)⟩,⟨Z1004,(R Z4750 u72 72),Z1004,Z1004⟩,⟨(R Z1923 u103 103),(R (R Z5539 u90 90) u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3063 127),(R Z6358 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4072,(R Z7398 u88 88),(R u65 Z449 65)⟩,⟨Z1202,(R Z4897 u72 72),Z1202,Z1202⟩,⟨Z2241,(R (R Z5834 u103 103) u112 112),Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R Z6552 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z610,Z4320,(R (R Z7529 u88 88) u98 98),Z610⟩,⟨Z1413,(R Z5052 u112 112),Z1413,Z1413⟩,⟨(R Z2479 u40 40),Z6044,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3452,Z6895,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,Z7074,(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R (R Z4638 u103 103) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1631,(R (R Z5300 u20 20) u120 120),Z1631,Z1631⟩,⟨(R u127 Z2847 127),(R (R Z6222 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R Z7227 u82 82),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R (R Z4779 u20 20) u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z5584 u90 90) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3113 122),Z6404,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4124 u20 20),Z7428,(R u106 Z498 106)⟩,⟨(R Z1286 u90 90),(R Z4926 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 (R u100 Z2283 100) 106),Z5868,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨(R u63 Z3265 63),Z6655,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4364,Z7569,(R u79 Z646 79)⟩,⟨(R Z1444 u90 90),(R Z5109 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2531 113),Z6079,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z6918 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,Z7101,(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z4702,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5428 u90 90) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2932 49),Z6272,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3996 u72 72) u90 90),(R (R Z7252 u82 82) u98 98),(R u15 Z315 15)⟩,⟨(R u22 Z1089 22),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2122,Z5662,Z2122,Z2122⟩,⟨(R u127 Z3166 127),(R Z6456 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4178 u120 120),(R Z7480 u116 116),(R u79 Z556 79)⟩,⟨Z1341,(R Z4968 u90 90),Z1341,Z1341⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3320,(R Z6734 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z4413 u90 90),(R Z7624 u116 116),Z689⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨Z2594,(R Z6116 u88 88),Z2594,Z2594⟩,⟨Z3566,(R Z6951 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7173 u82 82),(R u65 Z127 65)⟩,⟨Z917,(R Z4728 u120 120),Z917,Z917⟩,⟨(R Z1817 u103 103),(R Z5506 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u122 (R u106 Z3008 106) 122),Z6306,(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4036 u72 72) u112 112),(R Z7293 u88 88),(R Z377 u40 40)⟩,⟨Z1171,(R Z4853 u72 72),Z1171,Z1171⟩,⟨Z2198,Z5742,Z2198,Z2198⟩,⟨(R u122 Z3216 122),Z6512,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z588,(R Z4232 u20 20),(R Z7504 u88 88),Z588⟩,⟨Z1382,(R Z5009 u120 120),Z1382,Z1382⟩,⟨Z2384,Z5996,Z2384,Z2384⟩,⟨Z3394,(R Z6793 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z711,Z4462,(R Z7695 u98 98),Z711⟩,⟨Z1513,(R Z5220 u20 20),Z1513,Z1513⟩,⟨(R Z2669 u20 20),Z6162,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3614,Z6987,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7047 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),Z4536,Z7782,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5262 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R Z6198 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3866,(R (R Z7206 u82 82) u88 88),Z194⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4757 u72 72),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u102 Z1959 102),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3088,(R Z6367 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z459,Z4080,(R Z7402 u88 88),Z459⟩,⟨Z1239,(R (R Z4901 u72 72) u120 120),Z1239,Z1239⟩,⟨Z2252,(R Z5854 u120 120),Z2252,Z2252⟩,⟨(R u127 Z3252 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z614,(R Z4338 u103 103),(R Z7535 u88 88),Z614⟩,⟨Z1426,Z5056,Z1426,Z1426⟩,⟨(R u49 Z2514 49),Z6051,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,(R (R Z6903 u82 82) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7083 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R Z4648 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),(R (R Z5304 u20 20) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2866,(R Z6228 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z244,(R Z3907 u20 20),(R Z7233 u82 82),Z244⟩,⟨(R u22 Z1077 22),(R (R Z4783 u20 20) u72 72),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2104 u42 42),Z5606,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3126 63),(R Z6411 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R Z4136 u90 90),(R Z7434 u98 98),Z512⟩,⟨Z1293,(R (R Z4933 u20 20) u112 112),Z1293,Z1293⟩,⟨Z2300,(R Z5872 u120 120),Z2300,Z2300⟩,⟨(R u63 Z3269 63),Z6668,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4374 u90 90),Z7576,(R u79 Z657 79)⟩,⟨Z1466,(R Z5113 u90 90),Z1466,Z1466⟩,⟨(R u113 Z2536 113),Z6084,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,Z6934,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,Z7119,(R u1 Z90 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z4708,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5441,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6282 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4004 u72 72),(R Z7257 u82 82),(R u79 Z340 79)⟩,⟨(R u22 Z1093 22),(R Z4827 u72 72),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u122 (R u106 Z2168 106) 122),Z5700,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨Z3191,Z6472,Z3191,Z3191⟩⟩,⟨⟨Z567,Z4188,(R Z7490 u88 88),Z567⟩,⟨Z1357,(R (R Z4975 u90 90) u112 112),Z1357,Z1357⟩,⟨Z2352,Z5968,Z2352,Z2352⟩,⟨Z3326,(R Z6752 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z693,(R Z4418 u90 90),Z7641,Z693⟩,⟨Z1501,Z5182,Z1501,Z1501⟩,⟨(R u49 Z2598 49),Z6124,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3577,(R (R Z6956 u88 88) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R Z7183 u82 82),Z139⟩,⟨Z948,(R (R Z4734 u20 20) u72 72),Z948,Z948⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5510 u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z3025 63),Z6316,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4044 u72 72),(R Z7307 u88 88),(R u1 Z408 1)⟩,⟨(R Z1179 u88 88),(R Z4857 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2205,(R Z5748 u112 112),Z2205,Z2205⟩,⟨(R u122 Z3222 122),(R Z6522 u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z594,(R (R Z4238 u20 20) u112 112),(R (R Z7509 u88 88) u116 116),Z594⟩,⟨Z1392,(R (R Z5032 u103 103) u112 112),Z1392,Z1392⟩,⟨(R u102 Z2394 102),(R Z6019 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3412,(R Z6801 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z716,Z4470,Z7706,Z716⟩,⟨(R u22 Z1517 22),(R (R (R Z5227 u20 20) u90 90) u103 103),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6172 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3618,(R Z6992 u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z7051 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4544 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5266 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),(R Z6210 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R (R Z7211 u82 82) u88 88),(R u1 Z201 1)⟩,⟨(R u22 Z1025 22),(R Z4766 u72 72),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5574 u90 90) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z3095 u58 58),(R Z6380 u88 88),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z482 u42 42),Z4104,(R (R Z7408 u88 88) u116 116),(R Z482 u42 42)⟩,⟨Z1260,(R Z4907 u90 90),Z1260,Z1260⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5858 u112 112),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3256 127),Z6572,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4352,(R Z7552 u88 88),Z618⟩,⟨Z1430,(R Z5068 u20 20),Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z6058,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z6907 u82 82) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R Z7087 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R Z4684 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R (R Z5308 u20 20) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2880 u40 40),Z6244,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u22 Z261 22),(R Z3974 u72 72),(R Z7239 u82 82),(R u22 Z261 22)⟩,⟨(R u22 Z1081 22),(R Z4802 u72 72),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2109,(R Z5640 u120 120),Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z6431,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4146,(R Z7447 u98 98),(R u15 Z531 15)⟩,⟨Z1300,(R Z4952 u90 90),Z1300,Z1300⟩,⟨Z2305,(R Z5898 u88 88),Z2305,Z2305⟩,⟨(R u63 Z3273 63),Z6696,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,(R Z4400 u90 90),(R Z7591 u98 98),Z669⟩,⟨Z1471,Z5133,Z1471,Z1471⟩,⟨Z2541,Z6094,Z2541,Z2541⟩,⟨Z3550,Z6940,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7132 u98 98),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4712 u112 112) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),Z5462,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2956 113),Z6288,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z356,(R Z4008 u72 72),(R Z7278 u82 82),Z356⟩,⟨Z1129,(R (R Z4835 u72 72) u120 120),Z1129,Z1129⟩,⟨(R u122 (R u106 Z2178 106) 122),(R Z5704 u112 112),(R u122 (R u106 Z2178 106) 122),(R u122 (R u106 Z2178 106) 122)⟩,⟨(R Z3200 u58 58),Z6480,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z578,(R Z4204 u20 20),(R Z7495 u88 88),Z578⟩,⟨Z1366,Z4980,Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),Z5979,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3351,(R Z6760 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z697,Z4428,Z7673,Z697⟩,⟨(R u22 Z1505 22),(R (R Z5187 u112 112) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2632 113),(R Z6131 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3582,Z6971,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3829,(R Z7190 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨Z952,(R Z4739 u72 72),Z952,Z952⟩,⟨Z1886,(R Z5521 u90 90),Z1886,Z1886⟩,⟨(R u127 Z3045 127),Z6336,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4052,(R Z7314 u88 88),(R u1 Z423 1)⟩,⟨(R u22 Z1185 22),(R (R Z4882 u72 72) u103 103),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2225,Z5752,Z2225,Z2225⟩,⟨(R u63 Z3235 63),(R Z6536 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z601,(R (R Z4244 u20 20) u120 120),(R Z7514 u88 88),Z601⟩,⟨Z1397,Z5042,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6031,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,Z6827,Z3432,Z3432⟩⟩,⟨⟨Z720,(R Z4498 u112 112),Z7721,Z720⟩,⟨Z1529,(R (R (R Z5232 u20 20) u90 90) u120 120),Z1529,Z1529⟩,⟨(R u49 Z2717 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3633,Z7007,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7068 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4552,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1627,(R (R Z5290 u20 20) u103 103),Z1627,Z1627⟩,⟨Z2806,(R Z6215 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7216 u82 82),(R u65 Z221 65)⟩,⟨Z1063,(R (R Z4771 u20 20) u72 72),Z1063,Z1063⟩,⟨Z1990,(R Z5579 u90 90),Z1990,Z1990⟩,⟨(R u122 Z3101 122),(R (R Z6392 u88 88) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z486,Z4114,Z7417,Z486⟩,⟨Z1280,Z4920,Z1280,Z1280⟩,⟨(R u100 Z2276 100),(R (R Z5863 u112 112) u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3260 127),Z6596,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4360 u120 120),(R Z7559 u88 88),(R u15 Z631 15)⟩,⟨Z1440,(R Z5072 u20 20),Z1440,Z1440⟩,⟨(R u113 Z2527 113),(R Z6064 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,(R Z6913 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R (R Z7092 u88 88) u116 116),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R Z4696 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5312 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2926 49),(R Z6254 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z3982 u20 20) u72 72),(R (R Z7245 u82 82) u116 116),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1085 22),(R Z4812 u72 72),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2115 106),(R Z5648 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3154 127),Z6442,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4168,Z7456,(R u79 Z545 79)⟩,⟨(R Z1310 u58 58),(R Z4963 u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2338,Z5938,Z2338,Z2338⟩,⟨(R u127 Z3297 127),(R Z6717 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z680,(R (R Z4408 u90 90) u112 112),Z7607,Z680⟩,⟨Z1481,Z5147,Z1481,Z1481⟩,⟨(R u49 Z2547 49),Z6106,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3560,(R Z6946 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R Z7164 u116 116),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4720 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨(R u122 (R u106 Z2997 106) 122),Z6298,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩⟩,⟨⟨Z370,(R Z4028 u72 72),(R Z7285 u82 82),Z370⟩,⟨Z1153,(R (R Z4846 u72 72) u120 120),Z1153,Z1153⟩,⟨Z2191,(R Z5730 u103 103),Z2191,Z2191⟩,⟨(R u122 Z3208 122),(R Z6496 u98 98),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z583,(R Z4212 u20 20),(R Z7499 u88 88),Z583⟩,⟨Z1375,Z4997,Z1375,Z1375⟩,⟨(R u106 Z2380 106),Z5988,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3359,(R Z6779 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z706,(R Z4454 u112 112),(R Z7685 u116 116),Z706⟩,⟨(R u22 Z1509 22),(R Z5191 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,Z6980,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z175,Z3854,(R Z7196 u82 82),Z175⟩,⟨Z964,(R Z4746 u72 72),Z964,Z964⟩,⟨(R Z1896 u38 38),(R (R Z5534 u90 90) u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3056 127),(R Z6352 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4064,Z7332,(R u65 Z440 65)⟩,⟨Z1192,(R Z4893 u72 72),Z1192,Z1192⟩,⟨Z2236,(R (R Z5828 u103 103) u112 112),Z2236,Z2236⟩,⟨(R u63 Z3241 63),(R Z6547 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z605,(R Z4252 u20 20),(R Z7520 u88 88),Z605⟩,⟨Z1404,(R Z5048 u120 120),Z1404,Z1404⟩,⟨Z2467,(R Z6036 u82 82),Z2467,Z2467⟩,⟨Z3437,(R Z6884 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z726 15),Z4506,(R Z7730 u116 116),(R u15 Z726 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5241 u20 20),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2732 113),(R Z6186 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,Z7027,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7042 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R Z4524 u103 103),(R (R Z7760 u98 98) u116 116),(R u15 Z732 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5254 u20 20) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2744 113),(R Z6192 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3861,(R (R Z7203 u82 82) u88 88),(R u100 Z183 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4751 u20 20) u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5540 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3068,(R Z6360 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4074,(R Z7399 u88 88),(R u65 Z450 65)⟩,⟨(R Z1207 u20 20),(R (R (R Z4898 u72 72) u112 112) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,(R (R Z5835 u103 103) u120 120),Z2242,Z2242⟩,⟨(R u127 Z3249 127),(R Z6554 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z611,Z4322,(R Z7531 u88 88),Z611⟩,⟨(R Z1416 u20 20),(R Z5053 u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2509 49),(R Z6046 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z7076,(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R (R Z4640 u103 103) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1644,(R Z5301 u20 20),Z1644,Z1644⟩,⟨(R u127 Z2850 127),(R (R Z6223 u82 82) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R (R Z7228 u82 82) u98 98),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4780 u20 20) u72 72) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R (R Z5585 u90 90) u120 120),Z2083,Z2083⟩,⟨Z3116,Z6406,Z3116,Z3116⟩⟩,⟨⟨(R u106 Z500 106),Z4130,Z7429,(R u106 Z500 106)⟩,⟨Z1289,(R (R Z4929 u20 20) u103 103),Z1289,Z1289⟩,⟨(R u106 Z2284 106),(R (R Z5869 u112 112) u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3266 63),Z6656,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4366,Z7572,(R u79 Z647 79)⟩,⟨(R Z1446 u90 90),(R Z5110 u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,Z6921,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3746,Z7102,(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z785 79),Z4703,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5429 u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6275,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3998 u72 72),(R (R Z7253 u82 82) u98 98),(R u15 Z317 15)⟩,⟨(R u22 Z1090 22),(R (R Z4824 u72 72) u90 90),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2135,(R (R Z5683 u103 103) u112 112),Z2135,Z2135⟩,⟨Z3175,Z6460,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R Z4180 u120 120),Z7481,(R u79 Z557 79)⟩,⟨Z1343,(R (R Z4971 u90 90) u103 103),Z1343,Z1343⟩,⟨Z2347,(R Z5962 u82 82),Z2347,Z2347⟩,⟨Z3321,Z6746,Z3321,Z3321⟩⟩,⟨⟨Z690,(R Z4414 u90 90),Z7625,Z690⟩,⟨Z1497,(R Z5179 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2595 49),Z6118,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3572,(R Z6953 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R (R Z7174 u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),Z4730,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5507 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6310 u98 98),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4038 u72 72) u120 120),Z7296,(R Z378 u40 40)⟩,⟨Z1174,(R Z4854 u72 72),Z1174,Z1174⟩,⟨Z2199,(R Z5744 u120 120),Z2199,Z2199⟩,⟨Z3218,Z6516,Z3218,Z3218⟩⟩,⟨⟨Z590,(R Z4234 u20 20),(R Z7506 u88 88),Z590⟩,⟨Z1388,Z5010,Z1388,Z1388⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6007,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3395,(R Z6794 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z712,Z4464,Z7697,Z712⟩,⟨(R u22 Z1514 22),(R (R Z5222 u20 20) u90 90),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6163,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3615,Z6988,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7048 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z739 15),(R Z4538 u112 112),(R Z7834 u116 116),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5263 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u22 Z2757 22),(R Z6200 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R (R Z7207 u82 82) u88 88),(R u1 Z195 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4763 u72 72),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1960 102),(R (R Z5564 u90 90) u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3091,(R Z6368 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z471,(R Z4092 u103 103),(R Z7403 u88 88),Z471⟩,⟨Z1242,(R (R Z4902 u72 72) u120 120),Z1242,Z1242⟩,⟨Z2261,Z5855,Z2261,Z2261⟩,⟨(R u127 Z3253 127),(R Z6562 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z615,(R Z4340 u103 103),(R Z7537 u88 88),Z615⟩,⟨Z1427,(R (R Z5059 u20 20) u90 90),Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,(R Z6904 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7084 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R Z5305 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2870,Z6236,Z2870,Z2870⟩⟩,⟨⟨Z247,(R Z3918 u90 90),(R (R Z7235 u82 82) u116 116),Z247⟩,⟨(R u22 Z1078 22),(R (R Z4799 u72 72) u90 90),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2105 u42 42),Z5607,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6412 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4140,Z7440,(R u15 Z518 15)⟩,⟨Z1294,(R (R Z4934 u20 20) u120 120),Z1294,Z1294⟩,⟨Z2302,(R Z5886 u82 82),Z2302,Z2302⟩,⟨(R u63 Z3270 63),(R Z6679 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4378 u90 90),Z7583,(R u79 Z658 79)⟩,⟨Z1468,(R Z5114 u90 90),Z1468,Z1468⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,Z6935,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,Z7123,(R u1 Z91 1)⟩,⟨Z811,(R (R Z4709 u112 112) u120 120),Z811,Z811⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5451 u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2952 113),(R Z6283 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4005 u72 72),(R Z7260 u82 82),(R u79 Z343 79)⟩,⟨(R u22 Z1094 22),(R (R Z4830 u72 72) u103 103),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u122 (R u106 Z2172 106) 122),Z5701,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨Z3197,Z6474,Z3197,Z3197⟩⟩,⟨⟨Z569,(R Z4194 u20 20),(R (R Z7491 u88 88) u98 98),Z569⟩,⟨Z1361,(R (R Z4976 u90 90) u120 120),Z1361,Z1361⟩,⟨Z2358,Z5970,Z2358,Z2358⟩,⟨Z3327,(R Z6753 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z694,(R Z4420 u90 90),(R Z7647 u98 98),Z694⟩,⟨(R u22 Z1502 22),(R Z5184 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2608 49),Z6126,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3578,(R Z6957 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R Z7186 u82 82),Z141⟩,⟨Z949,(R Z4736 u72 72),Z949,Z949⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R Z5518 u90 90) u120 120),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u63 Z3036 63),Z6320,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4046 u72 72),(R Z7308 u88 88),(R u1 Z411 1)⟩,⟨(R Z1180 u88 88),(R Z4858 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2209,(R Z5749 u112 112),Z2209,Z2209⟩,⟨Z3223,Z6526,Z3223,Z3223⟩⟩,⟨⟨Z595,(R (R Z4239 u20 20) u112 112),(R Z7510 u88 88),Z595⟩,⟨Z1393,(R (R Z5033 u103 103) u120 120),Z1393,Z1393⟩,⟨Z2401,Z6022,Z2401,Z2401⟩,⟨Z3417,(R Z6804 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z717,Z4472,Z7707,Z717⟩,⟨(R u22 Z1518 22),(R (R Z5229 u20 20) u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2700,(R Z6174 u82 82),Z2700,Z2700⟩,⟨Z3619,(R Z6995 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7054 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4546,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5267 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2787 102),(R Z6211 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z206 1)⟩,⟨(R u22 Z1026 22),(R Z4767 u72 72),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u102 Z1970 102),(R Z5575 u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3096,(R Z6384 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R Z483 u42 42),(R Z4108 u112 112),(R Z7409 u88 88),(R Z483 u42 42)⟩,⟨Z1261,Z4916,Z1261,Z1261⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z5859 u112 112),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R u127 Z3257 127),Z6580,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4354 u112 112),(R Z7555 u88 88),(R u15 Z621 15)⟩,⟨Z1437,(R (R Z5069 u20 20) u112 112),Z1437,Z1437⟩,⟨(R u49 Z2524 49),Z6060,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z6908 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R Z7089 u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),Z4686,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,(R (R Z5309 u20 20) u112 112),Z1659,Z1659⟩,⟨(R Z2883 u40 40),Z6248,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3976 u72 72),(R Z7240 u82 82),(R Z269 u38 38)⟩,⟨(R u22 Z1082 22),(R (R Z4809 u72 72) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2110 106),Z5641,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3151 127),Z6432,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4148,(R Z7448 u98 98),(R u79 Z539 79)⟩,⟨Z1302,Z4955,Z1302,Z1302⟩,⟨Z2313,Z5906,Z2313,Z2313⟩,⟨(R u63 Z3274 63),(R Z6704 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R Z4402 u90 90),(R Z7592 u98 98),Z671⟩,⟨Z1478,Z5136,Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3551,Z6941,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7133 u98 98),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4714 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z5463,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),(R Z6294 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z359,(R (R Z4018 u72 72) u103 103),(R Z7281 u82 82),Z359⟩,⟨Z1130,(R Z4836 u72 72),Z1130,Z1130⟩,⟨(R u122 (R u106 Z2181 106) 122),(R Z5705 u120 120),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3201,(R Z6483 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z579,(R Z4206 u20 20),(R Z7496 u88 88),Z579⟩,⟨Z1369,Z4985,Z1369,Z1369⟩,⟨(R (R Z2373 u38 38) u42 42),Z5980,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3352,(R (R Z6761 u82 82) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z702,Z4446,Z7676,Z702⟩,⟨Z1506,(R Z5188 u112 112),Z1506,Z1506⟩,⟨(R u113 Z2633 113),(R Z6132 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3830,(R Z7191 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨Z953,(R Z4740 u72 72),Z953,Z953⟩,⟨(R Z1892 u38 38),(R (R Z5528 u90 90) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3049 127),(R Z6338 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4054 u20 20),(R Z7315 u88 88),(R u1 Z426 1)⟩,⟨(R u22 Z1186 22),(R (R Z4890 u72 72) u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2229,(R Z5823 u103 103),Z2229,Z2229⟩,⟨(R u63 Z3237 63),(R Z6539 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z602,(R Z4246 u20 20),(R Z7517 u88 88),Z602⟩,⟨Z1398,(R Z5044 u120 120),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6032,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3433,Z6837,Z3433,Z3433⟩⟩,⟨⟨Z721,(R Z4500 u112 112),Z7723,Z721⟩,⟨Z1530,(R (R Z5233 u20 20) u90 90),Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R Z6182 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,Z7011,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7070,(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R Z4628 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1628,(R (R Z5291 u20 20) u103 103),Z1628,Z1628⟩,⟨(R u63 Z2814 63),(R Z6216 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R Z7218 u82 82),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4772 u20 20) u72 72),Z1064,Z1064⟩,⟨(R Z1998 u40 40),(R (R (R Z5581 u90 90) u112 112) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3107,(R Z6393 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u106 Z489 106),Z4116,Z7421,(R u106 Z489 106)⟩,⟨(R Z1282 u90 90),(R (R Z4923 u20 20) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2277 100),(R Z5864 u112 112),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3261 127),Z6607,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4361,(R Z7562 u88 88),(R u15 Z634 15)⟩,⟨(R Z1441 u90 90),(R Z5099 u120 120),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2528 113),Z6067,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R (R Z6914 u82 82) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R Z7093 u88 88),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R Z4698 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5419 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2927 49),(R Z6256 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,(R (R Z3984 u20 20) u72 72),(R Z7246 u82 82),Z300⟩,⟨(R u22 Z1086 22),(R (R Z4813 u72 72) u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2116 106),(R Z5650 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3162 127),Z6444,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4172,Z7459,(R u79 Z550 79)⟩,⟨(R Z1311 u58 58),Z4964,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2342,Z5955,Z2342,Z2342⟩,⟨(R (R Z3316 u112 112) u120 120),Z6720,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z682,(R (R Z4409 u90 90) u120 120),Z7618,Z682⟩,⟨Z1482,(R (R Z5168 u103 103) u112 112),Z1482,Z1482⟩,⟨(R u49 Z2548 49),Z6107,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3561,(R Z6947 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7165,(R u65 Z117 65)⟩,⟨(R u22 Z881 22),(R Z4722 u120 120),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u100 Z1799 100),Z5501,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u122 Z3002 122),Z6300,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z374,(R Z4030 u72 72),(R (R Z7287 u82 82) u116 116),Z374⟩,⟨Z1154,(R Z4847 u72 72),Z1154,Z1154⟩,⟨Z2192,(R Z5739 u112 112),Z2192,Z2192⟩,⟨(R u122 Z3210 122),Z6498,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z584,(R (R Z4222 u20 20) u103 103),(R Z7501 u88 88),Z584⟩,⟨Z1376,Z5000,Z1376,Z1376⟩,⟨(R u106 Z2381 106),(R Z5991 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3380,Z6789,Z3380,Z3380⟩⟩,⟨⟨Z707,(R Z4456 u112 112),(R Z7688 u98 98),Z707⟩,⟨Z1510,Z5192,Z1510,Z1510⟩,⟨(R Z2645 u116 116),Z6151,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3595,(R Z6982 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3855,(R Z7197 u82 82),(R u100 Z176 100)⟩,⟨Z966,(R (R Z4747 u72 72) u112 112),Z966,Z966⟩,⟨Z1897,(R Z5536 u90 90),Z1897,Z1897⟩,⟨(R u127 Z3057 127),(R Z6354 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4066 u90 90),Z7341,(R u65 Z441 65)⟩,⟨(R u22 Z1196 22),(R (R Z4894 u72 72) u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2237,(R Z5830 u103 103),Z2237,Z2237⟩,⟨(R u63 Z3242 63),(R Z6548 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z607,(R Z4314 u90 90),(R (R Z7526 u88 88) u98 98),Z607⟩,⟨Z1406,Z5049,Z1406,Z1406⟩,⟨(R Z2475 u40 40),Z6038,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3439,Z6886,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z727 15),Z4508,(R Z7736 u98 98),(R u15 Z727 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5243 u20 20) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2733 113),(R Z6188 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,Z7029,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35534 ok35534)
