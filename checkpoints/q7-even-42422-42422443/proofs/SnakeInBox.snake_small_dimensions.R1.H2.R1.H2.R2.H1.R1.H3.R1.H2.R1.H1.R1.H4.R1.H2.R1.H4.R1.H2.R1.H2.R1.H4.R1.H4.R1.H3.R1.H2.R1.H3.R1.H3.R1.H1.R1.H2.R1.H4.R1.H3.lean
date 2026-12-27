import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s32099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 103361072824356) (lf 57349)) (node (lf 7181131819) (lf 963849490866044944) (lf 7181131819) (lf 7181131819)) (node (lf 121509793849485) (lf 9150512907644345892928) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726093) (lf 1826920) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033385995) (lf 3309929) (lf 1098999263142838310) (lf 5033385995)) (node (lf 64325524299827) (lf 864790088797028376) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 1117012562409111636) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114357) (lf 882808885621522440) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 102265520603160) (lf 120958896275516) (lf 12013723795)) (node (lf 4094124085) (lf 6715425586424339398702) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 1099000914021089292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443613405) (lf 7305676342096147333132) (lf 16443613405) (lf 16443613405))) (node (node (lf 12684796045) (lf 900827140743299136) (lf 9002984000946279481426) (lf 12684796045)) (node (lf 118210990497927) (lf 9150512901047276126260) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1062954526829281322) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 8707628896098669903892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204359) (lf 3342667) (lf 972888576092618788) (lf 1204359)) (node (lf 7315218445) (lf 8043591143241168617488) (lf 7315218445) (lf 7315218445)) (node (lf 12322920488879339913230) (lf 8043699260418551283784) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 1062972122370768988) (lf 16040943823) (lf 16040943823))) (node (node (lf 5167489029) (lf 3277173) (lf 8707755008982864412714) (lf 5167489029)) (node (lf 134702322573461) (lf 1116992771199516696) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 1564767) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 14496235528) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645284720644) (lf 878300895061114926) (lf 115461874925636) (lf 10182981059645284720644)) (node (lf 1564859) (lf 8265006131814288850990) (lf 1564859) (lf 1564859)) (node (lf 12839366271999406669900) (lf 990873288258060308) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 909407) (lf 7453367388276404027404) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 1008913531800387648) (lf 778255) (lf 778255)) (node (lf 48933166948361) (lf 7527136373262611120182) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 891816086688284732) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 9002893894868871446548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 1098999263142838308) (lf 4630618117)) (node (lf 16040452267) (lf 8265006115321614434320) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 9150593976835685220424) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541484) (lf 1098955282677071880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 3441023) (lf 846774593460338738) (lf 5301985295)) (node (lf 1107989974220161174) (lf 927851479636181016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882073) (lf 129755190755336) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554777) (lf 134148204068872) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945346057) (lf 819754099167117364) (lf 1062957271447568452) (lf 48929945346057)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 1826852) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 120955675049996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 1080973872671359048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 8855301948771138011194) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255904018630) (lf 972885284470063172) (lf 135255904018630) (lf 135255904018630)) (node (lf 3457325) (lf 990873288862040084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3375457) (lf 945863679390810150) (lf 108861718642823)) (node (lf 63225878437907) (lf 8265105194513416765456) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972369429) (lf 9150666036628746534988) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 6979616776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 918823943845543952) (lf 9002983983354093436978) (lf 1224996691971768328)) (node (lf 94905178124558541550665754) (lf 1080977167783411736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930377) (lf 909832137485139980) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315739) (lf 891789696731217932) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 864791194952532022) (lf 118761349382226) (lf 14698111123)) (node (lf 918844288368394372) (lf 7527172400960118521908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 1564710) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 846758097832935444) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 119852807913507) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 7896107289032050409536) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 14966931530) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 990885382684229668) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 13153894436) (lf 548869)) (node (lf 129205167055019) (lf 1116971880478343184) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 1080969471202066496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 16376127604) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476770955) (lf 3244397) (lf 8117369126630537445418) (lf 11476770955)) (node (lf 33538661720085) (lf 98961684070424) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 1062952873400696840) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 109964249595928) (lf 7969939299124273365052) (lf 14161436819)) (node (lf 12953559227) (lf 7527082325669036064814) (lf 12953559227) (lf 12953559227)) (node (lf 138003407855771) (lf 1004396185324437524) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058959936815324) (lf 765688909446594572) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 846764701211852940) (lf 918841539252813888) (lf 9003002018643323879512) (lf 846764701211852940)) (node (lf 8486466157489772093634) (lf 1080962874132299828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925283) (lf 1004406082942500914) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 801722104512135188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3359055) (lf 14496235556) (lf 1335435)) (node (lf 7315365901) (lf 7084369458605781860368) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998051014) (lf 927851480038883400) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 666609712007053320) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940485) (lf 3375481) (lf 120957688315946) (lf 9731940485)) (node (lf 134702859460757) (lf 1008908577555300376) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 122605478772744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 16375513096) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 878307492130979886) (lf 129755526299716) (lf 1237015)) (node (lf 1441187619047702560) (lf 9150485876150976970798) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305051) (lf 1099000914557960212) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 8707745985290935238668) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 1116998271643877440) (lf 1319055) (lf 1319055)) (node (lf 119310502125765) (lf 7896107283534492270646) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 14966816828) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 120956211920916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 846770192460890150) (lf 10000375941)) (node (lf 1581231) (lf 900799095949033488) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 8265069198701746569292) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 9932275720) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 109964249595939) (lf 7969876243231931924530) (lf 11745222795)) (node (lf 1581239) (lf 1008916274136809496) (lf 1581239) (lf 1581239)) (node (lf 66526426865737) (lf 1004384090159480844) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018101) (lf 7231790286609372577804) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330573015638421454868) (lf 864790095440904244) (lf 120959567364166) (lf 10330573015638421454868)) (node (lf 1613893) (lf 837768492375031860) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 122610311200804) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 8117513225325939146764) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830169) (lf 112161125466188) (lf 6509830169) (lf 6509830169)) (node (lf 120410416455883) (lf 9150485882748046737466) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1004423676336767044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 9003074038853966594068) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 990900775847247910) (lf 40133852274697)) (node (lf 102816485367955) (lf 8855446040869469945872) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158341) (lf 1080977167783460942) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 118753161691144) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 981874338628845584) (lf 9003074055346641010738) (lf 1204243)) (node (lf 138001394393267) (lf 123151745450008) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354006221000) (lf 9396019212) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846332141) (lf 990868890009763852) (lf 16846332141) (lf 16846332141))) (node (node (lf 10403094669) (lf 864793393975787578) (lf 134154512400466) (lf 10403094669)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 122610311200806) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 972858889278357524) (lf 3285391) (lf 3285391))) (node (node (lf 3557072901) (lf 1008923970718318659) (lf 3557072901) (lf 3557072901)) (node (lf 59928551710733) (lf 7600977398250670227520) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 846774590507466788) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 107759119400996) (lf 548875)) (node (lf 1053937981793255562) (lf 6715425569931664982032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062962225558880396) (lf 8855401031261475225664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 990907379560972370) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3441009) (lf 8117414162626811232298) (lf 11476885643)) (node (lf 11363716799950764785700) (lf 1116991671687872536) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215052822) (lf 9150666042126304673878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 972885277557686280) (lf 7986896951) (lf 7986896951))) (node (node (lf 46730922074131) (lf 117658683621400) (lf 9003002003250161090620) (lf 46730922074131)) (node (lf 1581245) (lf 8264952088618760306734) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029675162) (lf 1004410478975811604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1126034063100707004) (lf 7969795157547918180364) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 990895282450497676) (lf 927848738507571264) (lf 1099008059235991656) (lf 990895282450497676)) (node (lf 8486466157489704943750) (lf 9150548929844295155764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 12819251250) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 7969840197942238478356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 16375513124) (lf 7158066364012550996100)) (node (lf 1351139265865924620) (lf 7084387473004291375120) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8781650092016033906830) (lf 1080973869248577608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 846753699786227720) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3506553) (lf 8707836073776157229098) (lf 1171471)) (node (lf 65424633258023) (lf 927847081589604376) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 105014769303560) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926621122665) (lf 990910671452045320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 95663149137955) (lf 945863680867319876) (lf 5838921751)) (node (lf 1581245) (lf 927837186387722286) (lf 1581245) (lf 1581245)) (node (lf 1810651) (lf 105015977410596) (lf 1810651) (lf 1810651)) (node (lf 2056431) (lf 8707754992490189996044) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 927851487487967304) (lf 1269903) (lf 1269903)) (node (lf 118760746303684) (lf 8855355989767643299894) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449944167) (lf 1004423675799896124) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 7969939277134040809492) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3391835) (lf 846774590507466790) (lf 1105927)) (node (lf 1581201) (lf 918813494458548240) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 1080976068271833164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 1062930883167813640) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 810737552788455440) (lf 120958225186866) (lf 13892968591)) (node (lf 2039989) (lf 963882476215304216) (lf 2039989) (lf 2039989)) (node (lf 53332287234073) (lf 860280996711710732) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 6107127827) (lf 963869287243235380) (lf 1062958370959196230) (lf 6107127827)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 134153237332004) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105593) (lf 9002983962463372509196) (lf 2105593) (lf 2105593))) (node (node (lf 1319057) (lf 1080976071694614604) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 927843783457488954) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044872) (lf 1098986074036666436) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424565) (lf 108856349081636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3195235) (lf 14764703782) (lf 9740205143287027277830)) (node (lf 6863008549520194945170) (lf 819750793317302296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672078421) (lf 8855446074954330406990) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724918087124272316468) (lf 972870983906312200) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 7969876248729490063420) (lf 5570207763)) (node (lf 138001260109995) (lf 1008923970718318616) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 1004421473555382284) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846266557) (lf 765688905285812236) (lf 16846266557) (lf 16846266557))) (node (node (lf 14832328845) (lf 918836589504331834) (lf 134154915053656) (lf 14832328845)) (node (lf 98530627489893313900199942) (lf 918833285667848244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 882810541734133802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1098959680723779604) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 1117015860944044099) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 8265060184905422045248) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 14497079384) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 97863514603556) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 972886377069330468) (lf 1204357)) (node (lf 2885984269) (lf 7527082309176361648144) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 990910678095855704) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3539313) (lf 882798992432857130) (lf 1155085)) (node (lf 12685058227) (lf 100061195714584) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415303) (lf 105014769737770) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 972886377069330440) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 123158389325848) (lf 7969885260326791331908) (lf 10182981044251920580612)) (node (lf 516155) (lf 819750795330633774) (lf 516155) (lf 516155)) (node (lf 53332555817045) (lf 14966489108) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 7969840193544191967244) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 963877535526600768) (lf 270351) (lf 270351)) (node (lf 57730333745223) (lf 9150593965840568942644) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1062954527366152242) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 7748515297854340235284) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 118754235842596) (lf 2483101701)) (node (lf 61026049777679) (lf 7527136352371890192400) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033483997203) (lf 9150548940839411433544) (lf 50033483997203) (lf 50033483997203)) (node (lf 1657395039200723048) (lf 9395339272) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3416479) (lf 7231970451485188653106) (lf 5301739535)) (node (lf 11437512784544503480342) (lf 1008911876090232856) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769431) (lf 1564680) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515480) (lf 120953259130888) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14429642887) (lf 981880387217866798) (lf 8707836088069808390212) (lf 14429642887)) (node (lf 565315) (lf 1080959575597416494) (lf 565315) (lf 565315)) (node (lf 1810637) (lf 108858027065380) (lf 1810637) (lf 1810637)) (node (lf 2023647) (lf 8707773006888699510796) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 981894683016511560) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 7379562422871689527354) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927719) (lf 13154115652) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 8117540251321749930004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 1062952873400696870) (lf 4764852231)) (node (lf 1466419) (lf 8265069165716397735952) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 8265123241897275113548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 103358119837704) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 864780748316999696) (lf 7969939293626715226162) (lf 18143082815497)) (node (lf 33539064487979) (lf 1117004865827602456) (lf 33539064487979) (lf 33539064487979)) (node (lf 103971162662587912732344344) (lf 860290892316508172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056435) (lf 765688905285795852) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 1080962877555081268) (lf 129755928952906) (lf 1269899)) (node (lf 112713432342661) (lf 8043645206227906461748) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 122608163455014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249018097) (lf 1098955282677825548) (lf 17249018097) (lf 17249018097))) (node (node (lf 15101075617) (lf 1008919577168183374) (lf 15101075617) (lf 15101075617)) (node (lf 8634058123378647646346) (lf 9150593969139103825978) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742763) (lf 14966898758) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 882798990016725028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 1098993765584617510) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 981880382318559256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 1080981565829988436) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087123332661300) (lf 972875381952888840) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10134659219) (lf 107214061027352) (lf 108864268189756) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1080983764853276696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 122604942589964) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248985277) (lf 1062926485121449996) (lf 17248985277) (lf 17248985277))) (node (node (lf 14832378005) (lf 1008908582051905594) (lf 15838576744) (lf 14832378005)) (node (lf 118211393167559) (lf 9150503893848021368884) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 11409285162) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 945837291111497748) (lf 3326217) (lf 3326217))) (node (node (lf 10847144912192639614982) (lf 837748699420622864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849541) (lf 7896134310629814681664) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 14764728412) (lf 7584194637) (lf 7584194637)) (node (lf 3522881) (lf 891816085010481188) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 1062952873400696868) (lf 90117)) (node (lf 58827831894059) (lf 981863889643962384) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 963875879145603136) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177957) (lf 15838576703) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033517067) (lf 3342697) (lf 129749620686886) (lf 5033517067)) (node (lf 29140480991253) (lf 900818886352863256) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1080987063388209236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 12616957960) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 107214866432024) (lf 12617318460) (lf 14161207443)) (node (lf 4362575925) (lf 6862999539014284247086) (lf 4362575925) (lf 4362575925)) (node (lf 121510733439179) (lf 105013292859412) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443613373) (lf 93467883945996) (lf 16443613373) (lf 16443613373))) (node (node (lf 14832279693) (lf 918839882200645667) (lf 9003002015344788996178) (lf 14832279693)) (node (lf 127007083520135) (lf 963869282075836468) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 1062972119015325738) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 6936777493816350752788) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335431) (lf 3391821) (lf 990902974870536228) (lf 1335431)) (node (lf 4093943821) (lf 8264952072126085890064) (lf 4093943821) (lf 4093943821)) (node (lf 131405532717255) (lf 8265060189303468556360) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 1098999268176199772) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797105876965343236) (lf 3309941) (lf 111062083518506) (lf 9887797105876965343236)) (node (lf 12685058197) (lf 900822184887795736) (lf 12685058197) (lf 12685058197)) (node (lf 9076798002144061571270) (lf 115461539487826) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 14764703752) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 819750800632234030) (lf 118760409858116) (lf 12147925139)) (node (lf 1564855) (lf 7527172397661583638574) (lf 1564855) (lf 1564855)) (node (lf 12839366271999406669900) (lf 1062954525352886292) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 115457138689183988937637950) (lf 107761535320076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 1080969474624847936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 864791189650931766) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1004413780195098684) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 111060607123476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 129749620686884) (lf 2483200005)) (node (lf 16040452239) (lf 8855301925681393827856) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 9150666034429723279432) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 81366276538376) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3473791) (lf 8707709977384637136946) (lf 9731956875)) (node (lf 12953510069) (lf 109956800512024) (lf 12953510069) (lf 12953510069)) (node (lf 53332287332425) (lf 129757338238984) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130805) (lf 666609713080860684) (lf 16712130805) (lf 16712130805))) (node (node (lf 18143619751945) (lf 878301994975412276) (lf 1098986069003403332) (lf 18143619751945)) (node (lf 1630403) (lf 8855256909476329340980) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 115455096930340) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9396092940) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 1080973874818842696) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 7527172404258653405242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 972885278027612228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 9003001981259928535060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 972885277557686310) (lf 13745036271623)) (node (lf 92487031301390908245950482) (lf 8855401004873196158992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 963883575726997582) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 129749620129800) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 927831143100301328) (lf 9003001997752602951730) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 1117005965339246616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 1004413776973873164) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315707) (lf 909804095509135372) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 900827140072210486) (lf 120960372670546) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 7600959377255090946100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1826854) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 882786895388770324) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 123158389325908) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1004418179181199434) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 93465468026916) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 945863679390810148) (lf 155655)) (node (lf 129204361715851) (lf 6641611572038928285712) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629901) (lf 1116998268757901376) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 16375513183) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3260781) (lf 7231970447087142141994) (lf 13624254603)) (node (lf 64325524299813) (lf 963869282075574296) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426915254343) (lf 9150566962934502342742) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 891820483057057800) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 112161125400600) (lf 972880880585080892) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 7600869301964008489006) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 1004400583371014164) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058959936815292) (lf 9002776796880513089548) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 990879889287708812) (lf 927847081589604387) (lf 1062968266563846232) (lf 990879889287708812)) (node (lf 7896134315035445444742) (lf 1116991671688134708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 8707664924895688933396) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3408207) (lf 14764703780) (lf 1597579)) (node (lf 1351112876378849292) (lf 7527091316375616405520) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 999912930287337614) (lf 8265069196502723313736) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 76968229961736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13758505101) (lf 3408249) (lf 11409358890) (lf 13758505101)) (node (lf 1098981675319574676) (lf 1080966172666970136) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 12818087944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 972892974139195400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 900827139535339566) (lf 134153572876356) (lf 3691192343)) (node (lf 1441222253865320508) (lf 918829987132964910) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15101305051) (lf 14965588004) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 9002893890470824935436) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 1116999922857476160) (lf 1564833) (lf 1564833)) (node (lf 118760746303684) (lf 8265042165009354391606) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443547845) (lf 1004418178241675324) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 9932963860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 11408850982) (lf 13221601413)) (node (lf 1433745) (lf 8265042144118633463824) (lf 1433745) (lf 1433745)) (node (lf 120410953375891) (lf 963882476215369804) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896979) (lf 945837291111350280) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 89619861536784) (lf 9002893911361545863218) (lf 13892706443)) (node (lf 2039991) (lf 1080973869248479256) (lf 2039991) (lf 2039991)) (node (lf 48933972287513) (lf 105012755988492) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712114393) (lf 81373255860236) (lf 16712114393) (lf 16712114393))) (node (node (lf 10330573015638421454856) (lf 864790088998453300) (lf 13288407110) (lf 10330573015638421454856)) (node (lf 46734412161093) (lf 8264979113515059462196) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 12818645028) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 9002956940865608237068) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 1008918473160097827) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 918836584202731578) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196226605860044900) (lf 107764958167108) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 93461307244580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 13556596774) (lf 9739988966106397196292)) (node (lf 133603213615283) (lf 9150593946049359642640) (lf 133603213615283) (lf 133603213615283)) (node (lf 46734814781461) (lf 1117005965339295822) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 846770192460890120) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1543675923) (lf 1008885487810928656) (lf 7453367414664683094076) (lf 1543675923)) (node (lf 103916399583387) (lf 131948912214040) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570696) (lf 14966423564) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846332125) (lf 76972793561100) (lf 16846332125) (lf 16846332125))) (node (node (lf 12684845205) (lf 878307492936286266) (lf 120960775323736) (lf 12684845205)) (node (lf 47834058006599) (lf 8855337974269622157364) (lf 47834058006599) (lf 47834058006599)) (node (lf 843843) (lf 129757338239014) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 990873288056274964) (lf 3293443) (lf 3293443))) (node (node (lf 6778429477) (lf 1008923977362178134) (lf 6778429477) (lf 6778429477)) (node (lf 59929625468997) (lf 918839882737614912) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 14094426194) (lf 16846250155) (lf 16846250155)) (node (lf 3309885) (lf 11945787428) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 1062957271447273508) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 6862999522521609830416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970472097464460) (lf 8265123235300205346880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3457393) (lf 846770195413827626) (lf 13624369291)) (node (lf 11363716799950764785684) (lf 864791188308672536) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 990899676335603720) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029701) (lf 117660831105048) (lf 1062952873401057340) (lf 29138736029701)) (node (lf 1548469) (lf 8855247898978539700270) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029609626) (lf 1004413777510744084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153055660864929980) (lf 7231970430594467725324) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 990895282853150860) (lf 105564055699520) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1646665) (lf 8265123228703135580212) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 11946156082) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 846758100785922068) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3162451) (lf 972892974139195428) (lf 1089541)) (node (lf 1433647) (lf 837748701165731856) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117002666804412488) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 882782497342062600) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3539321) (lf 8707854088174666743850) (lf 1140973579)) (node (lf 65424633159703) (lf 105558753935384) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 122608163454984) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 118754235842568) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 95668451049518) (lf 9002956971651933814852) (lf 12282159251)) (node (lf 1581217) (lf 963865983540953134) (lf 1581217) (lf 1581217)) (node (lf 15101305037) (lf 122608163455012) (lf 15101305037) (lf 15101305037)) (node (lf 2056415) (lf 111060070252556) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 109956800512035) (lf 1564827) (lf 1564827)) (node (lf 14497161414) (lf 9150503894947532996662) (lf 14497161414) (lf 14497161414)) (node (lf 7986815079) (lf 1062954528037240892) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 8117513229723985657876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 11945787430) (lf 1006706695)) (node (lf 1974465) (lf 8043699229632225706000) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 1117004865827668044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395719213236274) (lf 1098959680723648520) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7600842263877932630150) (lf 878300893047848976) (lf 11946229810) (lf 7600842263877932630150)) (node (lf 2040001) (lf 981896874993221656) (lf 2040001) (lf 2040001)) (node (lf 66526963769369) (lf 1004396184787566604) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255332411) (lf 666609717644263436) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644171) (lf 981883685752750132) (lf 118760812511306) (lf 3959644171)) (node (lf 97926681115941660810297348) (lf 7600923348458071916596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095537184) (lf 134155384815652) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105585) (lf 8707854071681992327180) (lf 2105585) (lf 2105585))) (node (node (lf 1581217) (lf 113260637093966) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 8265069188806141919290) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196226605860028488) (lf 1099000917779185732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506485) (lf 311332) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143287027277828) (lf 3228003) (lf 852006) (lf 9740205143287027277828)) (node (lf 8929061901273753084066) (lf 900815587817930776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076821) (lf 9150593980134220103758) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724918087124272185396) (lf 93465468026888) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 5570256915) (lf 95660598911000) (lf 882808888037507132) (lf 5570256915)) (node (lf 7010609527555859234970) (lf 1080981565829988376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278171) (lf 990896930777956364) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846135485) (lf 846753699786440716) (lf 16846135485) (lf 16846135485))) (node (node (lf 14832607387) (lf 927843788759089210) (lf 14764802140) (lf 14832607387)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 891806191083634730) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 801722100888158228) (lf 3178761) (lf 3178761))) (node (node (lf 10846928735012479320070) (lf 1117015865977405536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124496039062568972) (lf 8855355995265201438784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722712141) (lf 14496292952) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440961) (lf 1062947375842476068) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 108858631045156) (lf 1335429)) (node (lf 7315218469) (lf 7600869285471334072336) (lf 7315218469) (lf 7315218469)) (node (lf 12322920488879339946054) (lf 9150666030031676768320) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194343) (lf 1004423677678944344) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957195) (lf 3424627) (lf 8707746001783609655338) (lf 1140957195)) (node (lf 12148170901) (lf 963870381587218456) (lf 12148170901) (lf 12148170901)) (node (lf 119311441649815) (lf 105015306608690) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 13556596744) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645284720658) (lf 136352529055768) (lf 111063828348996) (lf 10182981059645284720658)) (node (lf 516151) (lf 837765193840148526) (lf 516151) (lf 516151)) (node (lf 53332555817037) (lf 1004418175557320724) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 8117414146134136815628) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 981890282822516800) (lf 778273) (lf 778273)) (node (lf 48933166964745) (lf 9150666023434607001652) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1062972119552196658) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7969876226739257507860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 1062968266563715108) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 864770298930003984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227623530515) (lf 8265123239698251857992) (lf 63227623530515) (lf 63227623530515)) (node (lf 1657395039200706664) (lf 972854491231649800) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239499) (lf 3359103) (lf 103366038880306) (lf 3154239499)) (node (lf 12282388631) (lf 1080969471201902616) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348761) (lf 778248) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 1062970465587003400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 9002983993249698086980) (lf 14429905047)) (node (lf 581699) (lf 1116988373153251374) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 122609103093796) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 9002920912068589207564) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1008916278633300040) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 7527136375461634375738) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 14966882372) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 972858890352525332) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3293533) (lf 1098981670956531750) (lf 4765048839)) (node (lf 32439284441139) (lf 981863889644453904) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 8855419052257054507084) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662515) (lf 107756703219720) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 864770297789153296) (lf 9002956961756329164850) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 113255335444504) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509769) (lf 1004406080392364044) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 801717702841630732) (lf 2056427) (lf 2056427))) (node (node (lf 1532059) (lf 1116991674574110772) (lf 8707836091368343273546) (lf 1532059)) (node (lf 125907571875973) (lf 8265006135112823734324) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976714764448) (lf 122608700391462) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249018081) (lf 9003074034455920082956) (lf 17249018081) (lf 17249018081))) (node (node (lf 1335331) (lf 1008919572671742019) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 7527172407557188288576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (node (lf 3473719) (lf 891806189405683748) (lf 3473719) (lf 3473719)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 1062968266563715110) (lf 5033271307)) (node (lf 1482805) (lf 1008901980485435416) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 1117010363385823316) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114419) (lf 97863514603528) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 98966985670680) (lf 111063291478076) (lf 10403094675)) (node (lf 1548349) (lf 1080987063388209176) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 1062954524816015372) (lf 67626072694811) (lf 67626072694811)) (node (lf 17248919773) (lf 1098955282677284876) (lf 17248919773) (lf 17248919773))) (node (node (lf 12684894349) (lf 1080966176089964602) (lf 16375513192) (lf 12684894349)) (node (lf 127007486189767) (lf 927840484922605620) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 14966669354) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1062930883167961108) (lf 3293453) (lf 3293453))) (node (node (lf 1400875) (lf 864770297587499024) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8043708263219759530048) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749317144652) (lf 14967079004) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3547567) (lf 12616957988) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 1098981670956531748) (lf 155653)) (node (lf 90068884532267569981440010) (lf 1008885487810838544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306960629957) (lf 981890277923520576) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177933) (lf 15838576735) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722763) (lf 3178861) (lf 1099008059235991590) (lf 9597722763)) (node (lf 64324987412517) (lf 918833285130780696) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 1117015860944044116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004498612) (lf 972880879511109640) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 105564055535640) (lf 129754989428796) (lf 12013756563)) (node (lf 1423172670715281460) (lf 7084360467899201519662) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 138003542139091) (lf 122605478903828) (lf 138003542139091) (lf 138003542139091)) (node (lf 16443482301) (lf 7969759128750899150860) (lf 16443482301) (lf 16443482301))) (node (node (lf 14832607381) (lf 918839888039215168) (lf 1098993765584797778) (lf 14832607381)) (node (lf 127008023109831) (lf 981883680853753908) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 97866467393556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597575) (lf 3440973) (lf 1062960569982205988) (lf 1597575)) (node (lf 7315365925) (lf 8855247882485865283600) (lf 7315365925) (lf 7315365925)) (node (lf 113813078204559) (lf 8855355999663247949896) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 134153237332072) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940491) (lf 3342709) (lf 115460130095146) (lf 9731940491)) (node (lf 16443220149) (lf 918836583665713176) (lf 16443220149) (lf 16443220149)) (node (lf 8191327264458147414166) (lf 105012755791880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 851976) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 837765199141748782) (lf 120959433146436) (lf 12147925125)) (node (lf 1564847) (lf 900815588623450158) (lf 1564847) (lf 1564847)) (node (lf 1567303803656110156) (lf 1062972117538930708) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2105595) (lf 7748515293456293724172) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 1080969471201927232) (lf 1319067) (lf 1319067)) (node (lf 57730333745161) (lf 8265006136212335362102) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 12819333180) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 115458653700116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 134148204068900) (lf 4630683653)) (node (lf 131403384971407) (lf 9150449830861283524624) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 927853679062138956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 801722100888010760) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956871) (lf 3506559) (lf 9002857882564526833714) (lf 9731956871)) (node (lf 1499317) (lf 963880277192015896) (lf 1499317) (lf 1499317)) (node (lf 66526963769429) (lf 134153237331976) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130777) (lf 666609713215078412) (lf 16712130777) (lf 16712130777))) (node (node (lf 48929945329673) (lf 837768497676632116) (lf 115462009143366) (lf 48929945329673)) (node (lf 1663171) (lf 7084387492795500675124) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 122609640030244) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 129751768203276) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 1117002671837872200) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 900822185693216826) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500755017) (lf 1004421477313478724) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408175) (lf 1062930883168501780) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 1098986069003108390) (lf 13745036271621)) (node (lf 92487031319405306755432466) (lf 8855419019271705673744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 981897974504915022) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 134148203511816) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 89619862028304) (lf 1062947375842918450) (lf 10805715085)) (node (lf 103916399648939) (lf 117653516222488) (lf 103916399648939) (lf 103916399648939)) (node (lf 123159866687688) (lf 9395757068) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250203) (lf 9395535884) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 100066497560630) (lf 14093713490) (lf 14698111115)) (node (lf 1026930679425286276) (lf 900818887158333492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 122609640030246) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 9932406804) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 136347495596099) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 8855337980866691924032) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 1004421477716131914) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 1062942977795899428) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 972885277557686308) (lf 548871)) (node (lf 837765199679471754) (lf 783705505637187600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464516) (lf 8043744292016778559552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211051) (lf 16376389748) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 3285391) (lf 103365502009386) (lf 11476787339)) (node (lf 64325524299797) (lf 1008905279020367896) (lf 64325524299797) (lf 64325524299797)) (node (lf 103366625961301253300994070) (lf 8855446079352376918102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147447) (lf 13153894408) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 13086916632) (lf 8707836083671761879100) (lf 1220629)) (node (lf 12685107381) (lf 810743596075876398) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 1004406080929234964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058959936684220) (lf 6936777489418304241676) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 990895282853200020) (lf 927847087293972544) (lf 9003074076237361938520) (lf 990895282853200020)) (node (lf 8486430125394151096454) (lf 8265105214304626065460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 9002812830075578630164) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3457359) (lf 852004) (lf 1335443)) (node (lf 1351139265865924644) (lf 8043600150440423374864) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1071978770998050958) (lf 963880277192114248) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 765688905285599240) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 3424633) (lf 129753781469226) (lf 13758472325)) (node (lf 1499191) (lf 900825483422728216) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 14965571592) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 990907372917112840) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 918829992434565166) (lf 7969939303522319876164) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 8265060175009817395246) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 14832853197) (lf 122606955348004) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 108861046964236) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 918844286085726280) (lf 1826977) (lf 1826977)) (node (lf 118760746303684) (lf 7896125297933001785398) (lf 118760746303684) (lf 118760746303684)) (node (lf 134156258156740) (lf 1004421476776607804) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260709) (lf 129752305074196) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 972870983906312230) (lf 13221666949)) (node (lf 1974447) (lf 8855337954478412857360) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 981896874993287244) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332435) (lf 990873288056143880) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 107212047581200) (lf 115460666966066) (lf 11745222791)) (node (lf 1581237) (lf 1117002666804314136) (lf 1581237) (lf 1581237)) (node (lf 66526426865689) (lf 122604942032908) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018073) (lf 7748299120674179547148) (lf 17249018073) (lf 17249018073))) (node (node (lf 1269787) (lf 900827139937992756) (lf 129755660517446) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 9150422829054728552500) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 129755190755364) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 972854492306014220) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 1008918477656555596) (lf 6509830161) (lf 6509830161)) (node (lf 113813212455051) (lf 8043699252721969889338) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282160193960349040712) (lf 1062957277017636932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326259) (lf 103358119854116) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 14093533222) (lf 9740205138888510980100)) (node (lf 102816619585683) (lf 9150666003643397701648) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 8265105228598277226574) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 882798990016725000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1812111379) (lf 1008895936393117712) (lf 107764756545596) (lf 1812111379)) (node (lf 138001394393259) (lf 136347495596056) (lf 138001394393259) (lf 138001394393259)) (node (lf 136354476007624) (lf 945860934504169484) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846332093) (lf 1062926485121433612) (lf 16846332093) (lf 16846332093))) (node (node (lf 14832328853) (lf 900822190994817082) (lf 14496366680) (lf 14832328853)) (node (lf 47834057990151) (lf 9150485879449511854132) (lf 47834057990151) (lf 47834057990151)) (node (lf 843811) (lf 134155384815654) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 81370840072212) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927598900822020) (lf 1008926174237950042) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458639373) (lf 7896125303430559924288) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 14093639762) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 972875381952888868) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3539273) (lf 1098986069003108388) (lf 1106053)) (node (lf 8633913991695749628042) (lf 7084360451406527102992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 8855419045659984740416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 1062972121699680338) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624500363) (lf 3482023) (lf 7305793452179133595690) (lf 13624500363)) (node (lf 11363716796102272647188) (lf 900819985864507416) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804250415315) (lf 9150666047623862812768) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798647) (lf 1098986069003108360) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074117) (lf 123151745048600) (lf 9003074060844199149628) (lf 46730922074117)) (node (lf 1564735) (lf 9150395804158429397038) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 12819005460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 103363488743436) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 107215269298240) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 9150566944242804670516) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 9002857866071852417044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3227987) (lf 990907372917112868) (lf 872488965)) (node (lf 25841409253391) (lf 8043618164838932889616) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 8043744296414825070664) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657386792662171752) (lf 891789696731021320) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 3187075) (lf 9003001993354556440618) (lf 1140973575)) (node (lf 11437260579116744491030) (lf 963875879145439256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603545) (lf 107764957872136) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926621024345) (lf 1062968266563715080) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642899) (lf 95663149309998) (lf 8117540277710028996676) (lf 14429642899)) (node (lf 2105537) (lf 981880382318870574) (lf 2105537) (lf 2105537)) (node (lf 15101305037) (lf 107764957872164) (lf 15101305037) (lf 15101305037)) (node (lf 2056383) (lf 7748542315054057996300) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 109964249694280) (lf 1826971) (lf 1826971)) (node (lf 14497161412) (lf 8265069186607118663734) (lf 14497161412) (lf 14497161412)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 945837292588253204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 12616957990) (lf 2617319431)) (node (lf 1974417) (lf 8265060158517142978576) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 8265105227498765598796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 93461307228168) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 819744752043212816) (lf 129754318340146) (lf 1187857)) (node (lf 136352328237236) (lf 1008918473160097816) (lf 136352328237236) (lf 136352328237236)) (node (lf 66526426767385) (lf 860285394758287372) (lf 66526426767385) (lf 66526426767385)) (node (lf 8255266875) (lf 9002677717688710758412) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 1008905283517022260) (lf 120959835799626) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 864790090139303988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450695200) (lf 122606955348006) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105569) (lf 9003001976861882023948) (lf 2105569) (lf 2105569))) (node (node (lf 1843361) (lf 981897979403911246) (lf 1843361) (lf 1843361)) (node (lf 8043708269824413548682) (lf 1008908577555513402) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 13289119814) (lf 1925227) (lf 1925227)) (node (lf 3522869) (lf 129749620146212) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3260771) (lf 15838576678) (lf 1138699)) (node (lf 8929043885775664726162) (lf 918829986595848216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 981902372551442516) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 1062942977795899400) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570453523) (lf 95668450738200) (lf 8707746011679214305340) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 1117010363385823256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978123) (lf 1004423672578670604) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248985325) (lf 9395552268) (lf 17248985325) (lf 17248985325))) (node (node (lf 10805747853) (lf 102265520816186) (lf 129757136912476) (lf 10805747853)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1004413778987139114) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 882786895388786708) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912193109418018) (lf 810727101253746704) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124504285601153036) (lf 9150503900445091135552) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194667) (lf 14967046232) (lf 7584194667) (lf 7584194667)) (node (lf 3473729) (lf 1098976173398310948) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1062958370958917668) (lf 1597573)) (node (lf 4093992973) (lf 810727103401459728) (lf 4093992973) (lf 4093992973)) (node (lf 12322848423038629232654) (lf 918844280784126024) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 1099000919121363032) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957189) (lf 3178869) (lf 108863060230186) (lf 1140957189)) (node (lf 16443154611) (lf 981884780365135896) (lf 16443154611) (lf 16443154611)) (node (lf 135804250415255) (lf 107764958093380) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 972888576092618760) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840614172431630340) (lf 810743601377476654) (lf 8117477227315245695044) (lf 83418980840614172431630340)) (node (lf 516143) (lf 7527136368864564609070) (lf 516143) (lf 516143)) (node (lf 51133398294605) (lf 972882532805312532) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007727) (lf 846753702739410956) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 981891934036115520) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 8264979114614571089974) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1099000916571226162) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 8117450179329202356244) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1098997064119549988) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 7896071233846752313360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 9150566955237920948296) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194349) (lf 76972793364488) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 3383707) (lf 7969840214434912895026) (lf 5301723147)) (node (lf 16577388723) (lf 1116998268757737496) (lf 16577388723) (lf 16577388723)) (node (lf 66526426882121) (lf 1826824) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259417176) (lf 1098999263142838280) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 963870385950048390) (lf 1080959579020197934) (lf 8707854102468317904964) (lf 963870385950048390)) (node (lf 614467) (lf 7084369478396991160372) (lf 614467) (lf 614467)) (node (lf 794719) (lf 1564708) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 115458116829196) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1008916274136809539) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 864793388674187322) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 1004418178778546244) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 8707836061681529323540) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 891820483057057830) (lf 13355835527)) (node (lf 30240126951443) (lf 1008885487811330064) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369477) (lf 8855446073854818779212) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 294920) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 878307490117713936) (lf 972875383026942002) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 981897974504865816) (lf 67623924949035) (lf 67623924949035)) (node (lf 136904298930391) (lf 882810539720867852) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056411) (lf 846753699786424332) (lf 2056411) (lf 2056411))) (node (node (lf 1794203) (lf 1116999922052169780) (lf 8707854105766852788298) (lf 1794203)) (node (lf 125907840311429) (lf 8855301945472603127860) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 122608834625574) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 765693303332306964) (lf 17248952545) (lf 17248952545))) (node (node (lf 303139) (lf 1080977171206242382) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 7600959383852160712768) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 13557555274) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 11408850980) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033287691) (lf 3211625) (lf 1098997064119549990) (lf 5033287691)) (node (lf 33538661834789) (lf 1080959575597105176) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 1008926169741606996) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662517) (lf 1062947375842476040) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 107214463729688) (lf 115461338054716) (lf 12013707411)) (node (lf 35738222026805) (lf 1117015860944044056) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961290) (lf 1062972117002059788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248919741) (lf 6567806579146423091212) (lf 17248919741) (lf 17248919741))) (node (node (lf 14832377997) (lf 1116994973108994106) (lf 134156257230956) (lf 14832377997)) (node (lf 113812943986823) (lf 8043708256622689763380) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 1004418177033715754) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 1098959680723795988) (lf 3375377) (lf 3375377))) (node (node (lf 3959808043) (lf 918813493921251344) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 8265069192104676802624) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177963) (lf 1564776) (lf 16175177963) (lf 16175177963)) (node (lf 3178821) (lf 972880879511109668) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 909834881834975268) (lf 286725)) (node (lf 102816082649227) (lf 1080943082922508304) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793800333) (lf 1008911876090396736) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 15839518828) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 3195245) (lf 97867943788586) (lf 10403029131)) (node (lf 64324987412501) (lf 927840484519739416) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 1117024657037197396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 103361072824328) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 107215269134360) (lf 134153036005436) (lf 14161240211)) (node (lf 12953559227) (lf 7379508373079091216430) (lf 12953559227) (lf 12953559227)) (node (lf 138003542139083) (lf 122605478920212) (lf 138003542139083) (lf 138003542139083)) (node (lf 15906611389) (lf 8117333081340843999244) (lf 15906611389) (lf 15906611389))) (node (node (lf 14832607373) (lf 918839882200670272) (lf 990910672257384536) (lf 14832607373)) (node (lf 118211393151111) (lf 1008905279020630068) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 3522835) (lf 7969795161945964691476) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1204363) (lf 3490125) (lf 14093533220) (lf 1204363)) (node (lf 7315169293) (lf 9150395787665754980368) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 9150503904843137646664) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1099008066416705644) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 3252619) (lf 118758665027626) (lf 13758472331)) (node (lf 16443154581) (lf 102260219002904) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571222) (lf 122604941836296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 15838576648) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 864786796906020910) (lf 13154189380) (lf 98966046916740)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 1567305453124878412) (lf 1098983322371915796) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 2105591) (lf 8117450174931155845132) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 1080971125838446656) (lf 1319063) (lf 1319063)) (node (lf 12101460469257547055112) (lf 900819986669961270) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443613413) (lf 12617244732) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 118757188632596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 1099008059235991588) (lf 4630814725)) (node (lf 1071961176664260750) (lf 7600959357463881646096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 8043708269816829296716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 882786895388639240) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 3539327) (lf 107764085456946) (lf 13892722831)) (node (lf 16711606453) (lf 981894675969933336) (lf 16711606453) (lf 16711606453)) (node (lf 53332287332377) (lf 860268902083624972) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956283609) (lf 6567707499954620760076) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48930482233353) (lf 864790088797028387) (lf 118760544075846) (lf 48930482233353)) (node (lf 1728707) (lf 7379535397975390371892) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 122610042732580) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 134149814779916) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346521) (lf 927853684363739212) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 8855337977568157040698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 990899682979577924) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 1098959680724336660) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133315338245) (lf 3473761) (lf 13288128550) (lf 40133315338245)) (node (lf 102816619602099) (lf 9150566924451595370512) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 1008919572671791182) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 311304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 963859940119330832) (lf 1098976173398753330) (lf 87970662170764)) (node (lf 103916399648923) (lf 119852807913496) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354476007638) (lf 12818939916) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 972854491231846412) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 129756465823826) (lf 14698373275)) (node (lf 1026932878448541828) (lf 7896107282434980642868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876647) (lf 122610042732582) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 945837291111481364) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 136352529055828) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 9150485886046581620800) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 1062972121162809418) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 1098971775351734308) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 990899676335603748) (lf 155659)) (node (lf 1053944579064422562) (lf 8043564121643404345360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990904631520952460) (lf 8265105220901695832128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 1004421478253002834) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3375473) (lf 7969840210036866383914) (lf 13624270987)) (node (lf 64324987297813) (lf 1080962874132037656) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 945863679390810120) (lf 7986896983) (lf 7986896983))) (node (node (lf 29138736029715) (lf 117653515821080) (lf 9002983988851651575868) (lf 29138736029715)) (node (lf 1548475) (lf 7896017207143898185774) (lf 1548475) (lf 1548475)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058959399813308) (lf 97865930522636) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 990895282853200012) (lf 927847081589628992) (lf 1062970465587101788) (lf 990895282853200012)) (node (lf 8486466154191170060422) (lf 8855401024664405458996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 1004413779524010034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 103364025614356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3490127) (lf 15838576676) (lf 1597587)) (node (lf 1351139264657915916) (lf 8264961079325340647440) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1071978770998018190) (lf 1008916274136907848) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 801717702841434120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 3449251) (lf 134151828045866) (lf 918813498284261508)) (node (lf 30239992635415) (lf 918839882200645656) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 14965587976) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393833) (lf 1098993765584617480) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 927837191689322542) (lf 8117513256112264724548) (lf 3691175955)) (node (lf 1441222253865320480) (lf 9150503890549486485550) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 14832853197) (lf 122607492284452) (lf 14832853197) (lf 14832853197)) (node (lf 2056439) (lf 891789699013197836) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 927851485340483656) (lf 1269911) (lf 1269911)) (node (lf 13490503876) (lf 8265060179407863906358) (lf 13490503876) (lf 13490503876)) (node (lf 1892455) (lf 990895278490615868) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 134150351650836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 107762072780933) (lf 3359067) (lf 1062942977795899430) (lf 107762072780933)) (node (lf 16174669969) (lf 9150485859658302554128) (lf 16174669969) (lf 16174669969)) (node (lf 133605361344659) (lf 1008918473160163404) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332403) (lf 81370839941128) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 783715955024183312) (lf 118759201898546) (lf 13892706439)) (node (lf 16711688373) (lf 112155823800344) (lf 16711688373) (lf 16711688373)) (node (lf 66526963769417) (lf 122604942049292) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284696) (lf 7969660049559096819724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959644179) (lf 918833290969448500) (lf 972886378143219782) (lf 3959644179)) (node (lf 97926090784102505085681668) (lf 7379562419573154644020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450695256) (lf 129757338239012) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657838145) (lf 8707836057283482812428) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 1008918473160097859) (lf 6510092321) (lf 6510092321)) (node (lf 129207314784459) (lf 8265060181606887161914) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196222757368004680) (lf 1062972120760156228) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391797) (lf 107756703236132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 14496235558) (lf 9740205143286557491204)) (node (lf 133603213631667) (lf 810743593928343576) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076869) (lf 8265123242996786741326) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724918087124272316500) (lf 11408850952) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 1008885487811190800) (lf 7748515319844572790844) (lf 3422724115)) (node (lf 102816351084699) (lf 981902372551442456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1004418175020449804) (lf 1794139) (lf 1794139)) (node (lf 16846266589) (lf 1098955282677268492) (lf 16846266589) (lf 16846266589))) (node (node (lf 12684845197) (lf 900827140340645946) (lf 129756868477016) (lf 12684845197)) (node (lf 98531217821735768226848834) (lf 7600977391653600460852) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942187) (lf 860290894329774122) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 1062930883167944724) (lf 3326211) (lf 3326211))) (node (node (lf 30239724199943) (lf 1080987066810892384) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551661581) (lf 8043699256020504772672) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 14966997074) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 990889780730806308) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 13288128548) (lf 1138821)) (node (lf 4093992997) (lf 7379508356586416799760) (lf 4093992997) (lf 4093992997)) (node (lf 1062970472097415308) (lf 8855446067257749012544) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 107763548586026) (lf 7453250302387237781643)) (node (lf 11363716799950764670996) (lf 918834384642424856) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311441748119) (lf 14965792806) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 13288128520) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 123151745310744) (lf 108864805060676) (lf 46732801155093)) (node (lf 532543) (lf 7527091332868290822190) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 9932890132) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 7748479264659274694668) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 963875884313002048) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 8855446060660679245876) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 107762072190996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 1098993765584617508) (lf 1409359877)) (node (lf 61026049810471) (lf 7379562399781945344016) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026200147) (lf 8265105225299742343240) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200723052) (lf 909804095508938760) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 3219847) (lf 1062942977796407338) (lf 3154255887)) (node (lf 11437512784544503578646) (lf 981890277923356696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 111063492804616) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943320) (lf 1098997064119549960) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 963865988708352046) (lf 972885278631592004) (lf 12282159239)) (node (lf 1597507) (lf 1008901980485746734) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 122608700391460) (lf 1843421) (lf 1843421)) (node (lf 2023663) (lf 8117477196528920117260) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 963880284506996808) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1008906378532257846) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 13154902084) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 9002956945263654748180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 972880879511109670) (lf 4764803079)) (node (lf 131954281660560) (lf 9150503874056812068880) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 9150548943038434689100) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 97859890610184) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 134152364916786) (lf 9346855575561)) (node (lf 1531963) (lf 1080976068271767576) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173128) (lf 1004400582834143244) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8255135803) (lf 76968364376076) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 13556842570) (lf 1269907)) (node (lf 125907840344261) (lf 7896071253637961613364) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450662432) (lf 122607492284454) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105537) (lf 1062926485121990668) (lf 2105537) (lf 2105537))) (node (node (lf 15100813457) (lf 1008919572671741987) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 1080966172667183162) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 13288333382) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 846770192460890148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1812045835) (lf 3309923) (lf 16375513126) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 95663149137944) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972254741) (lf 1008923970718318676) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 11945787400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82814444134824463330082835) (lf 95662008287256) (lf 9002893916859104002108) (lf 82814444134824463330082835)) (node (lf 9224227824150620029082) (lf 1008926169741606936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398212635) (lf 105012756545548) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248985309) (lf 972854491231862796) (lf 17248985309) (lf 17248985309))) (node (node (lf 12684894357) (lf 963872585778118714) (lf 134155183489116) (lf 12684894357)) (node (lf 98531217821735768159698950) (lf 8855355988668131672116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990885) (lf 12819185706) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 9932423188) (lf 3293449) (lf 3293449))) (node (node (lf 10847144907794593103878) (lf 819734300642705424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285601103884) (lf 927847081992372288) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584194661) (lf 14765514844) (lf 7584194661) (lf 7584194661)) (node (lf 3506497) (lf 882808885621522468) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 13556596772) (lf 1138823)) (node (lf 7315365931) (lf 7896017190651223769104) (lf 7315365931) (lf 7315365931)) (node (lf 12322920488879339945998) (lf 7896125307828606435400) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 120959097700444) (lf 16175194287) (lf 16175194287))) (node (node (lf 5167521805) (lf 3195253) (lf 891806191687614506) (lf 5167521805)) (node (lf 134702859460787) (lf 1008906378532012056) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 1826879) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 14093533192) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645083369476) (lf 810743594935025710) (lf 8707773037675025088580) (lf 10182981059645083369476)) (node (lf 1581247) (lf 864786791604420654) (lf 1581247) (lf 1581247)) (node (lf 53332555767885) (lf 990896931314827284) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 9002857861673805905932) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1008911880586788928) (lf 188431) (lf 188431)) (node (lf 57730333745221) (lf 7379562420672666271798) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1004410481660166204) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 882786897804951572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 1062970465587003428) (lf 2483134469)) (node (lf 11745452175) (lf 8043645186436697161744) (lf 11745452175) (lf 11745452175)) (node (lf 63228026183699) (lf 8855446071655795523656) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952557) (lf 1062926485121237000) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 3408255) (lf 8117414167024857743410) (lf 5301723143)) (node (lf 16577388695) (lf 918844280247222296) (lf 16577388695) (lf 16577388695)) (node (lf 48934106505241) (lf 12818645000) (lf 48934106505241) (lf 48934106505241)) (node (lf 13872528070710125199448) (lf 129749620686856) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 13745439023113) (lf 1116988376039227438) (lf 9003002007648207601732) (lf 13745439023113)) (node (lf 680003) (lf 819754093865517108) (lf 680003) (lf 680003)) (node (lf 778331) (lf 778276) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 118756651761676) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 1008916280780783688) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385855918146) (lf 8265006138411358617658) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 972885277557686335) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 9002983966861419020308) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13153894438) (lf 13355901063)) (node (lf 63225878470707) (lf 1080943082922999824) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610195) (lf 9150593979034708475980) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 118753161674760) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 900827137522073616) (lf 8707836078174203740210) (lf 1224996691971784712)) (node (lf 94905178124558541550665770) (lf 1008919572671741976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043081) (lf 1004410478438940684) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 882782497342259212) (lf 2056379) (lf 2056379))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 1062960569982451786) (lf 12550627475)) (node (lf 1026932878649893058) (lf 9150449850652492824628) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564909216) (lf 122609103093798) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248821441) (lf 801722100888141844) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 117660831105108) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 900825484228100160) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 13556768842) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 972870983906312228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885902347) (lf 3260777) (lf 1062970465587003430) (lf 2885902347)) (node (lf 33538661834773) (lf 1116988373152940056) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 1080983764853276756) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 1098976173398310920) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 102258473984024) (lf 118759872987196) (lf 14161191059)) (node (lf 4362575931) (lf 1117024657037197336) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961242) (lf 1098983321835044876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248788669) (lf 6936741460621285212172) (lf 17248788669) (lf 17248788669))) (node (node (lf 14832607393) (lf 900825489529700416) (lf 8117540285406610391122) (lf 14832607393)) (node (lf 127008023060679) (lf 8265069185507607035956) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 105014769811498) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 93468420816916) (lf 3440913) (lf 3440913))) (node (node (lf 7181033515) (lf 79170474541072) (lf 7181033515) (lf 7181033515)) (node (lf 130306960629963) (lf 8855365002464456196160) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873101) (lf 852063) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195205) (lf 990895278289027108) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p32099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79c8d2442b8a9610aa214c54b085110be2a5842e85830c8c1604451868e114217ac32105e90bce19082f284270794109427183ce09c213ac1e704e911661a3845888a70d1c229438f86860e3a255c549095512a62a484a8894f1524253427983ce09e2139c1e704e509de0f38276842b079410a439186860e421c6c34307190e261a1838887170d0c1c543d7868a0f5a1ecc34507b1115e1a384568947152425144a58a92129228ac5470a2914462a385108a1f151c28745138a8e144a8cdc3452335156e2a2855a8ab315142ac455d8a8a1572931c34724c5492e0f2924aa3af15248eb51f983ce47e2947c04d23714a360a4928b90ca1e5645787948f3b1e740d15289808a0d4a422c86b10891f6645787d89efb0d4c40288a29eeb3dd47be5287847e023410852858f1e228a8e1c5a923854a0e2fe86030b1d4a060b2881ea4ff079c36f86d904f149f606680c900610d4e19c8352a4f714f43a78552a0c3418422f847908ea3e62830d06108da11a47cd50619f6212048964f798dba14c43864455868e11527bacf751ef212048304f7588da11a47ba527988da44ba93bc48108da44c293ac1550dae10d427f52738dbe0bd292ed25d20163d8c233900e8aaf14f42ab5271899a13142598af08c33186c30c858ea4df2194456c8af115949b67d0913b08c244ca935cfc3227e11ac8c150798e4e1cbc38444558cca1152832c5490d4a0dfc2544f7d9efa41e4235906488ab042422a5269868a17b42c7436780960d9a17bc32105ed1eee3f687baa4cf03fc22b52658a92151427352638a8e1524228426383c6098a930c34701fe115292fc6df05ed497692e8f6708c63daa92ec47d08d640d28fec75323f9496e1a38454a4b301bc92bc8810eef217c3bb5255816e08f2929c57103f21dc443c525183a20c3c29c924c85f30c8417c524f86421b7c17c524d82b6063a925c5ed012a084a8a7c5970b9d3d4e31386230b1d0d3e19c834e8abf1d742af4f379e6e44dc1ce91189e6f0e8c1cb914e9e53135461b4f27898212ec25f8c409e433c847948f2707c23d4a794cf211e6e0f7c7944f398746165c1a94f3787ca3c8679c8f3707d63c8289ec3e707c644f275ec59d06a9201642f88048f1f217c3c74ead900e1e463f687909d273ab475e84691d254926924847f08ce3aba924cead08da3af2923c4c50aa549163af855ca4871d5c38752418c260c7405b823aa47f14f43a58554a47b48643a88740a4770d0c2a58549072148de3af9236a473051423c811c8f9722d43e552378a8a07642af5235818e039a919d233225216848be52338b36167489552318212116215bc31b056d48be3ba87fea45b12bc25d8acea4070c5c901522b80760d42914c34300ba03441c85227a2460fac8b55225a2460fbc79f522381160f52910c15d02b20f5290fc549235a00c40ab81c0a43b1fbc3e1c8bd0f85486e0d581bd01cd47468e88828a4331b6c36c858ea42f1794315521581160f5a907d2132252483c88d5213a4260f8c1f08f44a42745641f78f329d373a3475383e11d35484636e85310e1d483e1f483e11e4510b62a580d10859483604583d8a417482c89483ed1e89482e1f583f11e4548267a0917507de4492903c53d039e480c2aa92058fee21a64358868a407073c197520180921d9c01851ff8dae055417051fd8c321d028fdc54706421b9c3a051f98cca042413a41938caa163c34d8684832306440d28192a3ef0a1c24080ef023d47d62cc81eca3e716ec02d8374a3e301b48f7c7a90eeb22dc3ba51ed8dbe1d028f5c7530e1147a606a806ca3cf1d8c3fe51e588fe19da8f1c16902ea07028f0c8011113229c44447698ed2228433b4817902e22d43fe51df8b4201142408354a3bb162c2bb8367880e0d9a8edc6630dce09da8ecc46d01e2047a8ebc6a90276129a8e5c7ad0f1b22343c651bf80960d8a8dec79710d622c240fc6dd0a211ed62a2855e8f670d142f6809507ad1d9e07d80f90381000e001881f237a00e48e4834100660d9c01c85a9205d00262e78007a3961eca001c0b70172035401c8037103e3d948df91bd0072002400191d707ba0ff480f85d7078620643b387b5000e3f4a216c6290859475e01980af030202248eacfdd043e3fea7f0c54b0c5210c2389c21f1fc10d861a083608e231c443928712a3a7017c018519f83ce0a848cf47b98a9610b23b8c7710f71203e42f880ea3a322f444751cf916a205a404c34106cd1d8e3b18808800f001c00085b703ed473640491cb916a21ea8e4c409205d46e61a091b8a38f21ec44e91c0906f1da441b51c58b6a0dca8e1c40506cd21f63b3887ca383173c2b4866ea37f00e4816480b8ece202a1b2c34106c946f601d8039201146ee45b87b4a37316ac1b3481f807200d4772476d8eda207a8dbc7450d7146d645a87b2a36716dc2e751b181c246be4338781912a1e028d6c135027200c28d5c137026600c28d4c6dd02ba14428d3c0b701bd0cb618b832ca34b0a6c07e8274a347131c26284af15e946861808bbca33f03f432d8274a33b069c0d7818e98af2b6462f84bb18ad466e0ac815d07b146660d481b1031d465e1ca83a3073e3a62786cf0d1dba0a1478f51938096464a8cac45d08de3eca761c03d232a00d401c8ec2a32b00f4721803f1c5100f601b803d008638aa8c9c3fd06cd) (ReplayFast.packedGroup 6 0x2d340ad86df249e1c3c04485fd04214ca63a9863b0a72181438753278d421d02992c3b92647185c20f465f8cbe1d02990c61704754c7e2fc874b247e218c43387bf1046224c11783f70c6e18d42d2860f03da4c5c8a7531d83a6493298dc2210c6d4c662e7931790fa1ea298ac6490f494c4e3fb88690aad4c4605b861323e9495692a80dca61f02dc06e530d8e6e091a985c1fb24814c263ae855ca58f178c10752958b560d9231dc63b04aa18ec94a875d258d1fb63f684fea60b072c04f92d2a52b289c5cc930516be1d3c0e682fb254a1fdc4348557095a20bc31d875326122e0405c92d3013e4a545bc8b6d0c0a0ecc32083690c161082984c63b05f607349828b5f254a1fbc3ef92a30a2e1d3c9848b79013e4b541268b14a6130c3c5a6863b05f64bec5ca824d0dae055458a930783fa0b8a982c2530c7718ec981c755258d4c0603480de8c772e6c5cc83110e962d7c0e782fb255a1fdc434863b0aad4bfe5c092fb25fb2e545c5c51917154bee36e92f982ba0f2297bc1d1015648d297ac1cf25454a6694c8636a5e7092458a528b8aae4a2c0a552f181ba1e043fa8328a5df0edc20f52ed80960d82975c7550a664aea974c1b1103d4b9e3d88806a5cb01a426880e125c746bc2ab52e1816e07f406e924125bf1f0c3be52dd8dae0ee428052db8182108228ac6e70a294b663c080dca543184495052d7817210841ce8638a5ab02dc969c32d25520372968d29b0c6d4b3e1138f02a59b055436b82e2a5973c1411390b0a59316a41af52c783aa14dc2ae52c583aa4b0e29a855ca583057428952bf8c22107a95ec1b101cd0f261e48512a577075c2ae52b98c222e0295bc1cd0172184431b889710d220bc2ab8421095a0da41d652b582ce1b9c28952b386f210aa958c379085e1cdc254463ba4122a4231ac63b0e2e18d2957c1cf254d4ab63a6832ca55707f411d52a98f061fda115c1cf0e9e0cb43f887bf045608b41f892a2a54f4a8c28f8b8aa54b1d3c19652a38e9e0cb49028554a54302e420f529f8f02037a94ec8930c710dae308836b08414a6e3fc8898a53349b42ab52978f2e1fda94ac4c317154a4e0c3855ca4eb1554936c869112d4956414877ca48f185c11e5245906e200a91cc3e3201148ae055818aa41720143d05209898e2e2a903c391075d46c60e6809f236215528fec76b0f4147de0d18876a3eb037431b87851131471e30e842ea38b187432051c186f212a28d3c0b901bd44f6084866504ed3ce62ca91c09d7b16548e348c7a0c249b2462c0372471230e3a392469183166c8f248bf862e481a45ed20b241122ee29f927491730fa489e48b780763ce245ac6db23f922be18e9254914f151492248a186723af244ac339245521ae19d91c490bf07748fa4853808a47da197c317065d08ee18e823a840b078410243c7867a0f1a3fdc1cb234d155629e855486df0cec1b7437586760dd215cc31b057107e60ef81f883eb077c0fa41f783be07da0f9c1df03e508f618e823c87870cf41e142b586360ad216fc31905bd07b60ee81ec84cb078c132432b862e0caa194c31706510d4619c8350869b0ce41a6435586720d52222c33f08890dc619d837086e70cec1b9437786760dda220c33f0881110e19f84428a0314fc280441f8a86107a27ec53f09f91e6e3fd879a81ef1fec07b47f98ff61fe23eac7fb0fa91e663fd87988f0b1fec3c241a390d6068a413c86b104d20be435882e8fdb21ac429478390d61e0a3cbc86b0f2d004e3f680128f631fb43d847798fda1de23e6c7ed0f991dae42f876a90b7217c42d477b90be1dea449c895112520b644a882c9027225440947c7912a1f1a3e0c8950f81194e4578652907722bc41d47d1915e1f42420c8af1081214645c8850904722e441147e191721f823e7c8b90f9d1efe45c87be90e722f4439476f917a1dba427c8bd109d20f645e883c905322f441447df917a1f7a3ebc8bd0fad223644688a090b3223442c484d911a21323f4c88d0fd1215e45388569037229c40d484b916e212a3d2c8b50f491d8645a8760906722d4419472391861c8a44dc8c70e4521e645f872290ef2314391487591821c8a439c8bb0e45194e44d86528ae321d42b8487190e615c2437c8710ae11e9643785708f4721e42b847a190ee15c20d1c7a303451e7e3d081a28f371e940d147878f3e068a3b7c79b034503de3c380f680271dbc009476b8ed6004a3b2c76500251d863b08012a523013440442e186320b82171c31905c513fe29f84fe891f1504247448d8a821232248c541092110762a1841c8837150c20d44218a8610821e0c33d07810f1619e83c4877f0cf41df4447867e111a2a9c53d0aa5153e29e854e8aa314f42a8519588ee4652943c1e5250d470e1a091c2a503151c940527b839e49ea939c32124e5207e2a3881e8abf15142af436786820d9a934c1e524d1497e190925ea4a302ac9285267868e499a91fc1cd247d480e3a79202a4430d149105223868a488a918c665246148361a2920ca3bf0ce48ef51db83ce476a8ffc31923fd48561a29214a3e70cec8f951dd809647728dfc341237d46a629891a8848f0c9412344318a9610c2106c1e5041908460f28210841f07941075193868a464a1b1c34106c514362a3850c86bf0d041af43db868a0f6a1eac34507a90f4e1a283d2a34b)) (q (ReplayFast.packedGroup 6 0x9ca9d4d3a903d94f0e191831f27831b2c16a53bf811208329dec6ad05a94eee2d4840506bd4ee61ce85b5276f015c1ba53b580864ece08e91cba39607b29d8c641275f0c9418f8256a75b124c93053ab81fe049a9d4c675274f22343d653a58c9219d29d1c65924cd4e863098636a6ff13049bf539f8e9a4e760e592d2a73715fc1c6844d889a12aa32fc6630cbd4e662d591bea64703049915397825a124292ac1cd017249542ab5395815607440c7539380de47be8f781ec869f015401d806f245e0d3a8e9c1c10206474a9c8c68b025a07240a48793107a12449c7c369075d4e360b386e70a214e2e06180c500614b0e3aa92c2a7134aa419748a783b2229a9c3c6a705814e161dc915483af075c3da483190624e0e3fc9202a69b07349a65381839a155a9bfc12d0d16123a3f1c7d90fc54df612c866905554dde3088636a40302240f29200857304ac34682b89e5313042668c769e4f3c9c57e8ac9097a2bc2793cf271e52323a9b6d36d15da130c5665375a6ea4dda9bdc68b26e622c443488450aae065e0cb848ea6eb13449ba5379827612aa945c1c925154dde9bb8c3909a62b129bbc4b909762b329bac4cf096e2bd29b9c68b0d714dc6095936aa2bb055c0c4511d9e4222e488e83ef22b9456e2698c56820f48b46254103820e040c0e05139a2b63d3c1f19138a6df13442638c32a6db133c2628ac2975b04ac0968baca6d71d1c0e484d325154da6190815b03814d9e0ad82f8a6cb074405580c501cd0f3e0ae83cf0a254d8e034933a8793084431083c8a6c318a4068842e971704c45c5535f85fe4d760fe92cca6b705dc3b35359809a049a9aac2e3268e0cb29a4c1cf254b07f417f86d702aa4a9417193478fc21fc25a6c0890f791f065a683508f7b178c10842318c260bfc0fe82310f7a1f043e187f504760664956521da43a08ea998c30f26614d060e792a4a5f714b497d533582b6497a999c53703aa4932995c1b1250e0be25c0c6d717014ca64399332a63f46bc06e53098e9607349a347dd82621a5c0d187dd056d4bfe99a80dca5fb01540fc52f380d2052a95cc5eb0425476e13b91db0cca1442957c72f0d461aa49308510a4ab107c416c82d10cd474612d91fe8fab1f5443651c381fa09c25cdc13b09512e660e29346972b0d1c1a2850e970307f49208b8105c52e460ad818c97171a5c15b4b818fc21f125bcc7950f0d2db602a85b723f921be43e886e96bf053c1704b4d8b9e2c5643e87fe952346640734a2783aa4c224aec0950421256e02591c28c771e543f9832e879317b43dc42098dba0f22103c20715224c0c5cc8207144e02ac5bc80e3015202941048b5f03a218ec4ae895b0bf22c545b682ff169a0c840ad925f249e2e0428d8b950a8e46a49a081c0970345d42f1824b04212db61038a2701562de41048b5f26064abc5cc4b15840e289c0558b790bf208245af930317321d3c0e780e30132145c2988555172a218c433882311260fd431b83b70772182c3dc8b80944f081c5138a9184aa2e6a513d30317321d2c10381d10c76039c91a80b123322e0429c853116f22e542fc91d08e2f085c772448d8aea1614342420984a2081e51393031732073438b8b5f17162de4103815d02b62e545a6851b05fe4a8a103cb15040e09345cd420797162de458a930317321c5c5af874f040e082404c8a27039a18ec2fc92b924aa0bfc5a686df05f207ec0448241015e00cc0258049031a06b454892e516da4c7c95b851b17022e5421791a906d20de42198b91097604b42ab848d254f21044325255944e4c0c5cc81cd0e2e2d7c5c592a716f12e2e38b8b5f25e60bfc5a686df26522e6c0ad8b1526062e6438b8b5f0e9e082404c8a27039a4bf49a492fd24aa2e549818b99040e2e2c8ba52fda4aa2e5497993031732081c1128b8b2055495638b8b5f25e60bfc5a686df040e082404c8a2726062e640e692fb0a262e041db86110172495420f52f3a6062e6438b8b5f0e9e081c1048099144e073495192d301724bfa58ad30317321c5c5af874f040e082404c8a27039a4cac12b471784922c5438b9354a4133f7411290ac8e2f289c9818b99039a082404c80b701ba1df43e1863b25c249045a681fb2661081e1048099144e4c0c5cc8517040e1c5c9798b5e84134bf45af930317321d3c51381cd2411081e9818b990e9e289c0e6863b0a2e14e429892a30aaa2de417f8867013e2d343c0871702b61b7c17c80dd162a082410380b907b210b45c052fd8c764d640e9935b26064bf45cc535b9e824404111902aa6b3289c9818b990a2e14e45bc809f0e2e4bca9abc7310c814d561298b9aa6a746bc987535190a2218a9a7c1d50a6a4c229a6c0b901b94d2e9738352a693100c2168b81268f184405c91f4a68b20f44308556a68721a42aa521f8152487a9a0d1ab23f14cfe0ab815900614cf62fc8636a67704ac0a5533982ba063a99bc65924c1474630883b923a14cd63c0879ea3a318dc8e8841e905721444155333911e18da38bc1cd0c7602dc06e877d0f021f0c43385550e2e08ec0fd81fd169a4cc60ad924ea4132a4499887f710d248242ab5331a4062d7a97ec5170c76063c0ae92fca65f16ac342531b8c2602dc43088670f861e04449924126360372996c7270e5e1c3a95cc0b101a24ae48fa532b8ea618ec58a92d505fe) (ReplayFast.packedGroup 6 0x386423690311c3211b4113917c81e7464482282271eb101de19f80f300ee1d82693c4ed1a4e1d643a04d2789da1a7427245f39a4e17cc70cce191d9538ce2db805503ed38667d682271ec926ce187827690730a147c245f38aea16442b980330032005c00a8d990be6397432380f1067e077414787891c7e20e42228447091213bc1c783d91c6a38dc2da85d70ae21e348ec4839851e505c41c4789844e3a9a2f9c5770b2215cc3c485f3285e15d42c885731fd60a1ca1489b29ba316d41ce805706e526ce45186471ba117ce2b98591285e191c07885770aea0cfc70c827b051a09d413b8e33102220e44418445088e1224277838f07b23f6c2da839d00ae0dcc2e689b3183a0ee43d185f320493f6e7fc901d05ca08847ed4e33855a1dc476d8fd504423f341728fca9c333864a1488a29c3315cc2c8942f0c8e15d46e8d3d30cea1ab470c864701e21114223848909de0e3c1ec84e92076408480c83e9073a30723c4c789067e191c7198dd1114a509a6e8c33f0c8e38cc6e84f4d8dbe1c2a76dc5b725f938ce13d828f051a09d413b8eed1dba0ab41728ed71db2077c2db80550bb2494a711c7710f451e263c48287051e3b6a3c4c64701e2388c08e87890f161e3441987750f5a111442f8489071e504c7704e23828a388ca158ee69c47191c0788e23073a38cc2228489071e3cb2719c8390f62217c7724e238c8e03c45b282d109d212242228e19907237463c891d89b3336647a34dcd8b6a0e742e74d999b3245f26e3d1bb0ec9366611390309a4f15dc2b98033003200547d58d2722f636646e0d18b2072089c7a64d998aea16442b980331b32410c75f8f57051e371c32380f10066005c00a8445088e1224277838f07b245448af805700f637026cccd991e85371e9ec88389b830a3c0ee864701e20cfc3b08013113a20e46c54d99844e40b26c5c4450cea12246b8c6ad09d1349e25684331a4e0e3c24491d71b32362c75f8d71232136667ac8e3d1ae305146b84d8b9b1605141138e609b1735c411390449ae303c4323844510721e4408e827b050e0a3c13a8ff09a4f349c797901b044e4542693cd710736349a6b8cac3028a349e75f8e611a3f089c71e4d1d87de0d42687c72f0e4e33ce341870a99bb1aa49bc4cb5876a0e2264ec30f26652c0e01f80391c65247e8dd87a884bf140c93342158b4a011c0f641f19a7a50b40f882151b16343c021828301de347412f891f0f4e34d40f6491f9ac246d43e582630ad207e402a8cb48b73168c32481ed04c61f2c3d3425f9a7a347c6e08cdd279235c4a168d8b0506010c64e8d6103be0c8418a8325063e0ac46938cf31ba20a94365891f16062c1410382dd04be1c0c3a48dcd0d72167c2ec88a903da21cc3d385b90f4933ce23f8cf29a4f50b46c58cdd279235c40778d3d0506010c70c8dd10b4619240f687a70f9607f41324d1fa85a362c077828319ba349ca168d8b01de0a0c1928d1e9a3b3374a168d8b1a1e03bc14183251a3a349c68fcb0d054a347c6e84d27a79235c41908d1f1ba20a940fe8b489a3f010c2d191ca9a3b343c2398cf3830e371a10ac1f11a7a50b410a8cc719e650b466a80ef0506169402391ca99e711f42408cf30e0a33fa10ac2151b3234740c38d1e9a3b11ec2378d271a3a3866191831f1a453666191831f08fa11dc24081871c463864691c2a5278108569e48d771b2208542d280471a46345407791ca9a470a141418d26842b086c3818d231b321694023828303da0ce43d382a50429472e8e5811e9b4b03d4328844683e307c46d242159ac2077c1908323064a2cfc5a48b0d04be508a0f8cd3d283251120f7cd6103be0c8419281f103de1e8c3b085d500ea0852a22c217044a33449e38cfaa833506469e5443828a01baa0cc217283151063fc88b2a87f0b5435685cea87b1d24a1dc6b9287322cc3fc832ea86f1d24197543589e2111aa16cd3d1a6a50b2a19c019004e02baa18c01f015d50b66db941d008e4f3468a942d285e37aaa16d42d1c1150be147942aa85b0c84191865b053a09caa15c1ed0f5e50a63c791d8a84f11b4a12c6470ced507619083232839508e0f882030f4950869ec88a4a83f0154037541d8536470aa0dc1c50e8a4c42a0cd3c91aed4f7620193dca82f1ec442f541589e20f12a09c39d27e9504603692570b99503e1d98364a7631cfc39693b0a81b33449f88ce0a81716d42e654098cb2496aa03c1ed25ce0d42a02c047007632aaa01c6590b1d500601d8353245e01b26e5c77727e934d66e585990b2e34d26e5cdcb0b4a352a9ffc3a3229d4ff607a8760a7f715cc2be8608a7f304b49b991bda37a05229fbc5e124294fd602b806ea7e700540108126a62f4c5c2e5534ba69607b29f8c321064a4fbe2f6809504294fb601c828510bd4e9e9d388c090df21bc2e753eba62e17328adc5d90f49315e62b8c5522b62b429f4c5db0785315e2448c570972130456a53e781de0a1c9f0928511894f862ca828727c14c662cc931910bd4f962a180c103454f8e4058764a7c319249e953df8b4638929eec5e124194f6e2d48808a7b31ec40f653d78d5a13b21b7c5b506dd4f5604185db07894f4e35984790ce94f462d58366a79f102440453cd86420c8c084866504f14f2e025880886c710241b153c986420c949df53c786420c9496353c58cb6))) (q (q (ReplayFast.packedGroup 6 0x2c548a74d6b8b6e35aa6c1c27b024d35ee12382569a0f089c10c8d8280ef01dca2982191af510fe1d1889480ef01dc70382271a8101de68c807728b210fc01f8d06887f367c75e944d1a8a3804a2c8dd90e0210fc6a9880308d2191c446866f0d5a1acc9328d469d7b088c0c28da89c4316dc2e64d9fa8b234dc11181851b3d37662cc85971a6d341e0208d36993f178c109443f993e10fc6f184691bd110fe700872b0a8a152439c83e3087e0d44367839309c9327ea2a8de0990316dc695443f87c632041a89463087d32061f1839f06a131d60e789e18e9e0cbc902927a887f37146f28e1d1c1e11a4a2a43bb8ec210fc3d2407780ee34621b6c5b71a0d01dea268def1c4237ec03b84651c1906fe2a2854909c901de7108dfb077637842789039190212b404c8e01037e15142a481ad0a76151c2a58c7d18ea31944f084e515ce0e4c1d481c9025a039c0a48a5b0f2a02e47068dd9193e32f43c3836d006a01dc75e4c81a89a1cac39c85470d9e4e446f784f108b632029c8c5471c3a383c232946ea07337ec7108de1289a509c2a285490a8e40e470e8e1708b651ca81cce010d66383c232944e877737ec7108e01289a36ec19c859700820fb41dd90391bc637a4231864706aa1ff491887a503ba34ea918c5b71abd40e6700859724620fb402084632072205c1aa43bba89a0eec6f75231a89a37ba1ddcde11c4238342b78dfb077636ec23183ed008238042cb83550ffa20cc27884411006223404c866f0d5a12b42a2854909d6103c2a2854718b24e445694ddb8172073497180de9ab716dc6ad43bb9bf63884700872b0e721b3c1dd8db51ba6371435984711bb613c4a268dbc9bb7151c64043bb8e72388439586cf1bf638041dd94670d6637d21ddce01077616dc6b643bb9c0238741cf80410b2e51c4a0a87fd239e37a4a36876306721ce439586cf0a92151ca3394751a0215fc6ed8347246236740f187a51ada15142a391f306e612e426083bb15ed376e2a4854b196a376aa3ace1d0a8a15242a38e1728e713c463e84b918e951c623d846f1c39519ea338de91c3a11bca2685471c2e51be2788c809a0315242a38d00a8db15242a3856f0c8640e46808e16a8cf01042cb87330e5611eca0a8803111a519c33786790c861924323827b0e1a0c3c6ca946b81fa09daa33c47b0b2e15242a380ff08b2190c33754638a8a15241c984ea9fb716dc6b44e219a32519c7ed8d49044e088c71087031b613f6ea3194490e6651aca368def08c63f6aa36c099035a06d40c787031b9e089c69b546b8132103aa34d26d0c6d518e04c94631bce06b40da8703031d513e27885450a8e31f42a48c751bea12eca27546781324a3c20987031a82088c6d4546589e23692150c65b01fa0a8413b5463844e34ea6cdd19f1b3551861ff9418a8bf51842a2854928be31eaa30c5450a923ca21b9c05b0b760dca8ecc647250a47629e7c04b0b524f3aa2fc4bb1909517693786bc9e53134c794405980b21d823b4c7691005516e204928ea8b31014a2bc5a9252151561f18354a8a7151c2a59451812a17b41ed544f8a8a151c57b84af15cd02fe2a3854b07aa0f4c00b8575101102f605e80bf0ec1512e2a485472855511600f83daa8470b0416a541587da0d52a09c0fd024d4a169428676a7b31c3c1528708a5a7073405c92d2a6430304990529d9d5a046290ec4d910961ffa67cc0c10c2e487266bc0f10c8e47f25ccc74d0c22072c5cc832e999349b431c4b99a53a1fd20a3ccf90b2e504c9ec8cf11992505466b9423028e0d4a35ac8070ef21ad20a3c5f1100e1ffc43e87790ffa46d40a346b597324fd20a3cca719f21ad466785b700aa07dc2e6806f00da02dc309814723e9335e9ec8cf11992505466b8cf8a82b1174a268cee9a0303fc22c4cd7867250544408805116e329a664d3d919e233e4a0985971992011423b83530ffe21f466b8d010d66505266bccc919f24f64678847719ae1ab402294130b2e0d4c3ff887d2829335e66480452826165c678847706a6201c3c88cd7288a09ec08f5445a88a1c0c66d5445a88a3322a14c4c117194f6667c94130b2e4f646648045289650a266bc5490a8e03a407880ef19de335c3328458a88b169c34286590cb633bc66b80f104fe047a9ecccf9288a4f640d681b50e02063aa22d44d19de33e4a0985970a8a1524680942308d20d4ca2287fea89b15242a39446a85350a41a9544b890211ac6808cef28931964931544590fa5114a0a544781fe114aa22c6ad09cd50be36584e6a8570d1c91853d9a7b250aaa16c28f03d950aea0994230b2e0d44a14c7ff10fa5054a13c6ad24c92e663ff887d100e1de43fe87630b6a374402b85cd173201b2a11c04719994f661ee941927b21c1c67a54198a8e152ca0bc5e107a550562cb8ccf0b6e173ca09c3a3194d4f661ef83ed19c54f4e3aa93798a6e1562999d26f0d7147b63a991eca5fb2c542e652bd8206496a0d2c1a52579494e2ca93d2a3770b5c109515f80b607da81cc07b07ce5052721d039050a0a1c72150399c8a0a3c72b50218b0a084a80cc7370c813f6e21985171fb53fe636e850c9fb7143427883e718993d662788c4c9c6b178c3044e198bc20f5a2f9cacf09a6313a1aec5ed07b10d6e025804d0b5616a41ae835b0be6386471a846d1e8d38de16884ec9c6b) (ReplayFast.packedGroup 6 0x1b849a2539b80be0e2a9a5c1af034e062a9a2c15d089214bc28852d7804204d49cd523b8bca0f6a918c5bd0719472e02e81c0883b02e420e5117a22e3e1c13e8f68a22f0a2413f8fec9d17049c0c54e1b83a203140e04e139d16384c70d839d224d384e7098e8c9d17445c7098e8aa22f386c88b51bb872a405a8d1c0ef1151439e2db81f6907320e481cc283051e435a41cc8391f5d3f6e7ed90e7051e3e227edc28505063f1a70dc3a3072e452a709cea5072a3a5a6d8c65f04ed36a62a580c70381244e0e3814892232444489858e9ab712e46ad4d9787be13c4a3288358a4a215c41a4d8d9cbe39e413e8e84991f468c57e91a3096a323a6c2c5ed012a14e429883d89b07184405c87f70fea1e0c417889325ae037a6b6c6210b1d22fe3a788be9ad702e430884209ad302241094d678e521cc43844d658ea21b3a6afc51b247d357625788bb26a215426adc74726e53566021828f23b1355e6f494531b09098e32482629aab1d1c0e4934526fd34be14782871a5d333e1ca9288908f04344234caf8b564f2a64bc0f12869320607880ef1b292e0e08787609153010c8e5484780ee33aa41ed3730b8b20f445445b38b6634bc1448d888b670a0c13f8d328b630ebc272456d88fe38322b5cdd109f3203c3d744f3861e1c32222d3eb03d90db6021942c823b1f2c0f187a504ca17548dd40518b6e32bc08e85b700a2355c6d885b700a2355c08e80771a32333c640827d1abd014608e85b7088a01445c18d6c80a3111408e865b00a20a2464040518b6e16d4a258d65088a03c41b68145006e047413d856b0ada16bc6ae923b1ad213cc6ac805100421dcc667876104ee01e41728d5489e716dca258d6501e20db40a280371b2e047413d856b0ada16bc91d8d691ab2014401087730ef21d8413b880705ca22dc6aa8d5b0106453c91844458b6e01dc68c8ccf01fa01246c1811c86db04742db85c51ada0db403b8d19199e32041458d5e86db16dc2e28d6d1ace0db46ad83a3007604742b08481050e0d4c40387911aae512c6b2844501e20462222c5b70b8a35b408e82871aae512c6b28d6706da356c1d1803b0ac212041a987fd106615a40878447028616d42db8d6706da356c2e28d6d023a12040878d8d192e04fc29d85b30ad20e8c01d856106a61ff441982871aae512c6b284450922211c3cd88410ffe21f42d884f309f213ec7ed923110ea51843588d6b0c62174a6c6c3a3007615841a987fd0ad615b40298761016650022e2c5b728e2359a1b6c36d0b5e171408e827b0b6a16dc6d48d6d0d9616ac342865b1b1a36c61418c809b5304745c1c28f19010db608e85b700ee34646678c8128e235b414581811b5104762da85b70b5e04746b3836d1ab635742e2c5490a960ea41c4436d8b6e2e0c2e2848108d60db46b645c58b6e04746b385c51ada1b2c9328d668b8b2e0c0228c810ac217125c1c5b7023a359c2b08d1919025134a3880471aca35b423485c5a69615842b485c5275104765c185b7023a35b435984ad0e721cac3678d9715d92e0e39c84ad0e5604743678d9728bd04762db811d06db51246b2411d9b2e15142a4836d023a2e1c25d8b82823b36c408e8c808f171dd43c5411d8b6e32bc1d285ab1b2e12b42b085af007207b43d7878f0eee01bc6b4800b023a3464026940e823b010c08e436d9b2e16dc2b082a719020db402180f1276605146574db19ab6365c2b08db1190137264008db5911217ea6cbc5b71b2e35b4a248db51aca11746ad4d978b6e117c23c8d971ac936d62db94491aca118422d80771fb64f446674db1808e0e7c9a54d97a89a34626b4c5490a960e2491d839300a201ba6afc1811ab1352614d94129a5707dc67ad1b50ee5338e07e8c3b8092049a61ac047269507d602a85cf000e07da0a3cd1900ee38042a3944d028e351466693dd28b61c0469d8d371a92165c1ef8463069a1ff48da883328ca34bc1508d2b0b6e07d439981b5169a060417c434f811208420fad19f1a560ab40fa41479a3238040a3834f186a516c3808dc9008e5134709859928e2386c22e83530ffa46d40c087011fb61ccc0da8db104fa365c150919f05f20ab42f18089042207d46b44c359a3201dc81c8cf4869f051c70085991a3201dc2a38ce328c64f7461a834f246236d4023846306a61ff48da81811abe368c13e8d8f042e467c6ba82ad0bc602240fa8210986b151c9ee85171c021664a268dbd28ce011c1a887fd236a38040c0944d0e6606d46d5827d1b2a0a848cf82f9055a178c0448d65042216dc0fac23303e90d3e2788ce30a8a15242a39471289e0ed461d8c351bea12ec6dd8d63197a0f7c1a7544f88c651b2671cd19289a01dc94783fb28b6338c677944f28e31b2c932546f8ef22042a36c45b1b89509e23183df1eb1051e70085991a32513403b8547284e011c0a381ed27ba1ebc402835106a61c04a3384631bf5513e678845b289d4e4e01c8055272550a6a369429151951b625c84d31515509e68c807728da509c66f546da8b636eaa33ce1307be378aa31c14719bd509e68c807728b633aa9c8c5a70d090d8e2d4804b06c549ee2a3854b01160f6a8adc04b06c9453e2a3854b07fa488a669ccd328a6338a81cc14728b2337a75ec1e10b26456a6f3c149252e0cb26eccde709e238526cfd4491a3501de03b8d40962b)) (q (ReplayFast.packedGroup 6 0x532a790c747097251ec6ad48b99e42447445c83f107da447aaafc4bd1d65557602d81f8aab704340a45065a0ca163aa20d44126e555661448faeaaaf147c2425555839e155aaa9c10908ad0e1e1c38060a6df4db49b784d5099a30baaa8d12322de0f848a9554f86fa0182aa6c7452a2d552e1ca940aa9931cfc39e8101299155262c185890c55544e1a19512aa8f435c13e9030aa8b3fec85d8285220d324664895472a8a2beaaa3c4d309823232aa2c4b915e5550e24983aeaa8316f41c8553f9ede0a1c7f9553d8cb609d2a89c3452a2654ee063842aa28f1d1c3a48c16a1e70a147c540c5818a0182743cea1228e0e748b64e819d0e0e7c1d28e809d0f43cc1d08e86aa73442c87883a31d0954de26684c118592b365618ac509662b3225ec4bd097e13542658c7a897b12f457684b115e954d67509123074645b2a99cb9b1e4d54c62de8388aa5715cca9553f98e92071c9fc552f9f463eb41f08f96a9e31f3c3f85375a9e22b52793d3751e4d2ea6096812b17511c56a818714aa5b454c8919161284e45aaa94c0fd2a5154ae2ba862aaa534e2c2c58274aa271604a8955278bca0f5a043c087010a0702a92c015002e034aa91c05d071954862f38210aa3f02440e05333898a4cca572c4b915c9547613b82c0a6df4dbc64284cb188151e626984cd180d04a609482c08d7751e435d551b8bce083a4aec5e712b9546642287f6aa2f04b43459496aa0b0ee48ac5497899a541265ac12b0d1a525a1d5ccb507555456011838ca9c314dc9ec52dd8afe161431548798a864b7436b8878a37b04ac34691bca9671f64a70545f85ea517c17b416382c608423c3d4b30f0d13e627c93b8aa27161c315551186f2128a133c15b0616099c17b550f8bce0d3aa86c7310e520c4c385487990a221e2a85c73f0e7a05b4092938b038154262ee86089adb18946b655078696448aa82c1170cda46f2a81c3470686128aa80c28d207953fe1438feca9fb131c0968d5526e611b4a4554fb8dae055427f4715a35a12a235fc6590d091aee35f87150d7553e606981c0a6671d1c336851f266553de2968512a9eb0c3c38554e38952538c25154f3811a0842a78cc2309aa317a415d2dd10564c922a8c1c9025615423cec7e10f3953be2198cdca6674ccc2a754ed8a721c3aa75c531258146f68de86b8a9d31d1c2ab54e7804e0084069528d89b6157a2a8d28d0aa13fc685583a3212d07660ec92c29fb704c42474f379fb63cdc7f89044a94f20e48188f65050e3faaa37c057277251bc0364e439c86529aa72ce391e860e8c7914ff1850e0a3c7f8515f901e457aa4dd49b187e135464a51bba37640b26d4c1d11b51538e09a84569d17009c0ac8e8aa37746ec80453eb82564faa3b2c7750ec9538612c93eaa9bf144c286816124b55376181948ca9b74a5c48954d98d161242a6bc74b0aad535628e8c129edb1d2c2a74f379fb63db2319c5c90c653ace79b8eb2a9a7397480483a3205947be8f7806a8c67133c31954d18b6a4c6263cc4bb18f1533e0238354a99b1d9c09e46338e9618cc2ab54cb86f218aa5bccb790291532608281c0a5171d2c945415f82ce057c22b54c7923e07b2a62cea722f20e748a654c3811239baa60c397213d52fe23490a4a97b1cc439494bb861e1c3a8afc5bb22bd52e60d387b4a2970e6c8a5549d820a5272a5bccf51c6552d608184569c87390c72982831cfd33ce398872919e552ce3ec93eaa96303bc4624c91992a2bfc25d8c90a95f410c73183a3202512f625e84c915c952b62038360a8bb1d1ca2e54ab8a5a1c228cbd19715fe321c2638c94a8ff2af460c84c71815333ea3f902520260f7c81f46b588fa1ad466754a98b6e38cc003c0070b99529e7218e64a94b138416a54a39812523464154a196ba52345cb549f8cda045c2668fbea32f465c57d84c515d5465e26984cd19053ace75991971d2152761738276a93713442698c42a6db4dbc9b654998392134c346812b0e8e155c43294978f2a1f6445693eb02920a1c35c4d2b9a5601b2a4ac1171475524e346812b23ed52463a381c909a6155aa47c3e111294a2e268928a901f1edc40791f2a91b073ca43548ba51a155aa44c0fd04e9521e3a793132681521692b806c88b3040c22c545d899e51742ab54838d9613b2a40c68d0d7951fea3f900f07ca401aa3fc3e107d6408aa3ec03b00da48be9178894a8f749bc2ab5479915a2242319c867112618caa3bc805087d51d604480aea8e700ec1d1946d80aa38cca33ccf500d951960e88188a8c71924a30c0ef04c94bf697e835084c703bc131545f812208428ecc46d23b14af6a2492bca7f313049fc47dd8a821f729bdc4b926f54b960e292e49b2f118c6cb4d5d8a3235722dcc2850b714d8e0e29362a527075494952d583964b52647d271191d355625c8d54a8ab0104a2a4c9788ce325a667c597199d47b619091eca82b0104a0a53e5863a4f929b7c4d326dd4c960609324a5bb055496e544f83964c3a951c1cd2545230e29e88c29607011c581444d8d4211329e1c2a727850f3e29783ce841314b410452f98a5e4be245bc339116d46a62a391a8a89716d42db9066887f165c21f4d5988da3562a1ac3a108ee0d4aa16c50307b12e6e3548b9aa81f196c14e8684a7d71a3415b53b38a56289a9d4c15d0a21156e0ea855aa68b) (q (ReplayFast.packedGroup 6 0x4cd21ddc33f0775323e1a191d298f7542ca6b434d8bf647841a64ae5991e2b9463d8c8495cb3ca45724fd79fe64fa47a28219205d3bfe7eb8efeaa2717941e9501ba086406c7ab4fd78452087c1128ed89dff3f5c76e821b1dfd3f5e1138fd6aa1f3cfc8a983e3224531e6463906108ee11747db485798f2320a400c52110ae2002a37c3df1e6551a610c908ca80f16940239406a8cf11b479252a59dae08747e54fc7a30a11ac7e34e71a54a39c47b852a588d212047b3495d92ba4a928a2d165228a0e7474f53e99fe642b27b6c74b28d23db29eccaaf09762fb263ccc7915d64b3e2578af298f3131c63c52758e9649d431b511da23a55f2965ccdd09cd3fce7f9821b259d3fce7f98ee4a13716641ce80571e5d3f5e11082291fad38b69658e2c92bb257484d52cb8442089c72a52a5a1623d3c10c903aa503124c0854e819d0254e28f8d11d25594546a959508a28355b45f1511da536558287ac08327d1428611182171de1427e78c8ffd0432423a826d2811c313abe23d84631d5d409602a94669ed740d47b5846d20813fc62d090449fcb16742cb90429ec716642cf85a52281394e81783e1203d391e7b18e471c9611a47294f639ec612042358eae9ec73a542368e8e9ce311ac81b4cf38c9219da563d00b1ec611b480a4aa395922ab45518a73254a2b1a61bcc37096a2b22548c6830cfa1862319d565184d18ae7f88e6e86eb3a0c88183a321d909ae54893d90c662a441ba9571049609543158cf306ae03541358e709c5b38b410d8e2a84d7532c1c9827b076616f41358fe52007089c7f9c2211fb93f96772821b1c5a3cc410d8ef09ce318cc54883752ae2092c12a862b19e60fe41ab80d529960e4c1d985bd04d640747388ff3204a410c7f28595043a411c3829002a04b166480dc219216d3fce77685991ead39c613d8e712036086410e8ff30546400a80dcfe51cc2413a7f9c03503c201e410c821d1faa40947b7900300aa0cf414c806d2abe3fca738ceed1df2398602a8f2e84d707942f3820f04d6163a679c3ad1cc210424aec21b259518ae31982d125d6132412a824b2ae22a44319837504f60354a89895d0c56406c73895210bce083c00b830d19e60d92738ce71209a426e77382211fbd4136798904c9ce338ec1108e709e630154798504da09a086477b501ba31641ec81d8eb5159b01542cc8f2e8c573a1c79f85bd22de088456681e50bce083c315830d2a1d2576208895d296939862de8e61242d3cc62cf8f2f807247c40f64f018846485a770d0132136085c87a4e73842e44321bac2d106e919c632386708ccb1994aa94e61884610423bac59f03d90dd63198a9125d613b4ab8956704960954a8984e709120e4c13d80d50e6e44741ac83a9095630e406180c72a4255249c580ff1d863cc41ba87751c7b38e472e82191cdd1dd6a378e3d1cc23f4402a87749cc3086484e4e3d9e02086c77043759e5e0dd47398e61043238f2797d01b213e0864797437580ae0dd2798d1511e6251bc80ece631cea086471f4f31a142407410c8f30a2a3420c75f915100b60dd288ed11d0bca1042ab8c0ab0c651dd603687750f52217c80b437580da1dcc3ba87630f520dd42b081ed2059557e077876493c3015c02a9066897b12f44f0550f8e621ca43858cf30cfa35b2319c2d10c65542e3a58cc88c670954125951304aa092c31981b1035206dc06380e32a920c4c8cc81890246542a9ecc7310e524f62a3fc30d05f144e691291388c670c4c3195299aa1e317a4ddc74b253118ce4dd863315221cc4394870b0e1e0744a3f80e6aa6f071cabe547f83a20954125873f0e7a4f4405480a502e20704a3f9549235a139c1d6805f2a8151fe310911ca8f351fca3c9574aa1f2b542668c4e9e3b3c741139000aa1b538478a9507844e3feaa70cf45220a087485654b59e7e429c10c902893772a444dd543b8206114a118c5f904614a662fc9298a73307f499046338c6630e28dfd4d70b92332261cc1d101cd2eae2e48638959b089c7ef49e1959a54dc61984b5187126ee398872929c118ce12a824b04a22a4439f87310e7a1ca407293030c6654acaa491bf2a1a19a427684c9062602a4052870f0a2e05c40e091ad235654c4aaf89bb13c2073c0e38ac893c327845d5943b188126ee5ed8be50bf245ba319d3030496543c12a825115221cc4394860b0c4252d4341867d273255dc6b684ed09920c4c38785171376541cab8898512fe24144d181c90bf218ca4ddd535117e26eaa5aca912a194dbe39f873d29693ece7d984691f3913269b6936f15922ba42648afcaafb1d341975575aaea2ae2abdcf6d24db49b431a5579a626480aab8cc172ae23062abbc30d02c609ac0f38d6c84d70c341358162aaeb1314559550797ea2f9ca838c0aaae74dbc9b68ab8aae32c845f18bbf0b9207f4855556f839255b63a59298aac7088c79f4a9186260744ab180ab0a722a42ab1c2550bba1824398872906261a0c386824b04aa54ac063857703a20b1491a834f03064cc4ab14c7b98f612ec576556b8b6e4c62a1dc7490d1a50ea88ec3af076a447427352719e5249c4572cae515d155a688e83ae82c749cc0b1925eaacf069c0db80e6aacb134c55f5563a9920aaaab0c74d0c6d532e1a1834107595326a648278a8f709e4155511f87ea208c431511d8b7a) (ReplayFast.packedGroup 6 0xa147c356258306156a084d5b50212475ab11c75b26f158862638c8cac3f04d4b08561d8cb2115a809c08d011e17ba7b1cf631fca404c2c99010ac3719ec33f858e9e9b1d5c7a6561984220834b0bc5eb05ed58562df869d0721584e1c8857d07b53df67be8676ac231a7425353f788064fdab07c0c701860f5ab06c64904c930d62cb85b725f92ace3918ab2905b169461a435b86c20d6c1af436b817212dc1b5882d2b09582ea348ffaac1314e420b56078eb613740eb54e9839a53a258ac3a3162a10fab02c3792b99580e92b85ce8a0f17a428383d8ac0302542f68210a18b197422b4a358a0e28d26e5cdcb0f5d3e5628184569f070a14145828f1f053e367c68283051243127c6cf9504fa3e32affd2a901b553b63ab831129d94fbe10680cb27dd57f60c693d1031157ee0748456a82b11eca0a52ef8fee20bc30880b925de02e43fb87f50f06224c06e9377013217c420953278a924c9aafcc65f04f156d609d86a905814d0e3b38126a56307440c64199818e4ac41bc9567075a0ff4a9d40db81b6066407044fb8e8a1fcc3fa88ad112613ec35e479b863604ac3cd45018aaa4d44280526d8e360b82920c6df24852a66936923e8e471c8c12889fe8e47094c39182c915312bb63a5934295cf05748f08531242206340c78aa7880656d2391caeb0e460b4c576472386360c443ab87450d1a092453b8613154e49043e187c7111e18dc2f885f924222b3c57385390a7e1c3c3688722954f07ec0fe9331154d57de29c9098aa3f0834046951eabeb13442ab4cc98e963324ac255f38e964c6cac255edabda3d1aaf8c66519b957be4c48985006118ee0e3863aa47348e480f55eda2560fbc8be54cda99a0702af5c40f2ae2105a7f8c5971fe157a61f7902eabcf079412355e5a67e06226e3cdc703ed578e0e381cb140957860f080790ec150862d194212849577e4fb89f904b627d2aeec0f108da111e3238446a40b5614902957cabb7474c0ad924d19c60632428c0b725fd20fe428883eabb30c943138740abab181432045598eaa14a42ac416582ca5752974c52d25d1575e3a9864087a31b842c783d10a251b9e0b386e705ed470634e84df238157061a285a72b8157560b08030a46b074491a55d386f6189421755d1885210ac39b81b7095514560b385148dc31b84372858eab9f168c232828b28495736063842eab9701341b252458b424912ae4c4930a0650b42c28450ab8f03fc2968452ab8b216429155c38d6631aaae0c5e10b1d56fe02083c1102e0d42adec63d0e8132262a1853f0a8214f4644837918dd4196ad490650a4156ee3ac8640ab731d64adbc69d0d9d56d60458049015d56ce04580aeab630a3c99a43c18a8614fc1e045218a7e14f4290524588d20d4c92295af8a7e15043238440ab5b008492d55ab810a022c3dc55a98a8614fc2eb83be86df150c2a0836e878301ec1e055a7a48a14fc2a080f1088541968e7885486af0d041ab90648ebb1d748e255a580ae0dc21e2c5d707894a9e01a806c8f0f535c953849081d703b407580ef0f0d4fbea8d93ef0f71568e33d867f1ad95306191869f0e810d7604a835ca1330c4c3884029803600a4057509587465302736d09521320e7473644a98d4a12a295cc2ed2571568632f82728cbb198432e8740a0171194805503588d240d2acfc3ed087d567632b86550e8151063a49441065d566e091812524f9491e0609246aaf31d3cabc55998e3e1af2acbc74d2af3073cabc55958d361a642c75593865e067c3f9879525e54d8e0e5863b26c556463a781cd0c760522ac7c5e31ad14e260e59388ab1b1a741bc91c1036e10ba9c4d38901bd097612e82b6ab1704b43458749065e1fcc3ca8841115a244c9bf846d0d71536609684c129b1562626d83790765561e12b955381a218a4aa952f3838a4bca94bd2972af9538e36e86d90e5e137c6b2867f29c60dfc90c55858e964e02a1cc7472872356aac1c7510e114f961bc93608d6f1d149c0886510ce22b444986b709f71c7c31c448f8c2e0c7429f87f30fee1fbc42093e510e613ec247558183a25194383818aaaff19ec6b24073831602640f840718d3a12a2000c073000201c2abbc30b26cd55d609280ad032155c62f083daaacb16fc3a0555f8b520d928c2c46308f64612aa9c42d2496091aaa4c1cb23e11aee2e486bb17554c3698682c0aa7315cc1b2551580ba0e2a196c1cb0659360e0e5874d1b060cb25d5c7451755542e456877ea9d74e2406e547f8cb211428d0d1a106060bfc5a451a1a3422d527e3cfc722854d5629a855aa5a3160ca8a52ab8c2247c28dfc6110235400605c939e94cf087c8004a65809a0d8251ac5e907a5283e36e8a0f14ce4b441698a3e941f1b749688a3f04a61b749688a3f141e0b345104a2d8e8a46fa507c6dd25a228fc5328745141e184c36f86d10592280c51a8319145a1a3412d93eb0fb61f643e3887503424aaa989c749039e480c2679312832b0bfc0fe874d0c26065411d8199033a4d520cac7c50f861f843f782e3032a4ab23e4d321264620bc3e452d1864e1cc439281218c82095a08dc74d25a20caa002c121000a046aa1ac037286935662d18d589fcb16947f253e98dbe51fa8a3c745228d4b6e30b92daa5af1a8496b53358072217a8f0c6dd29d5113609a844c879f1b941e751d3861e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c180896e80b720ac734894d1b7e258c02d858b005e09d41a391d3235225bc4dc81550f3a4742488c02f10560074734894d00a6591c4db8909024e26d408b8911086a4adc4dc4e5f9056397a734c2d100a5397e12689c29c5b20cc64b4dcd8a3e22fa6e1c7590d9d36fe1658052933b1a5c4ce4d8d85fe521a5cace2d20392e46398870c95db0d041a190951cd9014e415805292d700ec4b54053a6060ef4276805293e71a3435c49eb813e4d324f3c5f92a09277e397870c90f30c643a288788ecb1d9403748798c2221e24e2d0a1254926860e694e9013e4d4a4cec4351fb526268e68dcc92373e5c2348fae92230d1c7d2490d8392522a46fc30724e52326844828521691ed60e695f28b0304b4489430b86162e4202dc317063a016a2bcc3bd00a51456230912e887b116c7cc443195da225a1dec3bd086210f448484b1121910f625a84bf136910c625694ca877b0ef44ef84ad0b1615e42c385811222132ca6589b6877b0ef4256898906860d1c25295031236069c39384310f6a27ca218c4c713cd0ef61de84d3098a24321dec3bd123213344f143bd895a540c3938343068e52e42524373836a1d021a2c2271ff9016603e8058866f004c41083c6847b0a2c1448fbe80b70dac495405386820d0c7598053058a532c4b1805300b60b4416689c5004a242434681c70e9204ac19787f30f2a22b448986b9090226d202dc3411d220d0c88c8057068e44b46df8dc300a609eca6582c505a20b348068963138a0094484913720c600e4095868d0e92071c84d885f065e1e9c3f98763236a20cc3ca88ad10d64ee471989130d7202e4247958b01d6111a029d4cb129a014c02d8343068e33744db82cb0592271401289090e92071ca8b89b480b70d044a6858b005e258c13a823d2191014ea65894d0b1600bc029805b12c609d47f6823d84b6474c4b7405ba996014c1a3903300b611a44da405b868e40cc1a2899c80a7532c4a68053049a094c12a892b004a237c181823d00b6185c4f589b0847b094c012825511be072c194405b816e00943fb87ef0f061f0c11d8219289d014ea65894d1386014c218836b049626c418188df20021844113811a80a7532c4e1805b06860d1c19b8cdd136e25342d2892b0c260dcc46f8251004a2424181874d038e04b41948de70fde045c3e1940100aa014c11e4373a99624ac4e180d504ae24240e295f3246e26fa19bc58b005e007413a8337024e0d1c86c8f87068b11ac4da433792c6253412d896f0b1600bc13a91d280b7532c4a6858b005e0d141a38eab1d3a397c02d896304ea363473c828504b63adc28a84f10e0a3ac202dce5f0b4a2684a65894d00b639e414282831339016ea658343068e33744db83451d3a3aac74c88c90b1600bc19b82771cd20b5c02d8515087a10d41a987fd0ec61d841de8372934300ec0238e5e933b0d0c1a38cdd05960b244db89c5004a4fe448449918b3a523a4b5d22f00dd16ee2dd955c92533efc235918091bb1cbc385482b86860d041d7402591ba00bc012802b003a24a441595ef12d600ac1a08539015657aa4b5c52d172924a61a183452a7520ae1a3882b23522672415d303132226841b589290a360ee4415896b266207ec3e448dd86d6095c012801d005e00ac46e95ef0a72009400e802f00562374af786051d3d23767c1930311ba268263cc4ad18f1237646e81cd06d624a41a28347013e4c3c96f877d03fa20a44b5932523113e360e680dc9f0727ac4c84555839a4c7c2aa4e9f86820d1420649eb86860d14b1f436b84960daa4d5cf831f19269e0e692748a2b0d141a3896f0a2a26e24b3c343068e04ac096896719ba27aa4ccc3e122a90dae124836a932b1844ab649898d3a540a4c0c22926990dae1268e9f13120dac4c08999069626521b5c36b1d3e26242188991134e184446e89ab257e225c99e52bf817220bc95f83b9133a4ade2958b9493571d144d58a2d89c2532a4ccc989134e15e42c383410c1217e4894436b9d3e262446e84311322269c1a089a10e960dac2fc92b686d723740e6861113020dac4d58907899e28b21b5c8dd13020dac4cc874b0c220d0434e9503120e12b403492e524aa0f8c7464e9f91ba3a7c1a08343075e260403489069d3f269cb1e874b1d3e2682b1ec8dd134e10c44c8861101720d041a296411342591429980df0f06225cb1e8636ac8359044ce80b92c853a7e2998e9eac8f1a7426e9502ac8b07144834e9f86820d1c7468e9f1d46118c4ca5643839a037c3c08867247e14644ca5641868a4782218c6290861462628a899c88630d0c1a280d1086145fe0d781a7031944d61a183411c2542ce1a183450c3a10c281fd17f226a11a48c44713a1661c4c81f50b3842e08948594b9582ba2e52b1fc61d08514b7e9a692df2641279e26984bb2c7e279c34e89deac7f12b425d950313bd3f860688fe0ac7b17c4206563b849a0842b1cc28b1fd958de9a391feac6b055c091818c8cc3198422855b989be56e2b19d2ed14ca062a2e2c68b26fe171435c5631899e130c6054ff59fea0a2c7c64ff59fea3dc41408f5e9feb09fc1468ff4ac5f1bec3778740ac5b58b426a84cf151958b65b484d3150558ae0e481cf157558a6891917109023e9ab08cfaf08d645a2a01c34306fe500cb0845dd8bba177c3a054f9810e53e2b13cfbf1ed2) (ReplayFast.packedGroup 6 0x7144948945058625a4ac58974925307140f381e524e62496a4b8974920720fc0f381e524e6235c0e2873d04a625a419787f3196a162c4a2483f83ce079493984ad09a64f4c4bc473d83ce079493980e10e7a1d5c41f88d712f602dc30982d312fa24043a281c511f625c4962897909a61ed247dc09f0bf247d241fc73d059a0c0439e875703a62b9c070831d11a225644a980b70c2614fc0aa86d705a60b2410388fb107e2502478c74b1255239e98184e691bf134ca48858b10c923561668256919f15740d382c0915f09f47b941298a7a038418e81e70e9e4d043fb87ef034604a44394897a68209444b4473d81c218e611982568b0709544e842b38fde1f0c3fb831d016e072c45782b30345107e0ea85350eb61572094c68702510bd68248fcd0436416216ec1d32671082604f898481c30bd410480e1049609240f388d9049a23c416e91d311ad0b7646788e30c221d3c0e7853d03ce0bfc6c692f5268247c428b87f30fee1fbc2f887d9105e1f7c16e88d52b6a239c25d88ca85bb233c47182dd016206740cf95e70e521cc4387831311be234216ec41f05ba0edc18991e111a2474447442dd8636079c0f290bb211a0b7482a40e181c20bd410488cf049a09244d1898d017218440e681e50c7217c42fc8ff3130a026429c80dd124a1df441485828c7302e4308874b039a18dc93a8897105e160e20f83b723c2266c179c5191325038617a820905e624b449981cd0e9e233c06a92f52682521c25689290fea224c3fb87830a2e0c94011858303ca24dc05895e70c161ca439e873123e218e42f885f91fe61c3c4e3809902de03840bd83a5038226bc1d98391094246a44814937839a1d3c06a92f52682521c25689290fea224c3fb87830a2e07949cf80df260a02644e38fd71fe618d41d289af076a0fec8f08903920614644ea493385fe0bca496c2d7064e24b412687e301721d3c0f289332c164e72499c0b90e9e079c0f2939d01323f5c381831312b2529c497c02d0036049a179c20905ea0bcc12681e723a625ea496c8cf049a2772179c74f039a233c0f382f325ea4d04a4384ad1252474c4b949298fee20bc28b90011b064aac9778d6b07e20da41d989ac85e7233c17d82f312e607944939309043e08947ee492783ca08741118fdc85eb0bd410488cf13b209344f782490496267c476892705f60bfc1798978924f072c30881e52002400c8f842dd85b60ac616e82af056247da492c1e5124745d48158921843642a2472c51f11c924763a995d4921302e49c4490391ca4bbc4e948f5839655f23f1c9a305fe25ea17ac755258a1f8a179c1e703ca0bcc17a81b10e62579a469c1cb25551f8e104824b041200a412687e2919f034431495e691770c6436b8155107f07143a29492861b20fc45d420984120c3449d875525262422104c209119e1f8e2c4857b0c12234a186c7e3124e0824496830d11e9233e104892d061a1f8c49388cf127623d697a851f1265233e48488cf0e0e289a467c8d304120954014420991ea233c49e830d0fc6249c49083290fea224c0f391d3041217c4481892f25ee561a481c6112ac1082610488d383ca3f5a467c9090626247418687e3124e248419487f30f2a079c9a7893b0e9e24cc26381170b02379c49b812b11a5082648187e3124e02ac467830d12422424189891d06521fbc3ef87f70f06079c8e9892502de02649a6892f041224e48e889232b6a24dc6ae893292431f8c49381c711e9242649089090af6162449480ab04aa1822494c30d03ca582c494493f8c22073c8f84929861a3c52490c909061a1f8c12b88cf0c0a24b4014891b813e3c5248cd4691e2924261868ffb061a242410d910492130794846830d8fc6249c17f8303124a0c3448e4903a60624ea47ed1111ffe0a1485f48f98dba1c32469d5b512451f8e18888d3059a24743f1875712720ccc1288ae691a7234c49282cd060224723f1c8d3124a0b4c164893f11ea248c12d91d10fc64faa46fc25b24da0ada469c1e703ca237a186c1e703ca0c3493948cd8c46091a463c4c32b2d1b1e0e484c70aad1b0600e81a501524cfa2c5c68d02561e543ec88ad02924fac35c810d26f9161e188924285ef0bdc17985eb069d160625d85808af31b0436387408acf159c6e4445b861e06321dec5b70b32173a1a1c04506850dae39b87290d9d0d1e02280f106874a741a94341a0c2231c63c892886572da445f8b4e80b711d422f912e80a711c4237845b226500ae0d28188804b071c94b8912803b15e4015801d00b6014c1de82d305960b4401288d311fa250c3a681c5240a4d8c4ab84e1129900ae00e805b00a60ef4015858706820d0c12880250496084416582d1065623f449089430fe6071c309812b0f2a052c1a383af12990d1e02d8341068646ec576821b22390cae02d874d003a0cacabe82ff038e240c47e86df2aed00be2d08352803b00740178919077a5374012805b06d623e43da8251119900be00e858b00b60ef43a694dd0606071c4b38de7022e278a00ec053145a15e400e802f04f6049c89a8909136a045c0298341068e3e94365891a9257073498849118e962432415c74d26c5162e01282d300a5016e89a882b121220ac4e18e5f1256016c05880c1216626c202dc82b122226fc29e802f1cd225346df89630b1609d409581c923a6)) (q (ReplayFast.packedGroup 6 0x37841ef8dbb0fe202fc6f083e7279e33aa450c777145902fea0c80be903301546b1480b862606323fdc01528611fc605f8e0707ca378205fc5470a96488c05f87f11b9e0fc466f47f187d60fb467e44c38986132c56a47e38c7e56f23b4d53f051e43ca251c6010c0e27121cdc39b14ee134c59d439b898a131c53f422d899a131c639422b93124ee2104c5a5008e11a47be41b38b4211ec1f58769114104a62518135094900a601482f302520c4c4684129805204a417981b304120cc44a4420984121d3c981895484130bcc17d832d0fde1f7c07080b705e60bec187894526be254c97d9305129d06ce18982f280530e6c12982f3061e03841cd875303660bcc17d9303005207f446b89690fc625e20edc74f273900a61cd8753036604a430e81db04122474014420983ce079477e8f0b050a3b620d9c39b04a60e6c09491c503660e6c0ed85f126061814104822b013e2732115c2f3061e038405b82fb03ca4d043f787f10f861f7c3df809f12e207f4116823b0e3a0b7c14290ae83670e6c0ed82f305f603840f381e504a623643a981b3061e4c0c302870711ae23b447081fd0456239446441b391b206cc46c81db05e60bec19487ef0fbe038411982f3061e235c9af88e9141e14c438447e18dba52aa3e4c221208d1f168da887d1db60ab4a1f4639825a379a2c6d5b505a9076e13d858d0af61a140ed839a8b773ee48ca8f9c89170b4c12b439b81c208cc17982b38662095a0edc12905e61d6438191c48367071c465412985e60c4407081290c5a18e20a8c12b025a16ea094c12904a606ca094c1b326060bcc17d80e10252238c47688d926821fdc4179323076e0bcc070830f23c2235c9a488e882530bcc070881902522764187897903fa1f2499083b70f8a47843f0935f13d904a607080b705e60bec0f2874f25aa02640949305138e18147eb412981c20bcc17d874f25aa4d043fb87830ff600d43f787c3105e4bd4a46861726464b6c990924707ce01ec09484f5101504a61cd8057067a0bcc17d93410ff21d3c0e6853d01c202dc18e81db1136122c8f98811101a004c40d93d502a2146409482b312c9206617982fb01c22634187896903fa1f2499083b70f8a47843f0935d1335202e99192db2642491c1cd93d5104220643bc880b27ea12ec8f941b3a60627744f782f305f60384188830f134625ec9a081fd19f101ce0d981ab00e514be297815d1b05372602f91ca9b7f1c949ab445b82b6116a6c1c1d1245535b69ee83d90bd21c3a2c4c6110b1131e69c1886c970340141438fe895db033c0184a91833e052a0afc15f24bd128e2518b9b0d4209d2407c6dd0e15174e08b84b5025a536c19445d1809a4eaa2ddc80f0b7515862e985610ba128b601b9442896716f4ab2419789661a2c28c8435032e230a2e2c4cd086a1712186c30d1339007600e961a87a300741e846e1803a1b820b2c01d02c9278e00e95e493ab007490f49d3803a4cfa4e8c01d29c5271600e959493870074acd49bf803a568a4dcc01d152126de00e8d6c936b00749c549b1803a48024d7c01d1ea526a600e92828c33007430c499f803a48f20c9c01d0325265e00e9218932700748d54985803a46b2018c01d0061163e00e858e92fb50a410349778eb247124bac21b044e3bc24b9ced704423f2a4b7d04f04323be244bc8970821259e28895ea92c718f431f837383660dca4b0c4e70765257e0e5832e80b711c402d495985f63fd24abc1c92be925361f195be84bb073c902412f825e09724a1c4df2b1925063a79554927b1b74a7b493b8b42505249cc5a51fe124de0e795e292671a64abf492d81124ae2495c01d0466038493e49298636524a493c1c929f924960f395289237196495e47dd86361f72482c74726f5240e067954e92031d24a404897882e14bc1ed47178b3a17ea179c0e10e2e07f40f282f3211920fe29c84128e7b05545c0471781c208cc38b873d04ae079c0f292730e7a25ec38b88d705920b4c166895f12fa24044a2812b0d1a1d140e289248e7b094c39e871703ca079c93982f32a1a00a49a789790132235c07089690fc71d3c96a473d83ce0794939871711ae0bcc3028029123625c238bc1e703ca49cc38b92eb12f21cf44bd874b01c2184c05582f31dfe18dc44c87f9112d1cf638b80ab05e60794302950c8e2f079c0f292730e2e4c0c4bc471781c2079c0f2927304aa25ec12889690c2625c417981cf0b1317e48f842f38e7a18b4070857b0b1207943f181fd05e6182490442f38e2e0bca3f1c2f30fc61c5e05587168fc71cf431681e703ca49cc2bd85890c1225c42fc81e5205e085c856473d85e6079c0f292730e7a09443f1473d84aa0bca38bc1e5124e1c5c7814713818e1ee2179c83f05fe24a4481883f0e7a1d4c0709303133e0c044a482d1120a26a426982f31342266c4c2860524210bce481873d2606267c0f2892b0c0a14e41798712925720fc0aa80e11252240c0fe9303133e073429e80b7063a079c0f28985125656d44b08029013e271497f82af1df924ae981899f132e35744c94929920620fc17f88d8907f1cf412981e703ca49cc41f897d12d20c0c1688944907f079c0f29273107e2402481c2530e7920fe39e81e703ca49cc41f874904a625a241fc1e703ca49cc46b890312be079c0f292732b6a25dc345812d107e) (q (ReplayFast.packedGroup 6 0x169497394ce817b076c6f080bf0ada076c2e280bd0a2e06d40d681bb03160f742a5945327ee49ec8a7858524c6093c6a082e101e235f410d8e1485c301142d294cf100e1e4408f828f1aae086c713424f9ba636f46ac8d36817f076c2e28517036a06b40dd818b289202fc233847d1bc6453c6de40bf8a2e06d40d681bb0316076c05e80bf0806378205fc517036a06b40dd818b017e171412780bd015602642a582e10c7235043998e07013218e42a5821b05f60c3c1888bbd14762fdc36b81550f3a0b8a170c1db0b8a093c05e8517036a06b40dd818b0156026405f82fb07ba15142a3854b14ba319c63e8527061e0c4442c8bd5180e222c36b815520020b8469d8d4f24f6453c2ea87171a6d076e6a085c509ea093c05e8517036a06b40dd818b0156026405f81db0f1a15141888b5b022e2ae23c6c5450f1a0bec0e587dd01724bc23eec2fb0a8a151c2a58c6f16fe0c3c1418bd32c6e0ca23c6ca23022e28120edc5c509ea093c05e8517036a06b40dd818b0156151c28c81db1442045c50141db8a32171412785470a96076c5be811715b9076e28b81b5035a06ec0c58099017e0bec05c81db0a32171412780bf0a8e1e3408b8ab7062202fa3c6c31116b113d605e8517036a06b40dd818b0156026405f85450a8e13d431c8c7c89eb171412780bd0a2e06d40d681bb031602ac04c80bf0a8a152c27a84f705c21ccc188878c8f3b1f943c1934c8f1b15242a58c0317ee2d5451d828f0506073405c87dd1e422e8c1658c0a8e670bec3a7873316f64b4c50e473385f60a0c9a087f70fde1e0c3ef91ff0e664d341878a328e670c3c5e842e185f629745c38283061e0c445ea8c0705c2072c9a383288c730bec2a3854b18ca296c05c831103b630122e2c1bb1a31093e05f82a5049d14ee0219318849f06ec68c824f006e010c656424f9c1a15b413d8517036a06b40dd818b017e02f41ee85c51b761024700853b0f1a1e3c3d688a30532093c4608d4f2b62330a29dc27b0a75171613d91df100e1e4429dc11f053214ea2b6c1bb0ada346229dc5490a8e03a42298c80849f190c323864924c636520ddc0bf034706044234113802e009c0934107838e18e205fc517035a06d40c6944d017a063c04c93950e661cac38785f10806181420480bf0a8e152c6f08dbb1bde13c42318c6518fe4c2452d40bf817a06d428b81ad031e1ccc395870f0812100c0c6944d0a8a151c6f08dbb1bde13c42318c7c817b17142a280bf017a202c5ba40bd8a8e15240dd942b017a151405f85c518b2041c2a581a324463764089821b044a14ec2788da3049e35d229dc5470a9250ac6d58d7d049f0b94044824d041906ee05e85170e661cac38485470a9251fc05e85450a8e02fc2e28c590376068e0d1824f28a6341c6a782211a59093e6ec8227022506ee05e85450a8e02fc2e28c590a96488c6ec8113044a06ec2788dab1b2a06041418d1a8377368c6c781810506344a0d1ccfd199a33bc10d84f119a502f605f85c5017a068c8e985450376093c5d741bb83761ce4160424f8a8a2f3c180825b0e0636220d1c0bd03460a84083824d0a2e06b40da870326622d340c741a38fe202f2089cd3b09e2351205ec545017e171456a87330e56145c38682fb0a8a151c05f85c518b2273c4e5854b1892152462a81070a7604b44688311061e2fc45e78317038e1b5c0aa879d165a093c089810f1196045c12c852723fe21543f280bd0345093e2a2854718b205540e383170a923154096854b189214ec5bc80b9049e2952468c5490a8a1ce42568dc318ad1e7618c80c10f3a4c1a405c517035a06d4471880a8b8b02fc2a488ed0a2e1ccc39581ad036a234438685c50319234618882fb017e151ca468bef0a322faa2e2c8e50d9623a2083c517017e234447085c50a9223a408386cb11ca23b69168ad1098e312a083c8d1289a145c05f88e10b8a0434399872b0a92151c384870d28ae0bec187810711da14645e68ad317de07246c648ed98a2312c5678beb0e9604b40e48de6820f014c08348e9a89a02fc28b87330e5615142a485470a96315c9328e0f11ca1c2470e941708ca3d646f248e5a89a383c2a3854b251e3714a138de52832514c911895c91c702fc28b87330e5615142a485470a960c4c387870d289a505ca2b868118ae49946e28e0f284e37922e2c7330e5615142a4854718aa316462e8bf10e9a2b544718b7506261c3462786690d02171462f48e38a8a2b540e3854918aa0c0c2e98c4e91c3234428b87330e56151c2a585870622505c464870d1a024a3c6f08def284e36ea46cc12d1219234628b81b5035a062c46c873311a21cac28b87090a8e152c9118d13017e238462d84f11b3d2386399872b0a2e1c3c3848d0505f634942c3830f0a8e152c9118d13013202fc10d8d0901120834a248d1b09e2311c5f790010496294a46cc8d10a2e2364399872b0a92151ca3f870891b323642a380bf11c237ba46cc5470a96488c6f048d18a8e152c91180bf0a2e1ccc39585490be21fc438682fb06220c4c46888d728564f3c46c88e311c237a41478d3a91c7385c1478d4491c313c42338c4c91b3151c6898d1b284e344246bc8cb1a5234141428d0a91a315142a58b7716ea2dbc49f8b50919734bc6ce82831aa523262c285770c111fc628b81ad036a1c0c0c640bf817e) (ReplayFast.packedGroup 6 0x207e91c8ee4889f113c40f4dbb9e8e08648574db1864207026d6c2f3003a1c2a533ca67044a299c10d90929ac7358c7314dab807247ba6d1c72d0e7e19026cfc21b0c55001e2db80071db5358e6b18e749b3b475410d8225211925be4b78fd49b371c9c80c45f38be6314a6cac21b044e3c226c7cd8f1caa087c72c4d8f843608947354a6794ce3f8a6c6c39d215536267a2902f044644124b4cee712d23c626c1cee51afb089478a4d758aea0d926b1c2171d11355e73990b09aa742b410b91049a9f0db47d6426f84de163a6a3d05f07c241aa1a6c59d08f60d326a2d029028a3d926a0ce6f0436397260fc4bb183d34ee5ba8c7516a134de32490309a6717ac1e44965a21a259481d4d2f840e2a142698b749a5b2f145ef88e5185d34a677582211fc5273e02889cf038130865a8948d16e92f0e2fe8603132e337a591cc211646308c5ed934917850b7e0fe82de9a4f2abc5fa94d917d9349662788bf17d5346e5ed957918453466026955e9a2705dc0e04d1189a62e1a686c49f079117be2f7858e9a17024410946bd8e8a1af2684c65f0d09341e2658b8685d70bac3a04d05938a1b3a4eac0a513a9340630386010d4533f615d8274988f007c6234cf98cba496a1e6c3cd0f7133d6378838c99e712642734cf180a20e3a37fc1d103151bce37986fe99df537c2284ceb8bfa1d4c30186f119bf1a8c1e44c8f864a0f243548c8e99b70ebc1da84df2a8118e63a8863899a712b4a994129a3f204a2666cc0517d6146c6034cc388fa211a65ec847090249aa659d3270d4a163a4a9d62712a653fc81e426584ca2acc60184bb180d32b61bf85c084cb099426384b5181d32a667a806e994f07244fd4c8f864a12cc9144c8188d612047a54c798cba316e081925a98b33b2476a84691d991bfe37f83c88d4f4d84a28438d89660e32351c6a70d46163a54dc68d1535315e2f483c88d931b0c36483c8988f009c09e4c37850a3c3a175c2eb03812f860d881b712564a04914424f849e2f8a5e8c6f10dfa0f225e7c2d5179b1b1436683c8977b0754276411fa50a047a5d1c98527352e0636c858e96fb0ebc24d83b4823b1aac3c8407580ea04725bcc08905ee0832596c7510e152b0e0d88a5383520632519c17d02e20702507c5690b990d0e23b8145286a0d0c403800b0ef228b24f7c28f105926264c4910693db271423049dd8dea197a4ecc04b081202ba4e7c49b071527362cb92fc939701542db9410938f021c05749b181fa00c24d5c0e501c607024d1c9a31dda164c77549a38b32167c7ab499fac5a081a4cdc98509550db62d1836c894b2614252498d909a135a4c4c28f1f1d25ee147910e92f33cfc8b78227205115b62b6827492e30a2c13e90da90e317a41ed45098a120dca41bd16f044a40a2289c6e10a2515c63238c96801f166c2eb833d09e2191c4388571103620dc0074969844a25961118f4e92a7589c147828321c1253e7d390290506433a4a2c09307b123a6268957891cb0bfca4648e398f25242470c9ab17023d8246bc5a5299d234649582468c4306c4910919b0c4210ba465c3a3105922d62ca91b2914716849444263850e098a429c48110a63ab4017488b82d2070242ac4a7026a049a423c84710aa3edc23d8f9890ab118c2328fa0908f3ecc7e1481983a6056c183818890170f5c1ea85e90a211fc64e981c080a301446e444b380a212ca3f1c0510fc515e602885788fcb0144ad047dd80a253e22eec0510bb91e7602890c48f230144b17478d80a253323b3c05126851d06028951e8e730144afc473380a25762395c05128751c5e0288db0810f0144043465d80a2197232fc0512b3918e602894c08bab014470d45c580a247b22d9c0511a4d15b6028865e8a9701449ad454980a24da22a3c0511361040e028810289eb01448f144af80a222d2230c051133d11660288766879301443a041c180a20702171c0510cba1162132cab9095e2ad2104c42d079106fe0288dc90719059e3ad84dd2b6d051e028924b2c0217b404a81e500960ff490694750f66583c9c6816703a2323c9b040778c8e0822028cd41197a00e40a380771c02014493281bf07261ab498c41479bea051c65e41ad8ca209920a3c1ad05a21ab40a380770e561ce470086cf00a251242a28d4505c6051423084f48a8b00e498c44f580ee2a22170cc37095e131c562424f97c212ec55641a3985e30b425d8ac2828f0e9470040bd8afe1a1203bc077017a37ec0c28d19028e38341478d40828f02f46fd870500ef02f46fd8147196632b41448ca9030601dc6534147828e0b8405e8dfb0346093c03b8d1928e2060c678424f85c215142a48289285e36b20d1c2e10a8a1524a178d46828f380417080bd1bf6051c171810d0e0213d42c98d4e828f38041d282e11ac601440d1859909ea043412781470a8e173c43d91b51db60ab41128d9a8a8f15142a4927089eb38041d2881900a215142a48d19145a49c4b0142e19c1a0b8427a45278072507a27acd33051e093a170c0bd1bf60a2c14682e0888f009c10941a3834609fc13e82e3817a37ec170cd1900ee060c66641a384b2068c2d981a3021a096405e8dfb0e0a235a0d1c24f03463462127cd0d017a37ec03b818319b5003e1e2800f088d076e2d1828519e506ee32481b2836b17546b441ad8a8a152457240bf842a)))) (q (q (ReplayFast.packedGroup 6 0x51aa47eced511f925c613e89710516118c8654e6588f6118c81b4e579cca0a0472b4851863a2142871d29b0c69438613992dd0fc93f8e7f195469dab3b54820827d21c542f685e90e1050258e2870d0e104fa40f285ed10f217a0a147fe473b8e5e1cdc39d8cb2928b17844a24db19b6209d27e3c46522592626259858e851b26247389031051a3d922f4c5e924293ed60928f9f82ea271a3eec17d02e21f72223cfc724ee3ed42348f9e85e317ac17884470e7144660c29078a22f1d4c6df870a99030864a724c5998b23204a338f2aa1b701542db90daa227425ca5f90aea223086c7bf4db59b6a1eaa6c7d4f305d5263624c898c9ac7363c6b140cf8272033a879c4932a610e1e87690fb07c24412067c0cf070d34ce9e48d331ad13a6604783d8939b257c954944e8acf277437484b31e0d12de1a885671399093e1278e9909a212dc55a45f38be64a6426384c515b143be5fa8bf109a62aba86dd2590b99436632e845085c300541c741a385c2068a864c207098a133454650c5820209d25e4cbc917ce2394620420b8416091a860c509038142fe71a9509048d42ee71994730f6e027ca3b508fa66a247e48f8e32a07713bcafd4c238c52308a7efd02922de086c8534d579fbe355c112821b211d3f7e7ef903aa16b558c8144c2381a2091a319c63318453f9e0458870931b0f2425986aa8f933bbc3e48fe68cf3040413c467390061acc4c644b189622ba22b2c6790aca19ca3c5c78b000942ce11092cca1630224856c2412a4110c621886349fbf3f7c10f8ffca14300e41de80550b6e21ec44091b50eee07dc3da806c951712dc2688a8aa13f184cab65095820a0be2568c10104ed16ee2dd8ad09f7340a479f822321fd3ec626483449d2326dc2144ccbaafa0cbc8a38c9492cb259461745bb87263a4228acd611996011cab58cf6887b465428a8473087914568ca85150b753e6e7cd8fb108c63ee27abc2231ead3c7678e911292d3434c141902c92cb31d45ef434592ca0d144b45093a1760a0c7c7509188ce43ba738c28b2ab126264c48ffa958f39c4563504f8b3211162db84449d933b247f4d04f1fd1423623984711f5d36268168f43044e45e21a2c2290689360e6c48d83044e08a47fd5089a03e0fa48174d379a6e3faa835c5a323213bfe77f94e092b344ac14290c685cf0aec17381c091c3256447050638c525502830c35d0859413e1f6946e97972fac62785f311ca2f2a78dc1af1e3541260bf8173038140ce891882d2051408e0c082f2a03b1cec39686ce9d6705ec0b781c0998757c4273410182023aca1d5c4e7075532f66568996908f32f4423847f19851a7e34f86ce9f2712ec59948579f26215a80cca2313ea12ec50f4b8f972e2a3c25d8b8ea01b315c1e9500796d255e45a74f95a85a16147ca45098a1239b2801cad11a353ffea9e865b1b6304140808db104e53fd662b83d89fe74b7432f4c578bca315a7f8cb8718ea2d527f7c5e50bd22f32229c50308a53fa679183e722353f8e140828b1fd53e868938fa122ad3f6e49989af1cd13f2e2308bd105e53f0e39b87132c292b465688c229f7f17ac2f386c89ea71d447a986ce9f6f184c7b64fb38ea21c3266fc32319bd3e861f18f429f3b1d4468243d7aa4e0f5c1ea86e50d913e6682f8ef507c641aa756c53103213a465688e9115a9130e2618ead09a2313a7c9cf93259e2bea7c9c4b52c413e1e39787250d9d3e0e23191809cd31d447344f7d8c2655ba7b0c9b7085d3d66398842e9ea7169c37a85dd0c113ba6774828904fa3e22774d0c105063e4a771cee31dd2403c1f38ede9dd30f7c1f18ee89dc73b8c80383ed20453d3e0778dc69e37069c0c4434387420d0a0a3d3f1028d236625d88d8868f11ac1a340598676016278cc1c71df9278e17989e297474b445d14853808a214a4f9c74913e5397e3318e5e9e2f012ca564f098a060fe42ba83d9004e15dc22b4f078c0617f412a80290b1d0cde19e83369e0b500c0384dc783be371a77ec61322393bc618795da81d70c6c07549278e8e249a776c1cf287114ee2db853a9dcf512c2e64edda44a45ba2f7c255005217ba76cd10721da12047c740bf817e448a76ac28b05023fba764d1551e820f8c8924cc388ce330c8994eb3820a0702756c4c3159d3aae17989b49d3f09c496b82729d3b445c7c88ffd050642f274ccab9097e303a748c4bf18a939d6b188be7098a2f7a739c985094d17be30c85ee997b49ac65e9279108d39b6081879c983f3a8c89283a322e52b4660f84b709a22b4260fcc1f157d26a630187531352265c9934cb399660f22735c7530e1d39a64e28d050dd20f2272fc2e904e5395604983d49c4f029405480309c3b0ba414c87169c3704e44ea4e17930a26aa70ac36925b5383e1b494d89c1b1cc43874e07824604940184e0183a202ac0734dfba72a02ac0d24df7aabe368a6fac16f1355174e0e385d29bdf16544e54de9873a39720b2c1650a1d379e11182171e0d35be9e38d6e8d830bcc360818c9bcb0dd4a6982170c55378e8488f1b04323ffa03bcf131e3e3c5c03b8edc9bc3427c6f08f05042e3b9a6f0c21d04463f7a6b7cd3119b208646b74dd9804e38626e9c0ab0dff069437f4dcfa62e217a6e4cf230432425a669c4ad0766334a6e2c3ed1bed370e35285c09b7b163c656c6a51959) (ReplayFast.packedGroup 6 0x9ec9fd88c90726091c89881b11c32124c24c93e90f2209e4423943321963b0c03b48f9864a095a45dd13104ad21e62f192c729e643140b1410584ea09cc082924e904f38d410ec21d22262462294c7550a5223e2122c24529e51c8e121825687e714747c18b86826f04dc1f98551809250cc093430d96962e4c5c6830d16810fce09b9433013223242f883f323a6238410385510eae09247bc93cf0726115c4138723169228745c48b0d038a4b82413c939158e391c2238f75007207b42db93931cc21e9c3d491b510fa38cca0d85cc8aa34c0c09b93cf026e0fcc4708257040e474cac79433119243dc2a8882708ae14c40ae818c904f31941a04551835205f429bcb91048d0fce09b9433013223242f8827504ee0c8c99886df169a38d4120823f049216a415d82bd0a9228cc1e481c303aa1d0c14682071fe643dc86488470cca47841db853716b62e5c665911d0fee1c7c413943d07e611ec1fa45378a3e447c2ab43ab9d9242e45b84137826e074c3ab82c904922b9c98183aa80ef3b8c0f687ad111a14dc03b822316e501de78980768a6f379c6f143ab91920eac8d2875703a60c7c29b89df031e17744a286090b520ed47648179095a2c245ba8b770f6a286229bc8c9075646948e9810d0be2145ca2c83b5095a05e4103855116222d2c5c98b41151a288c29b8b968aa32c047db85508a6f02dc309853f117504de1d58257064a04dc29b8755193a45545c889df0bba044c1098246826f095c11983ab119217c416a8137233246745c889df217e091c16085a91daa070c43c8efd076921e63d983b51d9212b47f9887906063c54881905521da42ec7414879a25e2fc209bc2d5064a516437d86ef026e05b41218c8f075d04de16a8325057604dc15f813b18ca1e4483183b08757064429b85171d5a301446490fb05aa0c7c0e98819049245740c48ad1258e115c4a288e1040e0eac2d486092a121e442be86ab256621e44818d11a19234445444903920608748898f8f220e465623690fca227088c10b8f02843b3b947ee821d1ff5240e5b88b8713422c321d5cf1b180a013c8a7806112060e0c1c083aaa1f70b2419181910a6e145c7568c051192095c85f85a921f609043c882bd0d5231944708451068244d287dc1910a6e145c7568f1b180a17c4998930d048e308c89e860b282e3e141468d3b1fe2207c62c82192225427e23494249fe734bc7f94efda7ca139a582cefd160a427c5ad473b8e4e1cea7fec1cd14293a4e2d483b49d1f3a3c749497b820209c211ec97b047a54047b444e189c2588a52dd101220e43ec87e846509e2296a7c8c80900320134a3d41599f1e43fc7418145051a3e4204bc159012d3e467fd8e83220e465482a497b9f2225ec7fe5169a2d211fc2328fa4a37743fc88186b3220d46cea4e818a907b1304345812d107a12428d6cf65204e11b481851aba2d2458c2368fa8a3372d145ac8b3d061a2d5a8b4cfaf22d2119c8bb4513a88e057428951958b464e4a8c4c2d523ae3c9a899c6a32265405635088549d2b45ac8b8846522c124e674a8939202a165480850c1892e125486042e9857a0ba41e45185819610ba4acc9592011460e1908270817f02fc8144ad9a6ea133c2688ad8879b00c406583cc9f0b465c7c29478a3030c7c8a351578eaa4aea8aac537233103ee07d8190a1273e5c7d583a31c91294e046805d01a51886217862114a53e1649b911c9443424c144827d1f091e2e3c5806e90f3284450d8a13144a286443c8a20a29f074c4f148df8392237a688cd11040d451e65e8cb2a2871d1431b513f8e8e1ae2282c65d0a0903ee09380fb031d427e84f8b5c9fe72ddc50c8b5104ba2dd25a1cff30d091546547855116852c0653785511601144e93094470afe144a89dc49308a90a065aa948d170d09fe13f82811f5d31fe1658c658b1a139a602c1b10352062252dcc6514b630144698c7ea26f52345ef4e19811e3862899c113024e264c07e82c0874354d41d0839f074a3a321d0d12707423a9243cc68d10f12bb613f8f6490ef184c43b458b8b161fca065c0cb15d93cee8bd912b07463aa279ac28d28d605e25c8c72917213c4e78983df1e6a573c79d4c0d981a236455b4efdaaf22e5c77e8b10a09b0a6c33349df8e4e277a6e1d04d282d0e161c28dc29bb3114492d8dd929bd32fe6db8df107420e7c65f5131a452091a7f1c4c7150905e67f1954482db05e40b681c09a1b3c845ab4505a4ce1414686900ea25b1accab550f795122d544718b86a1d745ac8b8847b224542e628e912c9e332a0c5838b6b1e322d3a820c9970e1940d67fb90b9050a43da331d1c3234a198c9b34befa266147c28c8bee9f8f264c1604f2b89264362330c6dd0cc13c9627d95369e273c4c79595cf1e493a5649c85a30b32450a65ec7311979399674a8e651f8d403e32e9260a0175464a6c4eafa30a3aba02dc05300b53f1e80590149d5f44c423291429d2b410481a900e9d1f3abc74784651d293e0e5c2851b16e12dce1f383ed21d5014e0298b7308f63f1a5b9c0531f0644ea28ec51d16e614645ba50e3a1c655f289acb55117e2e1a81fd1d715c9016e81f805b227e11748c15133a9aa2fc2897cbf3132a2fa2896d16322ee11a489250cba196313a887c6df0fc9432e6288beb04ba294228ec51f0a3a2e4a76ac191249a)) (q (ReplayFast.packedGroup 6 0x169c28a84e70d0a161418f87eb13b90dfe981837e8d5337646e1437f876a01cc116870705f60ebc6568257275e12b428a85f105aa139c354813b27ca124c5e8837f0486211c0b58d12903f207c5ae8b5b18fe55b240fd57902362e5a351c903032114ce85e91a5047914a60e48ab28a2b01cc01482cd058a0b4428a85a70dea1ba433e8257076a0ebc19289af131a262228ac07305a21116189822c86ff0dfc49b8ca7180d0dfea518529291a14cc4698a5c80e700a4129863d076a0ebc222807309be0dfc5e182d480e7180c2fe83b50c7a00a43518cbd088a18141da863d04a618b41c994a513521ab436586c51272171403985150aa2470c0bc870717a236dca02881f06a21ffc43e85611c3e11ec712481f9b8a339a28ec6ad13da1e442d788fd1cca3a3c7578971162a40d228acde3051901ce31e86c50d961ab42fe8605095a18fc3168073021a044c2a8851d0e0e2f446db85151b8a2a145ba8a1916a22eb4ac8451d9ef214741ec881f1a7501ce31e86c50d9618b45638661179a258c0f880991a961c1c0394d4b8356062265ec6030bfa0ed431e8029197a1a8e19182cb0d461e4451384e6997b111430283b5095a18fc31e824d04a618b41c994a513521ab436586c51272171496391a1050232f42a891c302f22f446db940506a61ffc43e85611a9635fe67b82191afd32f665e8de38e0e01cc5e84cbd91c215b43f294331add26a61da8253088a529430185fd0c7e18f40148de2888b180c1d783b50c7a18b41c9802904f63b441bf89a90926126465e8f071b6e50146f3867d209a1112768c2d111ce0ed240fc9391f42207c58181ed0f5221f42e685b71f31391e3de821c958f2b1c7238039088938767728f47051e3b2a222c9390889329e0e68ca69bcf36dc4168d3c90a73ea4868912510a645da085c029021600c22b6d1830ad9378e273918105a936b60248f9e9adb202c28749898bba2622666ca1518ea288a27cc4f909ea11ec23f8f96995b0cc41164c9d82ae0632647ca3b088f55e452e4445958e111c2228f748e67177c4c685dc803b00744e28732990b0ea42154c7f9ffa2d6a09bc127275604da635c08f1ec1233e4678c7e98b316644544bef8eee002c037410b93a6042a5e1c323178525162ea87fa801f0f94007443d895a10f2227c725128905860b0844e97970c1c98e43858c4a0e12105c0c9041527061848f4c848b179c12249b183ce26c22c1c58300510c66014825513810ac618c82b097871d4c5e146c183a21b02007c465001d2d260458d6c95b7137c78249458e62387247cc7511b590d361f5834c86f72fbc66643058c1a183c3d24269a15a0c1205fd0eb017d08b61bd88f900ee09a44a28b9107f610242f8855b23321ee41668fb928f2465c7c286110a6608b457184c515bd251603b837b06b2102447c8945063e0ccc8cc8767032125161bd88f905aa01dc01485a908120d645c882572332064412385e322650f361be83cc9207044c64f453395b6319c4718c6a8a27144c2bb92608a532fdc6048995180d0dee1da8269805201dc30382690eaa14cc386899713be4b0c36f8b910a5206a4453837b075217021bdc257075e0dec12394512b1e103a205c40b043914de7ba8ac71cc2391a1bec37d230913e68959407206113d68929407205509be7688f5508da3d22134c269059a09ba134c26f09ce01dc014825709f2102c20480ad014e2df41d784f507020aac4818031035209a4ac7853689f3139c1378489072623e40c8829b128a0ea412b8233169213e487c82231e5913e68af90531cce41cc83b84f927d92d267e9915f202d251613784e711f2064409180772aea00a420783af0926251410e48f98a7201da27ac3250052270c27a47e7a1da501c7fd426fa60601dc30380290a7223e43f3826f00922d22137c0770a72277c5c886070c021f9c0149199233a23e416a8d7b0582139c0898cad04de327a5b9cc2304ad2d26a098c64960342b41e44945a4960254b00938d2ae200c41be93608fcf01dc3f384050812064248cc275212a09ca47ccb910eae1c344cb8cad09cd1f9e47c87e700ee139c014833312070644056818d13a60e041d748f989ce01dc20587e7075e013c1c0914e8fd70924ab447e78fce0a3410384e721ee550c42347e7895a01dc28b840b09ce0a347f883af09263b64563822318b104de07c84aa80ef01dca2b83b5260604da2c5cc9f043904de09b807709ce0b34a2b827b11920e4c2f883af16fa4eb41bc91a9282e0a6c2c591d314b61f9c47c8fb48fcf3b245e58e650446501c791458b859a00a412b8325138605b20b1c5e302c64b1a03bc0770b5238d409b82c511920aac2c5821c80ef01dc1da458ba8664cc413c430585e20f2203bd30300ed070e8308c2280ef04dc03b85a91c6a542416682c51192095c12381b127d23e4203bc077278e04dc25682cd058a232412b8241047e08cc3f583af12061ecc2f18939026e0aac16682c504f60e4c2f891e122fe0644a198d6928ea49fc16b854900661c343328a5b03861d0c42387e70fd20c14abc832f15d2162c5db49038df61bbc4c687908fd73bf412b47e9981655e464247e78fce1fac3f491b5100a1eb41a981ed1f9e396c719901080ef24e409b82ab059a0b144648257075e01dc3918b91266253240be821c80ef308c19282ab095a) (q (ReplayFast.packedGroup 6 0x48e092802b0dc609ac12581230226391a160c255039f2c140e78a8d038e2d6a092c25102460b54015824b04d61b8c092811327e6061497b816b2ace1b9416080fd1362113c0268967076a44ec1d742c1ab6a0b0435e872725762582372d56702261ef497b82d51a3257ac95782c101fa4cc48ed46e384a209ac092802b0496048c29c82d525d6105c209804d2c02504cada8c650d772b94a5a4123805609ac0914341ac323bfa135c0ab024b09ac0158255024a559c0d2825104960b541a088c903a248d42ea930301ce030c70c87bd23c24cc4a3595b50d7a334ca2b83af1c262c8c275950e868309ac1a08d828a1330a477f434184d6074407380c304960c3c712416d8c261aea092c26b0056048e1519567034a07440c78123024a05b2135c26b0a120bcc015804902d202941288341135509ae166802b05361424179804904aa1b8c0b488c904d6497c98181d1014a060c09193cf006226ac02881392b9a0ebc70984e724b6016c57646e38056142429bc1830e2114260c0802a894b39dc86983a3218d0d064c982d482af1c7ca2e405f8ea21c2c8878b2c8057017c0ab802a85f33eac8bd828f2059055e02f81a52b02017c125956703a2047618787411fad040e83a8ea71cc240ba02fc11d04aa0744055930304a2092c071805f02060b5417c875111c23de40ab834102e21c444ef8b911ea6142425683f30a6d0d0649c81d101c6040c17c91d311c20bcc98180a5015202ac04c80d513564ac44c289650a2e0e4c1da872b0949055e055825502ae1c444ef8b9127f616a47e54157a60602a4055825501aa145c40493cf25da15cc2ba88f9095a0ea469d8cad0bf21b92081c2f301c6029405480ab03a209544c989ab146615240ab871113be2324a8e405f81c6092c1289303014a02a405581d10132047417d830f1bea1b8c165897b1292529c49c930303a203544b28393076a2df41d784ad00be040c8d483f3068125969818255168e0e84709849b09c92526071830f03a225eca538187260602a4055894912ca0ea47c393cf2b05259606a88090b52560c36e83f31a5125260c3816f01560744b1946e385aa264c09d82bb12910be64bd8db102b61b8c68982f88e272de40ad93be8a6f211c7f844a5895a0d0629b8ff086173a0c1d29102823b095416282d1059a39940f3829904d6074401580ab0152029418581710a622594332834127f604749ee93cf094a1c4c1da81be868309540e8802b01560c2c29886650a2e4c0c1a085310cca02ac0e892ed06ce0ecc6878e7e861758d41858711119209e24b2c0a501524c0c0f382d102e2385c2734341876a0e841a084c912c900ae0e8802a9cff079c07180a9014a28cc0808e7300bd399618982aa9cb31bf437886011965395e70f84128b7b16f47804e53a2d246aa712c20d1fad387eb008fd680bf017c09e4defa2ea3d04113902a9bcf0e7479641cf8392073c5404de39e361d0478d854881230aec04881c098b709545a78b6115062dac5b181c70b112ea634e8d64952b00dc6f7487189ce550c2764497892e316a098cba9158a04c454a41f98b6e07e23f0c7e110e21c226ecd4850b9d3716113907495db2f7c5e282ff15d92d1e5838b6b168e2d3c1188b6082db0614755816c8e171ca4398870a9b870b944bd411d91924fec08e4949a94e2522618cd0b048d30a6a7996170e812bb66188bdf15da30a235ed5b5270e0e42285ce5320110dce93786bc8127024c28583729b2b0e2c1c480152a710f1603d83c49a9744dc6174d29a2e63a8c8a4909b2055344e1a78b790b0a36c2614d1bf18511da63b490e9208e0a0c7e44cbd88fa4242656d14d1d4e40bc84d9178994f42bc10d9030978716acae54bad97ca523461f4b1584523962285c50b07b12bb660e85f9186102f62b980bc85df0bcc4cb8fb281230244177902115a12b1e72b827d051639fa4aad257000125467548e5d050a39da4a4c94912aa2544a464a9b848e308ca984951840e254425c8954920716544814a5b94b6410c2cd904494b716642ca8593208d1b965ae88bf172d14369c6924b04261b942864a21a94e401a4eec2291dd5263680d898d1a5126a62d48e34931b365480d4971a96e00024b1c1ed0eea41aa48cd02d22f2086c85549038d6619ba47ccf8711f123f686294f31231233e5108feb15da3fea428d1011f520a24815481fa0563d0410c90a88fd721049c794d88cc324dc65344f5926e13d40e28a408a3b086c78545158b7e0e4227cd433180913d649b8ca71571102e10d908a87571a2c54d4383838a2142094cb9b02510dfe0be89c680e70e4c039851506fe0b2c16983b5075e529425684df0d8a1b2c9d7825707062f4417d87070c1616f4831862900424fcc1d583dd0816211c22a94a709f1102e17d8281061e09c43f543ab8be2232413a94a7103d0e0e1bf83b50d8a1b3403993af0bba1b2c26f82cb0a2a0b4ca5283af0d5a17c41c9802908162e4438686d90dbe1b74330958704e60eac1ee86071f9616bc1c188cf0226584c47e8e8f1cca14742a28eaf09e923f68d08a5a919f211c47091a10fcd0eae9fd92071b861fec0bc83aa88170b4c12b93af0f220904831840b0ff608723f5c39127e6529a1bfc3b506fe145437a87010b4e1fac4538685281e529432a88ce8fd70dfc28a85a709ce503c2c6807306fe) (ReplayFast.packedGroup 6 0x89c69841f19a7a07c44888cd9044a33ea78ac20f1aed3c4e673891103e136ce1118d6f1b653c2e32c93ac9e13124ca044f059e0a089410b8f809e0b3dbc10f8f5c9dc3137c1d9440b88163b82213c42708253c0639d8e7296db015451686b316d928b61d28a2c9df301541d286b3254e2db692b88b488a7124c2294083867a020c5b64c358a060d72229c453004e5722373c3a3186906260e9818886ff05c44d5837e8d4f492cb0086e70d4d3bce02a803b0746272c2fc947c9bc730146f1440b9de608942054ef39fb2087c7fb4d539aa640ba731cfad22223d92712ce251eca00dc72e4b159c562c547314e238bb6388a775c14d249d3b8e0528169132626aa76cc2cb1cbe2f3276ad0791ac9265e2c789970bba1c3a768cf091012005c00c8f949d9b167c419889d28490dde3d387ad0ec622341bb856911812fbe021836d276a2fbc3d74dad8a62199224bc17d092e28ca694c28f0b36191c23695dd1066227433b4cbf867e32fa445c5972a950df64888dac8047008c1be42f18e4a0bc22a3c9110a8d198639b8d288c470c2492044f589ea1534330444f8e6a113a105c62304150b6e0ba891111150ac616d82b09d5f12b48c444b78b2612da665d20319953aae1928fda9d1f09ec79a4d098b5634224eac1d113a90df600a837c8acf1d4c2b342f18e620bc221ec43d1f3523e647c936a9cff495c5164c6b87b231ac1e94de9a05a37a480b426f84de39fc7d784671e9539fe232847f1d99392e2328e4a9ccb3dac7328f7108ce40da732c46508fe3d9a730c73b138a13aa00ed3c7003a006a6c7c5e3278e363a72ac24102c5007612587030b4e0074a078162803b1a040f285a70ea2178c374801d02c6084401382cb2a79391e653917c9c4b00e40218e4896cf2da45b38a8305a612ec8034cd388da334a70dce1b0e8e1d245f14e1b98821d3c5f34c15839a4b8c60a4e199c3240b42cb90089c3316642d2912693672324a1989b29c2f015c9f193b89bcf38e46f38f429c23088ca724dbb9b7640c2706c1b10352062a6fdd30329052a6e61195151535342e39893a924752d8e5b58a1716c64c245b4473d86021cf265fc1e327f91f163fe87c50ffd2f1699682c108c11cbe393872f0e6e15e2488c72d0306244439a81810e192e9e9e7807292230c8c15393c312220c7c16a873f037a2e9c9d78e01251e0ed25d3c11304aa56ec4ec83b4922324449e18df092232f0c69e84ad197e0c8c8cf82a703022f0c6db8d0b06420c8c18f8ba7178a20b48d089109a1711bc22e82a70092060c9d58e1096bf1ab41de400980123b6a369c6d304c22d7a215cd691a160622214d34723a1091621482450855041e1818106959b358469e8dfd159a32e26d8c0f127c5361e6c38227044a3bca6c3d05904463be26aec285225932362f08c8c9a531c9c15e856c8fbb1fec3ee4b8187f64b222efc5df1701344e2d5915a914712044514d0f88e6001266dc5b70b3200e402a85cf1102095c3bb91e899a700dc1479420991b16a41fd860898ff44f4ada4c31a27a337474f4579879215e42468192985357fc47a40cb81964aca60ac0dd1f1a13d249bc937065d1886310921491bb1c9c46e4c1196b62d1463f8b591aba2d5a5dfcbbf286609da606c6df29752efe8d9819085c30d7c1b0857305c12e9650a949513f52d1e1038c0b022e2af25a1c49703812c8612982d48bcf084c106857d0bce0c9423044e985a213a2582c2f31c364672580c6cb281d2bb69118e550315278682d8fcd050a41424cdc1b102b630c24ccc99f200d259e1d9835e92cb1c4495c9582929313444a0492590524a821dcc3b92541244612d8d8691f3219c0cf929e823f1924077811e91bf071c26094408f17071403484d50e92564c9c44741987e31d45f246e58256134448846e384e209cc01390208d7b130c60e4663a5722c022eac69d133514a63d6888d0cea4e9432390cc8a1344a488d83e522490d061f5899885831ca47064287aa562d0a0d2d22722dd048e8d780da823b0f2415e87e481cf0a1ca3140c38a720642016c0370f1500ae3a388de8037039c00d85391bf5006e015811d01ce17c41ee812305960b4412892eb0c021bc430386fd0e0e092c05592f702d6494470093652386030c016893912ce03fc093801b094634145e884ad19b648c470980d5058225644a889e128f900b60559251258e470c37e86f10e0e181c30092eb05f617c408685d1009a46a4093802d094634145e88667131204dc256860b04aa207c16081a5068214246088c1529462f04b158d5c8a131d2c606956d0a3214a21a0cbbf174a2c840fe825b210d069612a811b291a2beca5185d319190476073811d024a092c09182cb05a200ac0d28e0101860d0433191a50b0a4a1a135c5390e21039e09182cb05a20944015825504d617c40738125034a092c46493fb29121af492f81d1246a063c8a886ef179a0ed41d08f350a11039e12882550302559c0d2824b0dfa1c1c95d81d1246a175407391511c322f4434e8fc328ae0ebc7098ec920051af6a2c85a905dd142612a8f1884d7048c16582d104a200ac135811d165a017c98187111f0e145c0c184ad0226141c90781791a7509ae0e8812305960b44015804d024a559c0d280e704962494284811d83a20494125956702390496015812305a2074407184591875)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4462b49ed802240321ebc01107ad273e0088e6c935700445e849a5802232ca4afc0111cd10bae00882ea928b00444e74929802237d2379c0110de5246e0088cf09223004467a490780222f3a1c6c01107191b2600886c891b700445e64877802227b243ac01112891fc600889aa8fcb00443f842e380220b8a0dfc011037d014600880508967004425947e380221f8a3cec0110fc9177600885dc8f2300443ce478d80221e423b3c0110f191ce600887668e57004439c471780221caa32fc0110e2d021e00880868cbb004432e45b38022197a2a5c0110b65132e008854a895f004425744618022118222cc01108b10f2600883c8838300440e044bf847e5492258c1a30962132c25f8c76896312c457847db802231e23ebc3a522951e4e10c8e3d1b1a427239fc01116851cd600881691c0e05d4028472d8766456a338c0b9182918ee1d4840c840711f41014161804e1234342816107b518cea03925c8c2b071498045db820a49ca2e5c1c7267513a600893f301a61d9a1efca8f151a565c540432584a20c920abc9070b92055a192c2d305920c945158bb317622a5c1ef9303175d0f7e26987b504922c5a192c2d3064a2b5c4fe8249260629d41ef8ad4864b0b4c1928c6114ae09249818b2f18be0f7e2f987b4864b13a409582cd0d1a0c945bb930318ba1d1ca4b8c50864b13a419283de89d307240e2930314a90f7e16982cd14324c0c5ba8d2f0f6a0d061248b08864b4c0c3a2868d0256525ca4c8c4e86470964ada4321a7d64df44f9431f95b218ca18ac0110926246a16fc47508ee3eba158c9d32bf909161c3850b241e0a24122912922363e5c1f281832249091611c81831f460f847d64239868245641ef9174846f4d84b008244846b0ff4ad9420388f63eba00dc011003507fe0ff8203200a089c88a4203844608a482341ff9dde3d6c1128f1e83fb1d542ae41ef809a012420b41bd8c8e11b40788d8a83730c7443b40098b6e00220d5c3a322f103ae99783ae802334f40dc80110b562444190832506ca456c00b8cc7041a03ac67d8cd10e06085c6b740eb843236cc3818d80802338246fe8cb90e5a34f466c80390e6a0b7c1ce801101d606ac1428d15283a36420d5c1ed0f5a223433881b91a2a37546f585d1092613a2075cd610b6e3364ad887a910fa172c90d85da806729141688a1480230b7c1ce8d3d1ac2015466c80330b921ac400880eb051e56c46d587a7236a38cc0d589111bee06e20d5c91103721cfc0de831f15764c4c4af81ab15f503ae00886b105be1724356839d1a7a358402a8cd9006624440dc873f037a0c8c192831f01d607bc98982d514fa2bec13d8dab12be06ae3fb882f25b62b841b081ab0f7107be2e4831f157503ae48881b91a2a34646d140118d621cb416f85c90d5a34f439a84ad0072358466c8033122206e4191831f00d20b5413d81ed0f4e46d476d8e330256004405d80eb03fa35d419083251e2903ae190831f1782095451840bb8c76244a008cd61007207b43d391b51c663b6c3e587b10d6201542db814301d6192407780e701760cf400881ef046a08dc15841ef83da1ebc3bd940d122206e41b083dd014502ee6b081df0f4a1d840f7861504061b540a980bb193224a2075c1431ac200e40f687a7236a3b6c71987ad111a1abc35880550b6e0c7c9f587db0fae1f643e387ef065e1e4c0ff88750cd60c54390823901d622a243acd6103be1e9430a823b01761d84088867683ff35840ef8237062a07fc3d24793934a095446d4315862a1914323887519464f3464d42df9a7a1cd425680391ac2015466c82df159a07b2158cd6119420ac216fc323063e09ec147828505164ef418f8d6100aa16dc01c891106420c9400485cf19b622043168777139652a403781c5025605243c987950fae1f7c3f982b706521c6c16f8bb88e6b35842db8323063e37c480e83a50d66151413d82d48e5b24440dc83630e6a1cb478b8708959b3cbc3d480d510fa38842edc62d275d00ce69e8cd5194a06e4488873f0e5a19045c081b9009a3454396873f0c824f1c66c80331ac2077c5668d91050603bc0f687b119c216dc6738cc5196e32c4324833d0bb61e8a673cd6103be38246bb8ddd0c92020a670c1b9009635fa66cc59927bd2b360dc804b00320c8419193cd04e22b3414c8db299ab32942f88da2998f06e4025801706420c94113821b041a33420d5c1b90e5a06ac1fc855c89d324442744ca58372012c90d93ae8107176c0414acd8372013402580331ac2077c6528cff19ee331c6708cd119da165456685db0c8e020a660c5a319570a3c5f74acd81de03c466a93cd19d924461c98cab122209ec9d880d515992446655832327620c7c16a89110e6a330459681872b05330648881b9009606f42d58e01101132ae48893cf03712446673921b27624f1c6bb82191a79201e1fc8ed083e31a3489f41b99e26201c0f881b903560c9465589111982363c10c8cb09223201c65582271e251f062cb87c0900f3c4c69a8d6100aa36dc01d81f106460c7c6fe83a319b20354488806d0d5a1de440382d504f60a8c1528f2f1a06228c6a84cd99b6e34d40f88dfd19b20c941594cd99ac20e8c01d862d0dce027c4e541f183e217c478980991b6634f2488c0550076165c2db83a31bb107c60f88099122236cc6a649118452) (ReplayFast.packedGroup 6 0x515c68b95b11a7d0f061ee83fb0782377a1f1c2091c1614fc29e8ce91be60f8c1ee83fb080a377c6fc83c108e2571440e43e39be6082467483951c160f8c6ef807b09ee14143598dfe8a0b0e4c2a1853f0a8214f426b88491096473c44f83c70ac615bc33744f788f2515c68b43e39be6082467485a9072a382c29f85410a7a178464682550ea600a46ff8d050d660f8c27b855907a60de464544f798be027c53543e38b52259a1cac52b1b7213dc70585a10b120f8c23d8df90af2345c27b85891c1616841f18469129a16046f68505072a124cae345059c16168427b858907c611a46f6894d0a0a232438386fb1ef2499a282c63f0c7a14141cacdff072a375a2c4c20919d1160627b852b0412382c6748db91be6168423a83e289ef13dc6ef45798a5613dc10485791c1510be2a0853d085d15e66748ddf1b72168424083e28a5713dc1048e0b0b5233a46ef852b277637e2295c53f0a7a0f9c1e0881d10b2572c68b847f0a4513de1048e0b19d213dc5c08db889ef0fb46fc87071b4e088c69f43ed8a7e14f449d83ed08f620021f1c3e30782205ca2a402f872a00bc8f3836e885f0e7c339802e8413382c10493cf1af236e46ff8d3f042e369c65d818703020e8c68b842f13dd13460c18d168977235c69f442f88f612046904209969a093470585f101320074981842f011227642f18db9250e08245538cbb1a2e120469f8dff051e232a217c7210a86066c0d087190a7a29648fa8c70884301042ce8d1c86e3150c2a08057072e0dc220ec3e12b510f3e2958450873711c40ed43578b4e1bd42bc43078b16360a0f7cdbf23d506660ad83070319053e709835b228904d60e594ea818f01441c5409d8466031a038c071163e0b4c0cc4071a60601c458682d1033101c653b80c7141a2cdc4748b250e9e07141cd83290fee1e0c0cc80e104f601c42f8809d1666137c97a8517029e2cc405c934d127e4c1404c8b3916563a4cadc85ff15b62df409a93592695053e0cc869d018e283407091c106f206dc8e38b392a92182c3a889d10791050630e8942813b29dc25d957880e329dc0638a0d038a0e6c19487f710d225047c980c7141a29dc0e2839b06521fdc43488e9164a250445f851704f620bc3c187ef0332038434e809d00e21d4436f8709137e0f22038c19909be145c3a7853d062e031c5068a77038a2cc405c934d234e4c1404c814116561dbc0a7835700e22cd41b484f70839053e0d381b7269607bc39c409d818e283453b81c507360ca43fb8869128222fc3a7853d0f061fbc18b8931126a2c6c1e78b3101724d348d393050136027403181410ede053c0aa801310ba14921e7c199018e0c9c4bb825686af0f3c0cc80c7141a038426f934500e247041ab8369166210541db841c87370e6c1818b0c87370bec0cc82ff26062c6c59b86810dbe3ecc28b88be83af1cb41d8419983ae06641cd9303166d075e0eb80c704ad075e59c8a7708422cdc0eb8b3a884310bc2108b30885f031c50681c516761d1491b88a7095a145c16682c9161a2c640ec8cb516561dfc4128891013e17e406e914307ea02c430583b70f7110863af80c7141a071459d87450172184447d92c51655075e16682c9161a526458c419984a62c7a063c24b194210840cc8b37018e4bac59540c7994629dc0e3825516724ab43fa88930fe621043ad85f90b125584598871f0c16031c0eb842f2c0e12b41b493971665066653b8ca303322caca46858109a22c922c0c255167217e46518a77038e1624a4691f1166212ec3059605166510866508ca306060b44586419988420664592442194ee328c26888e524a22c6a0cccca304aa2ce43a68a77038e0cbc3f9879503322ccc25d858118ea043428b8dd28333328c12a8b390e9a29dc0e3832f0fee20bc26f8ee103320da45988611084202c47004ca19946095459c874d14ee071c59d8ca1065e1fdc43492eb29222cda650cca5165632c459b8a7719462cec12a8b390e9a071c2fc832f223a1fcc305861110822cc46508e0f2b990e6e1cd957899632cec53b8ca304aa2ce43a681c7065e1fdc4349490994b29dc6518b3b04aa2ce459285c909aa3c92651c25104962c7a650cca12b12092c5984ca184962cca64dcd871dad1a9e3538efe99334cb42e0899698f300a412b89af1af5318676582191efd315e66f856c92c7217c4b14b899f7a3b3c1138f68967f095c313c627048d20ae5aa8a1d17122a244158b3e97a349247d78e4b1c992f3e6b48d7a979b4cd401c8dca802300447714bc580223b621bfc01106fd265e0088996892f004424b4679802219e2397c0110e5d2f060088da8977300445e247dd80221f722bcc0110af1198e0088662960b00445824bb3802239625d8c0111bc50496008812480bf004402f411d80220472048c01101210b9e00882e6850f00441434baf8022370a4bdc01112f50ba600882e8931300444c448fd802223f2399c0110e652dde00890e0968700446754269802209a243cc01110f12cbe00890c0962f00448074b0980223caa282c0110a092bc6008914695c3004486c45678022159a519c0111465271e00889c685e300441784ad980223422568c01119f12b360088ad0952f00447fa41018022040253ec0112091275600889d494eb00447f74a5780223efa52ac0111d6528c60088f529457)) (q (ReplayFast.packedGroup 6 0x4e40f480cb0916038438286ff08264a3a14bc8b9082a2c8c261895c846348d490b413981961bb436440e181961bb433d867f01c207a436440e181961bb436480cb062219ec33f80e1005204e2070c0cb02f6060404c86cb061e0c4417d867b0d024c0c05480a50156038c4948acd0cfe20241d083b5052e03844d6831912da08c44bf42978d0226fc4c28c5b0346253a0f4c23301c226ba0c4c0171d15056e120951a8197032c99886df02b6022485686c882b7032c8e9868126621b7c0ad919f022642b431c415b819619ec0ad86df05e619fc0c494650d9226bc09cc61904ad032e16980cb03d204e452b8d68827304e4365867f052e02ac9e58f631aae358c205834305eb3c147c742978d860bcc33d867f0ea2095c63c89af072e2b0a0f4c0cb0272026416986cb0d861d4490882f30cf619fc3408669260604349f981132746060c61d8169009205d42f382c117723264b0f80f90fca16bc3f880b109ea095c1198a9b0726355c6b1885704ca55f43f987f70fa21e0c06e901906060bd414b805503d234aa065c75105e619ec33f80cb05a61b0c179867f0d02114c16081912332044c2f38c391af5114e179867b0cfe1bac36489af2a363bfa225c1b1180a1c140c541b9981a34ca017c02f03710e0e0178382888700bc9944441805e1e6a217c02f25fd1076017879e87ff00bc3b743fb805e226a1f6c02f10e50f8e37c86ed07910f866d694bd22790f3ea19961c878319f434189b6872f1bac1e443958dbe13ca1bbc5b70f890dc636f94f486ab446446e42db81fa198212fccdf138a0b52104cd3b16ea3f8c5b841fd845a13b20b3c1810a6d04f698184ec827301743ac8255005219ec33f80cb8c32190202ec05d0eb21b0c2ee86cb0b4e0954014867b0c32257a02ed3cf0c7a1d6412a805d0c0a50cc16882cb0ad9017612a805d0c0a1fea02ec0cb00ba0b2c168825500e63e1c1268b4d04a61d6409c8e131222379209cc4ad04aa1814a1985511442059c513813d0fb9032e02e825500e63e1c065838526061392065c2550052180c2ef405d8fc61a6434d8f06805f032c6eb805d027236e412f802f0343012c0cdc3a92529017665d805d005e37cc69f8dff0746066c68b81a11bda124c22a8d930506501c41683dd08fa37e422987011bbe0dc4702419b997637fc1d18d3f00ba37cc12f802f1e16066c0c18ded08c637e20d0c46b2b4e22da09ccdf300bb37fc02e8139028a32ea09cc05d027211dc02285410a7a0e7c90e8354827336e402e825f005e150429e93d10b56012c6fc847304120e4c65d814509b2212440493cf2326473c1ee8e052b52377a02ecd1700ba05d412f405d80ba097c0178139014e4a3c6dc41398272097c024818102d2060c1798735275636e412f802f0b562f0c8c981fd0a1e322209cc0cb1bad01760d08d1704be01740ba813880bb097c017865924c20ddc01480ff0092032c042803100ba375a09cc25f027206bc16d413984be00bc32c92610196070409c84a10a8e34e40c08d73042e36821bbc0ff0092408c0b481751c4e26d409c81c086e3264440b841c8343345c6ff8cbb073e165c01d837106a61ff4419819b04be00bc29f85411a86110c15380e91875066e2cb803b06a61ffc43e880310b21ff4419825f01321c8429f819b03421c642a0853d1bda110c220800b0ad250040c081830b9a23ec8fa8523044a36ba1b8c45d1bd9032e65d8dff019636e41b8876310f61ff4408877900ae0e5c01d87210336068438c843f00da23ec44540cb8196082601785ab22b6097a065c39304be012c01785ab1976032c9e791b92326203470283dd0412377a1b7c5a70dea1804259858e84bf0dbc702825f19d10dbe01787031b4e34fc1118ce886ab0e7c2cb83528413206cad440cb8a861504ad2402f86de382c6748377005e032c6dc848109a1032e705836f19d20ddc017804b080e0d8469f8dff01960f0468b40cb8a8611e46f983a91976375c2b595b0805f0ddc1b78ce9005e381470580cb1bda14fc69f8d2909a1032e1bb836f19d208246dc84070096150c29f85410a7a201c40483610af60d546338c7d18ee112c0654355841236e41bb836f19d2101c0258dff06c2382c2a1854106aa318c26d81672b8637ca1aad1dd080e012c1b09589079d08261bb8e0b005e38142cd836f19d214fc69f8047072a37b41f083550ffa473c20e8ddf080208221f0c3951bda0f741f08ddf186a086c6bc43958a7e56bc6948ecd1a2e0a2c1ca4377805e38146fc83e306ee36e41f5852110b2200c25d43779bf20f8c0178e051c160dbc67485430a82012c1e08d1707f60d8469f828f1bfe0fb46f983a91976375cad8805706ed0fee1ee83fd20ca377a1f6ccbb0d66150429e83a509ae2134425887f113e3ce21e0c02f1c0a0dbc1e08ce887c700bc7028e0b06de33a423f8d17078334fc11283958302369a1b7c02f1c0a097e1138d3e8413140c626402f9c1608241ca836f1b7216841c98ce9129a377c01783ff078100be0208dff005e37cc23a842e805f0e4c02092451bda16844a68ddf0bc237fc1f18d17005e11ec6fc850304be114c1e98e99238e23221f1c393008249146f685a1129a377c2408dff005f01040178dd708a60f061f68df886df0e541c982091c160f8c1d48ce91bfe32ec6eb836f102220343d8881b0782) (q (ReplayFast.packedGroup 6 0x196c36f804f03a6092416488fc809f4cc406d804f0112360a06dc0cb01561a0c16a826d260613d42d585750b22196c12c866924b6139c572811501b6332c3f987d102160c0c149910905223a04742910b21e2415c021846b06ee0d4a085c10b040d0456998824d069e0d1206dd30315ca139c16a82bb09ea1b7c99880db265602441a28175146604547908ab516ae300c08b843c822b2d1c21e8c0a81b7303c55c8c07182e3064aa68b5a818b0f741ec9138809f032c055868305aa0af413686df0b56196c334804f08ae36b41f091fb1cd61d0c062823303ce09148f083b708664c0c27a82071a2255e42ab90f716ba2194430883b1052036c50a955725422d4497c8b5281b74c0c68884f50aae219c3c09579128e2a044a58207091204347568099174a1adc60a811502224b942e180b5017202cc3b0899901b6371c5a987a706f2385c7e8821520b909160f386df1b5a39ac06580ab0d060b54136865b08ae0f8415e91fb260616ac3348245021a3ab404c829529ba12b41da936c852b1d0c27a9479174a2d1c60a85570172219445686b90e3e0a5408b8bf718124be44dd8bea852b2ac455d92f913762aba122c74309ea0964334829328f209143ea85568527332ca7881ce83cf032c055868305aa09b432d845723c20edc1f082bd23f61d0c6d686df1cd64c0c27a85ab04b219a40f394791572301c60b8b5b1482306408b82450fa61f3c3cb882f1156052495086b9033e2ff438f88fb25f22fc2122c2590cd20a4c14a822510e245ba0f3d30309ea332c3f987d110e20e841da8ac916d230bc08b81cf86060a4a062c6df1b5a39ac12b404f819602ac34182d504da4c0c0f391d719ba12b42768379070200c40278c3b1b05013e99884bf2352514406580ab0d060b5415d86df0b564c0c0278099146602b43878743018a2144122837b29ba0c0c6278cbd1f1d04e660682a10321042e0858a8d16b6237c5c6410baaf23432070d1af2b0903160628a1916ea19c45b740c5999e0e1c11c8225225102ae065940e812f1c0437a86e90e06169c00883c90fc6542404b81910156196c15081e91796494412b40aba606032c00887030e02025c0c8919d0156031438182f30b4e1ba437a87010cb213b493089890952265a062c6e90dea00441e487031caa1c0404b80ab019646749818dfb094e3c9c6f040ab8e021c0c04b919903221ba437a801107921f8c2d395091c0203140f4865b0155031612b81d3059a11649ac807281571ba437a801107921c0c2d38e550e02025c8cc919d019607a433e930d04920b5204bc6e90dea00441e487e30b4e542438187010156102405390ad266203140708073012d038632d82a103d22b0c12b81d305925322062c6e90dea00441e487e30b4e542420191e101561c0c3808659274607a4561825703a64dba04bc0cb0dd21bd400883c90fc6169ca84840908061c0498184c909da042a008c5a701c2031438187010022064404b873705e61ba409c82a706ad04e671a8de0818b1c0438180110322025c17985a701964c0c3008d010e76467c27391d3018a492c6f040c581961c0c380801103221cdc37a80c5054e2b62062c701081e004607086550e060bcc38080cb018a05d40b480490272038c3f880ab00222c149fd86aa82730314a2d829727464f7404b870305e6169c38080cb260604e43008d010e76467c273810a82730314a2d829727464f7404b80e10b4e1c0406593031c6a0df499882a102161274273410ba2c245ac8a991231b2e433a062c297021603141e780c50e061c0456182970e6e1bd40e889ce818b0c1c1288703060e1c04360829727ba1cdc2d380e1021638d4998860922fe025c37486f50be24c0c12580c50272047446781ce82730a5c04b86550e6e1c0c37a870101960b1409c87332a590c1e070810b0b4e38d4381870122fe2b0c14b93dd012e195437486f518f21fec71a93310e6e074c04389d900e61ee41c68e1304920b34164830716ee233a183d30304920b34171cb0716d2285c3da8b6a82171c0c380917f15860a5c07086550e6e0bcc2d386e90dea1804680836f0156029c056873b0b1e0b8c183845b0cf20184085430781c21c043818ac30c0202ac2d382f30caa163c06581d304ae189cac7940f23a50b8ea1582e323a6074c6b48b3e852f195439b870305e61c048f091a92b8217842df86a5266e06442018620812f032c38182f3012e169c300873b04634c0c572409781c2195438182f30b4e1c0471a9331046216fcae082972332025c18342978e060bcc065930315ca13241c08ba701c62752118c7010e0604e425680cb26060eb426440e18caa1cdc38182f30b4e17f42b3873b0e060bcc2fe860504aa169c37486f50e02032c09c88e7076608c425e80e084630bcc8f08ae70d5206a47b040e198d651fca9640cb8cfe032c374870305e603842fe89c50fc5038606586e901c21b2209cd3cf28ae0642070c0cb0e060bcc380867b0cfe1a040f489bf09160744a8480ab01864e5407d818902ba0134af540cb8cf619fc34080cb0e0a038409c81e9052e179418c848b03a208c40c4862507ae342c91d852f0ba2225a18cc2550052186214bc0cb061e04e40ad86ed0cf619fc14b861b0bdd0a5e8f080cb0cfe19ec09c81e906220c3c0ad80e10d961c149818319076a0a5a18cc67f0cf6) (ReplayFast.packedGroup 6 0xf6a1f7c2d301a701240b487f11a9206040ba805107de49cc04382f30e6a049c0e080cd095a319406984df0d96130c12b805d2b75130e61192d7037e15cc74795cb024b379480340cd8306012426e8d49019a229c2c640cd89b6060c06680a5014e289c0c188a7024903360c082f302d205d402489851c0e07043f88875019a4d3c46a4125897e060c0ba804906fa51d40db84ed024a157225fc2d10aa10bb6ac382ed16e512f62898ff88977320c6338b99180d06ce1a6856f036512a6065848c889706a4225447b80761b9a238c1a708f5024e515809281b7005c238408d811a036a253c097009d008e2d586be80430084011440f84aa103a250c33b1c2d07960f285e6892f0c9c665447b836e2c1223ac60717650b3e59787da8427025caeb41b1969e285c9518b6880ef090410986db0791007600e8abf059e2abc0d88ad7159e4c0c4638ad4803b4c0c03b801c879f4efc53342cf83620c9200ec1b1003a0c94557401d83624c0c56a89fd15ae00742f9825c80ef2b5400e85f304a255e4557401da60600741678aa4803b1b7c18780cb26ce2cb400e8076859f032c56a8751159e0f3c1678313155e3de45698519117d0f3e0658ad50ea206c4542835f09160c041248aaf291a12b4adb88ec86bf032c00d42efa8d62efa03bc07700e506c61298aaf26062b543a7825513fa480c3fb886927024c0c2f984ad26062b5447681b112161a74adc875913a224cc33f8619079106c69818ad5155e2afc2619578819318f43f185c10bbd01de03b92c9049a16a440480170f7a00649e594570c5a160c31f863d0bfa2bc456880c9012e08743788e530e1a079c1898b7081931c1c10e40778b520d7c2d49291079e09142d488c9135201dc1928c79056606c40d480c913b2062a03bc3cf0b524fec122809705de01da1e7c5a92a124fec23a824513521e341af83cf0d3a0c9445d83b288eb091401485a927f6177c464950928ae02744d4832518f2236c0d881a903160f3c9644245812e006a111c245162a089c1118e8888e3009c04488d082c74b1c3de81630dbe009c62b446b9b3a354a231c5a30b3e45f222ec5ab1601116e96691e11725115e01a803f1cb901060208b031cb600d476f44538ea2128c1e441d183a21ce2224c65919dd10f600b801f0226278a0f3c27b03ce529a20ec12d0049103e30f861d29cd0d461d1803b0b3a1edc8da880510f60d442fc8e208807075429a818c87e70ecc075865926064b2a1f7c2f3011205a40ba89b100622de411f845887c30f2c74843d79e3a0f5c7ab904287af08944ee4287828a11e41d2828687a30e945b6437f874a22d21b3c37712750d6e20e87c704750b9e9d3836c857703f414d935884f30a648fc41719b7e18743ae854a82cb02944c98a5482030b9c566409d813a012c8dc8101279e1c4204ec04b23720c4c025809d02ea30ec39c80f901c60df208fd2870e7102760b293cb0aee0404025809d023e115c01380210d8202ba08fc165279615d490692ed020202745618c85051a394c5b88b8516f6047c9c2409d82ca4f2c2ba8577279e0404025816f02f60d6c0db873f013904963948d7a813b0d6c729809d003650cc1e88923023f4c0c1f9409da8ea02741a74101809609e402591b912b647741b3812528ea061c0c1828d1c4a05c40be85911466125c9278101159a354c7318e47023e46b4112919484f306dc1bf41658a620592080c2ab02020aec13c416582ba012c17093cb279e15d42bb857b07ae08d405787fb256a059496080850e6236fc39f81d3179d0f5e0ae80e301ca029439f93a91eb235b208fd1d9023e43321e8ccfd294d0d6e494817b138d020e0f0808285c30ea4964801585c200548b383a906b50b861d4849305c100561d492ed06b60d7c2b98361002a0e3c24983d11e79025604a850d06b90f461139026879f1c043838076875b2b8432e8dbc8757102410e4235809608d21cbc3ab15421a5c57a438792ea25ba1bdcecb1f2e0fbc7d6436fa76a1ebc00588a08333074c0cc435785ca35a4044858501b605ec5664041808200ec0238e2a860f087400e8d8285d315742724011a65a00444ef42bd8dd61bdc1e442a1812e08b214fcc9b1faa08a47e642978d96006a14ac9c50f190a4e05c8134852320ac5b242878b2a32aa13bc4ad0769010e3598043051e0db498c87ad0ad222349294123824653a213ad221101509b63a4813484d31cac15542459c7e38ac1128e30842b2c9c4e68a4a841b167c6da836c83cf15b4174865e832308e428441398dc2144422483d0820b094414e865b020a0b5415d813901ca038c2a48acc82730a74082865b272204cc6c14105853a04cc32d86c30ea20b2c13a8105004e09a2099c0cb053e04cc9e2830905a904ce09982bd07c504ce381804f0df2092c12a865b053e527414382bb1781047632d829f0d0904561d78f090769013e027865b06260c3c13b82730266008401386f90dda0c4415e811d0cc6034c52a8fd681a7090c069872281b708fc10640ab895a40fa027c04f054204543758ac30e4a04e439880ab0d06036c32d82770aea50cc48e8bce822b02ac341804f01b60a842ba8115058239ac0c88ac3179d04560558683009e196c13982770266009c15085750a7213e4519810b84263bfa06dc65b059209ca069c61d01a5013e05586830aea)))) (q (q (ReplayFast.packedGroup 6 0x16142bb86990db2232449988770a7212b43058b910482090c314839500ee54c48798e9f0ccd01de2f884f505f6046c03b8de90f26379a08dcbad0236450203bc05b02f60d8c709897b144100ce065803302ce1d441b882d10596470c03b8179030a05dc7eb818912c901de98180cb00660d5416982d11aca12b480381670ea20dc402e80770e22560c0b5817705da3f5c0468459128a4d6470940778196059c98185170a720614532820902262cb4283920e8067032c3a88371260600a4019807705f60c441898d6501a62ea434f836b0d3641e43ce85170a6205cc0bf94a715c2246c0a781b080ef00cc0658f87165900ce169805d0066032c3a883710d8a01dc13d94a7051a05fc37982cb0e4625ea03bc6c50066017403b8d830de60acc1208fd680ef00cc71285310a72145c065875126063c5c0c392330e160b442569135200e34ec8498e131e760d2c8ec8b09224100ce256805d01961d4438890792132359c1888bc5059600cc0dc94a71246398c723847f052100ce065875106e241e402e87111ace0acc18895830db6266c0c581a91af601dc01382cb21322f1436e84ad0f2200cc7218bd1052100ce06595830dba359c3a8837120f2017438882b306221b6c4cd818b035235ec03b802726061e4484c8bc505f612b401990070ed206346a54033819601743888311213212b498186ad02b600cc03483de806700ccabc8a2282b712b406587110622359c83c805d2b061b743a8837105661b6c4cd818b035235ec03b80270f2242645e28769031a0174981815b15d62accacb8ae8831b3994113826e82b70b2c02e930300d206345148a4314822e94372405d80520174065875103aa18f488b8371030e056c7eb41d583aa56ea02ec0cb0ea200a41ca80a70c7a0b7402e85fd049a083c10e41d58c0617f414a418d85a613d416584472af228145118a2f022e04ac0a487950fe60c0c19440bf817e0eca0a0d2bb0e0a006a090d303031a2fac0a08121183a27246278d252af2145c25685f311da1a7451889d10196560a0c6c2d32606313c0a08c510be6092412880710f6a29420a0c253049a01c40ea8c45260600745f58121183a313c0c69579028223b20eac25514a22fac0e58121183a00741be84e103aa157c94693b318a612b46258c4d0e9250dc096868b091d0df600e8beb02423074627818d2af223b44188e151dc10486981838918a2313c3a5801d12ae219c3c0837d0716294430a80b702410e2e128837d87260df45f5438984a62fac1c9930306fb313c35e957886df3a0c88183a521fd0bde9ed807285d3167c0a2836f0ee90b7630185fd138a26aa163c3311e1909960e3900b286d07be308874b24a901ce122807283a345f43e482270a3907061799040834b0e241c5857f2b5906365f58c5311c6313a0bac0fd26b105a6095890113e6172c15c8a95122504c68eb8b9b093e171463f4121849201c208fc1d302ba0b7402d818c81ff1a546e340d381961d4429c86cf094641e2066c0890cc502fe04e83ae814f032c0f740a581a602168b89029051643fa02dc08505a60214065801b03020214168817500921ce46a48179010e4eac093961f0162016cb1281830132034c5c7901904ca1d3409a408580b601240c08183014e4eac15380bf014a021404482cd172235ea05fc087014e060402493ab030602fc00880cc817f029c0c082f300924eac153801b0e6a021cb1283b3099209ec0c192610a2615dc3968aa7034a02fa053c0491a9206040c180a701fe044c16a82f300223f1a07fc2a700360a9c043818105e603fc08f87350765047e153808701fe2e9c0c0808908d503feb1284c904f6060c069d0291d4245c474a916100725082053c2cd04a2021cb1280491a92029c572818102ea1ce40c18ef1011a15441ee80d3217a025c6ab40d395ca355c9e78097017d029e0c080490306004442a405b810e012402d80a7275621548eb869d1641029e0248d49030205a4053824d16f211aa066c18105e6012439a8714814f094c12a8ba7010e589402e84c9279e0e8415380491a9206040c18169049a0bdc8758d2c80b709540248d49010e589412980a7054e0b441628ae5019a4f3c5d383a11c3604c49e782550302094c27a82f3030605a4086863f0c7a2a9c1268b17097a0bdc02d8aa301762f7a066c0872c4a029c1688ae5030201246a48169049a2de46ab40a782ea012439c8127081e247412a8550810f021c47380a701c6029c0c082f3014a060c0b49395013a1b3404381750092074439a855d0b61029e04380ff01a6029c06686cd009206040c18175258a139453a863b05a21ce42c2857505e60f84274823f08d503fe0668049030205d4168811f08d5034e0248551015e0df41638c46819b021c0c1817511ce1b34365801b174e0ba2043c18105e6060c02480cd010e11c44c280a701a612fc27640d383020bcc0248087130a060c238808901a5021e0668049010e4eac71b81690fe201240438175038203fc49581811a922de4069cba708d5021e02481690fe205d404381c1019a060417980d30baa12ac27687270e6e2e9c1f789c3059a04821f7c1690fe203340248175010e060417980d30baa13b46a48c65049213a41d782352ba1034e0b487f106fa05d404380cd0302060c24c80d3066a0fbc27683a900e618ec1bc8a2b15ce) (ReplayFast.packedGroup 6 0x14c15190071a32534a005c245029e095c119806700d6014c2d180790016392402d81851c723a8c01f81ed0f5e201449d8d191d19002e122814f00f23a9473382570466019c03585a300a60db43d391b521ce002c3838ea308fe22a203cc245029e095c119806700d6168c029803903da1e9c8da807920e601540fb8569021e3eac08c870722e504662d1803903da1eb444691e4821f09140a782570466019c03585a3007207b43d391b500f241cc02a81f70b5e07cc15687af100a014c01482a300b606147a19173043224ec85591270bc609042d4887705a901e60338245029e095c119806b0b4600e40f687af100a1e9c3e591b500a638cc087905300f2090408c815b1eee06148388d1900b605fcacf8ef482b74f9c131906f055a1bc44834119a60609140a782570466019c03585a3007207b43d391b51c66043c829805305463ddc9f38e3720dd01e60338245029e095c119806b0b4600e40f687a7236a38cc029904b00f20a8c10c8ef506c6056a03cd303048a053c12b82331c6601e2087c067260609140a78257046601ac2d1803903da1e9c8da8e3300a60a640dc807996e6412c10c8e330be23bd45b18363074605fa035d077206245ec8478ea880cf09140a782570466014c13d81a90372019c0ec903080cf019c0a7824500a6095c13d81a9037208cc0ea807900d63c0c7ee90ab20963be414794730232429a03cc36303020be403c828f1f2e51cc7bb40799fa651cc804406b83aa019c122814f04ae06a411981c11fa640b4772947300aa16dc719803500f240243db8c8d0eee0aec80f806b1eca0cf40878dc68383095c119828f04323bd47a1947303823b2a0eac245029e014c12b827b035206e472e828f1c92016c71e4067848a053c029825704f606a40dc823300ce076414781d51c9239bc02d82191c71076683b917b1d5242bc71982190f6e3d1c40281d883730b940dc8c9f004e19820ecc363136644ac1ee843e83ab019c0d4827b048a053c12b8053051e07547bb805b01fa3bd433081b90432412a0eac067035209140a782570466014c0ec8e3303aa46d443d81b083b309ec17c805b01fa3d0c3308219037242aa0eac067051e09140a78257046616dc71991b510f607649ff81d483b309140a78257046638cc3db880500ce0a3c33688b703ab07548918d191f4d07560d4827b0232070470e83631f2d070602d82bb1e450466122814f04ae014c04c8219023203f415d86611b9206e612089aa8233091401493031f2e3dfc2d485e3048239844d54067848a053c98182570466014c17d90311fa640b472e8e330f6e46d43c7887b036240a403388b50cda352a033ce5d29a601a40338de90b52323438395cb085a40ac7b2847f023203c481381a5892606920d8c6b306fd06a6122814f04ae08cc02994a700b6061468c817312a209ec70c8959035206e414284a5036106e683b90bb22f506c6869905321a20ddcacf41a99c32534c8188fd320560d9c816418983ba078c7f541739e8e30dc77240e785760a32029c24500a60d8c10e80e71f7201dc122930303f9039e02985a9029e09142f1930304ae039c01484ad1d56267cae5828c81cf4c0c16884c900a60d8c0c48fb880a706a40b981a901ce0b44981805303620f74264821d0f6613b4a8741b185a209ec3f384ed099242d20d4c0e700b6056e0a7824502b609ec12b8233127238940c4818d03da1e9c0d491b502fd06a641682df2c5106368148e5d1eca40c481683d11fa506269818e3682ff449c82f8e331d19056e9818e370741039e981824500a624e42f8815b0132016c1468e2516c6534c0f687a70f96379402d90931e760e842f1958f250e0b5c07384a502fe0b2c5de809082b74c0c122814f00a624e412b8189043a05cc12087b3031a2f6c0ad830316c106367648fe90f1a0cac0bc82db051906261ee9303048a053c49c81730312056e741910320aa056c876418980ee2664181957309da0212029c2452606014c16581fd00a60b2c981814f058a0e844cc84c90109014e122814f2b0e014c8e9417386ea3844a694053848a053c5b981732606014c0bfc2f1048a053c12b8241260638dc48340538742014c168829b099258a48194053a3f20cac0298b6482e709140a7825704824c0c13d817923f20bc4483828d010a46944998eae829f025c0a7416b88a60b520b1c5b70f81056e1bb8894829f4c0c169814f02b60b34164825104a60ccc1988249119221e42ed8e8f133e3794171415b829e1d5c16682c905a6094430281d90c0e0cc412484ed0992056c1d082e282b714cc2bf85390381053e1988757259210141668b910c020d8c2d48251005208741248162824b032c682411b812e2e4203bc2d300664c0c065875100520b44165807701a62ea41b592c907422d9c08d805b051a50cc0f3411b80ba4c0c01480d30066032c24592c90742053c5d4811b0466068c8b6906f1e7e42ec891411b9d42093c2dd811b171e406404f8c2882373974754828f12a25224724407785a20b2c0a7805d0066032c2458751095a1b1403b811b11b61e3436f81252b1e1a8a092cd7b043a016c561411ba6062e4412093bb26623a3c0924077a60613d42f882fb061e26ac3058241048618a40f4811b0c0e16a403b891129a618ac3fd8c80829f017401980cb09164c0c3a880290afe)) (q (ReplayFast.packedGroup 6 0x3c3c0b981bb1e81097e0c28eca84a70c741ad424f822613a2122c7d71d2e0e6475242378b32373a116c9691f5508ae5f18b9f17ce00ac55642199dca40bc1f8902a835706ac753421383520e8c6c4420f96b253ec5a2420b899255e2104c5f9086107f6152801a83ef30fc263874083d32a34a468a8083cf3d44113903c83cb131c09041e39f1e0d140a2822283b325bc1c38972835b03a40d140f580aa3f4a043c0f5035900260bf80e9009a557c6c180870011068e005805b1b0500265e1804d06ca16442bb81a31d063fec8dd905522060dbc0048039055a55ac8d28178834701341b08bc30382076416885d1083e049c6a4961f02f2068c54584b083b301341b081c126aa13220eac00b1b0507060058836835305ac71c40e982fe03a40d48fd3001641d40c082271de906a615181c10ba206a435981d5204e117c32381d9116a21fc446890283b307540e083a51cb907560e081a9001606047eb808d012200e41d28d5d21aa089c7874091834a38e2046c0fd05ca05dc046809104e106a600581a9030236620e0c00b030236220dcc593205d06a615485d10b5601342568185095224bc089855b1e02032c57240e982fe03a40d49029001645bc0c082271e7d06a6005805b1b320cc4151804d1786348c365819b07e503a60bf82a30ba2002c02682bb03120614093805b099603a47f5902d1fa63b94813902f205616dc1f88465001e407c0dc84ef1fae06a4a2841b9906a36920d4c425046d03a6026812701d2016c2e8800b021a06e483a917922ce45d486a8f4508ca0a1401f81a9151216e435686b1055a0abc16a890d114e2e1a0dcc5d10372089c79e41b99bde19a4232822702e6508401c8e388353168c29481ec80eb03bc32480750ec105fe0059129201206e40d49097201205fc13d81c121da0d5c863828303023e5a0e0d0090512016c7cb417f8382061c0d490972012449c746933503821eb4446800b225244940c08f9702fe44ac4608649218e0a641ab417f8352425c80491271d1a4cd43d391b502fe17b40e0800b081a06047cb8191224a17ac858812108ce11cc1f1912122461254224417f8352425c0bf834e8383002c8049129044a43b20dcc2271e4505fe119817e835306a400591288353086c80441a5801605ae3c48e5c82b7071c095955b0641053e1d481a4826313bc1df4097812e3eaa092c5990a8a15a433a411b873a2f3208cc5850cae196ca2f410f88d60d3c6c140c99d4e3974113821b298638e2052c04b015d01e64df846080e70bcc02582b080e348540c8406780ce0b445c3406780ce2f540388c7d00ba0b4c6038a5d03960bf495687ef0fbe47441658bb680e31d4406585310dba002c384406785a20b4c12b82cb05a6301c5c3807700ce31dc18193e500ba0b4c603874d14ba24dc3fb882f0d5a12ec63388d3121235ac2c9822a80cf2edc02e82d3180e1d3449b87f30fb22e2c12c91d280bb2bac02e93031905017602e806718d2092403882d3190e524443087c326424e640fd933117ad01762a68c0911c655e464384ad00b9019e0398067181101ce0398067181214e41888079001609249f7846a80cf019cabc40798016188a039c121049201c40398a5f2606122c6418c87232e2682039c25106be302457593031906238c6434067895a15348cb805d90ae00460658ba880170044005863d04a60954014805d06262d0c16a40118016019c039863d0c7e094c12a930300ba17f430182131ef201e426480c900220b5436c86ef0262114405240c9801618f41098605049a18fc12a82c501922d3402d9433266209a2064c00b00ce01cc981807904aa01742648fb881470a3c8274097a05a45ec6ac916480cf002c033863f012e4de41b185a925920d942ff80172c76028c26494b48147002c31f82550052049204bc00b00ce4eec51380798016095402e84ec80cf16a4005863d0c7e095401493030c0a17f41098af1174e0bdc00b963b00ce0ea406489c509cd019e98180291f3a1aea008c00b0c7a18fc12982550052097c3f1400b801601cc12285a9002238d430480670e0e0acc10588cd13b2515c7064067801609145d3800b00e616a44138011801601cc2048079018601e4300800b00e60d6420280670b52091408c82570146043c04b80111336044ca09822d24be079208cc00b048a0b4c150410f80f2002c1d58072814701e40058073080a046a03cc00b00e60d6403382450b521c0c37882b3066201e42e880a30e6e07a46a4866681471bc437e8601001601cc03385a9048a00a466f816a80f309140058073191a019c20286f106624b0415986fd0e060bec30085a900524c0c03c81b90482529c23a83ad08a625f4729828080f3002c0398245191a0acc198870305f6102420280670b520e4c9818e0d046631e4321881f1c7a01e40518dbb021e3f747e9902d203e078402a85b721ce165419e8e22821f330414781450501028e729847f0cca529c035407998c23d92033c00b05a2091404b844480a741bc8b68e331d41002e04b8053260609140a782570466019c035800b1fa640b472e8e330f6e46d43c7877b100a21ec0d880791c4a3d9405194d311464022051c2fb06c632343838ee5203e40ac03d83e708fe001405180691a9501e60059303048a053c12b823300ce01ac7e9902d1cba38cc8da887b0362) (q (ReplayFast.packedGroup 6 0x5431680d9008e389407a80f102fd03d60238007002a0954316823504363dfc85790a92146175c1f2820c808f06b40038047002a18b4078c21b21520fac25b40d9808a002c051c18708d501fe0228255072601fc11a8f1707260d240048007002a002c01e862d0146329c147836d0f56222449082e70ade086c2fd83e52145028e0058e6280ff001c6cf8014808b01140058d9b095e0d3a022c007002a01061138004807f091474340078016095401f824d1cba011403f817f000e0e4c6f483a520520b840208413014605c46ca8a53093629f2051c03f00f7002c7eb4041807e09340058e1e800f011403f80e91eca05fc01f80051cba00d4126800b007a18b4003821921120104403887b204e0cfc07896011fba03d4af04007808a01fc0748f65007e001472e8035049a0054005803d0c5a010443d8883239e08847ee96011fa6407c0ef80551396001ca5490db067a01ec2eb83c30026036406b812b0c2e03b4129407f807e3974002800b0c5a57a40a7404583aa00fe01f805b1ec900fe72e810d0146054c0bf8045067200fc04c800b007a18b47e981df00aa272c00394a91c42436c23d812b04660e0c440850b2c0203b43b5807f1fb9054e20393d1013a06320a7c47b1fa5028e01f902b014605fc23e8045001600f41a987ff10fa18b402040a3a056028c00585ab029e196418c95d6829f40ac00a8255046a407c1f285d7007e002c01e862d204e17ec4428887106621f45078c96814700fc00a800b007a0954316814f02fe08d4051901e829f40c40868045069a06cc2ec827b051a529c1ab8fdc8147175c1f285fb110e21f4020ce211fa500fe00a800b007a36fc12a862d072637a472e94d307460e9411a80092052407c7b282e11e2e344c2eb83dd205640c42fd8885106615c4813849322b615dc6774015801640bc020817f007e005203ac283051e435422e917c807f002c0208075072600247d6803f1d4e1664051907480eb002c01f80411d4e166483a807502e900fe005804122de053c7538005007e1664316907502a605d60d68fac829f002c8b78ea7001600e42cc862d20ea054c0b940418b32002c0a78041008e1664005862d22de0e7c83a8e21110220141a9847702e7016c7d6414f829e058e1d18ea6829f002c83a804100b63a9c03a8fac8147002c01b862d0b6e01d41c994c5074605fc689917d051e356411b91670d5a053c249875d09c501d600580370c5a413c00380a304f60a24156917d220a0cc49e0401583ba0d24005862d000a09347eb8d83035200d4113960101d23eb48ac833d00f600ec6c48055007a054c8b780751cae0054a628ee721b6413c5c1887a82a70e940a290da80eb002c6c4803d035200141268d83007601542db8fd72c02089c8ac833d069203a47d6803503ba18b43828d99051e0db405187a70f5a0e4c8da883300ea22340de8edb21aa459c1568278824b11e41744041849a002c31680051fae36240b582272c0241d4909847a807b16640dc403b9b8a3f4a002c00b007a00141a4803b1fae58049078411003900f611980051c72002c7a28f431dea0d44719403b9dca002c7a28d7d007600141a494e5008200f201dc0050692539471c81d5054a3d0c0058f451dca169401d86ad06623bd41bb82d5087e0ab42fc8006807b3d1c77280051d963874240882c8077049479f8ee5000a38e401d83491e86539401e8ecb02a63d1c70e84811195054e0058d830d963b941528207050604cc787403d9e86002c00283490079010600580411fad049671c81451d9600147a1839f069238e401d800b007b360c0c28ef5117a058a002c03d1e7e098c7658005028a38e2002c2631d9604947a38ee506da1ebc3c78e1d007a3cfc23c8004824b002c7728d8304c63b2c01e8f3f02663c3c077828304be11cc3828f40807b00f4791812500120ea407482f3026f16ac02682a70d961cbc09b88e6824b3c8c765803d0b563d0c71c8ee5024a3cb402b8b011e1e0a0c0778152824b3b947918ecb007a38e47a185ab033600647848f3d01e22c04787828302a6015477a403d9dca3c8c7a1803d024a09ec0ba8e1c824b3d0c0dd803d9e8e04940b9803d1d96098e07481d483773d1c7a181251e4600f415d8eca824b0e4c0048ecb06da1e9c419828f0b461eb444681bd1e7a04940dd84931bcd06ee1b687ad111a0a3c2d184551e1e35c49d2412587260024765836d0f4e20cc791828f0b461eb444681bd1e7a077423f8f41100e4eec7998f45067a175c6f384931dea11542db93151e1d00f67a3803d08da3cf40dd800b1e8900f67a3803d10be1e9c3b181251e5a534471c8cd30b322fbc84d93b91ba2050c9bf80b925b2210a092cf4700863cfc791803d10be1eb444687a71066166408683a9024a06f45b28f3d22760aaa092c0431e7e3c8c1d48369007a217c3d6888d0f4e20cc2cc81bd1e7a124c71c8c2d06622fbc092826517bd06ee791803d10be1e9c2cc81dd08fe3d044038f33067a175c77a85b70a7619ac3d241539e4600f442f87af0eee1e9c2cc85ab04be002c5808f0f04c601bc7978143027e054c79e81bb1b05054e3e58ce5010e32fc0a980b3085d098e00583931bce4a5400c8f091e7a119c7a087051b05097e62c8f428377051479f82a50d96008a020c0e9069201040868f4700160a8c0468f4504be) (ReplayFast.packedGroup 6 0x452040f180022912071c001147103560008a028193000451f4029800200a2062c5f9024102a612b8199277d021e19c920b084101f647c949080eb10347f38416809f07145564033800e006e9818c3f00362f9490187f710d21d3c02e86c71595006e1989303159630fc02e84c7003655e45f2401b859a006c5658dfb00ea002c00d8251260600cc276401b9596006c02780758016017498187110a2e07da027c01b16d62b2c0058251009e016c981826b00663094532949b1db9013e02e949f0066310a00dcacb00362f9403a825116d6002c02791d306022f1a03acacb00362f94128833503a601745b5811700163e3c881805b1786044c2548a4d260600cc573949b1d0a443487880c500ca12da00dcb6b0036002c17e8bc723a600d6082804e8037071c02e83290fee21a49818c3f0e9e1b1a006d1d3061e129c388400989321452000c0350012397400086ad0016035400d902d0d963f4c01e902900aa16dc1d28dd880030004004800b0152035472e902f003640b41288fd30bf200d403a811d055a003203ac0091cba02a41c985c9074a2fd481492eb290500d60048e5d006a038a006c00b04a2092c00d82d503fa0a7408183068003002c004902f1cba03242a680a9205a55e445f920304960e9428b87f70fde3f4c41787c30bf22b94244800111c6131c00689e5010d000606a800b001240bc72e803d1de605fc05485f900ea18bc0008971003a1dcc72b8763239e0ff49dc901f25b643d41e1807d047503260058009205a00f40648fd30496006c8178e5d01520354078891714f6021c0828ef30c863fac0bf932f0ca2193c0fe9027032a057c55440f18016002481780a90bf24bac00e40c98012002c05480d51cba40bc8168fd30192164c2fc8ef3001a05fc043833f067a409c80f880722ad03260548009001640bc816862f0192021c2fc800c81c7001402d8e24819354dc3fb882f06760cf44f8901704ca106c2e489e913b60de44de400d8012002c81780a9049654dc3f987d91fa61fbc816862f1cba006c3a683170c86003481380c91db61edc402843f02fe16ac011940f03fa057c18393bf08d50326095869107da193c15b40878012002c817824b00ea39747e98055205a16dc0ef859300360c9c3d187710f9a07e415682d504f607f4153829d1ff63d947f582ff28c101d62eb85d9203e58047ee400d8c9619341f640098192038c00680750012006c0fe808701e20396112910281c70e4c064808781aa003413d80751e6207f41129054801b006c00690731d4a0154004805b1f5619a471280750b3e02a406a80e301ca021c0f68f311b561e9c0a291b504a245b436593c1040e0ab40b681f2810f3eac144822d02e2440a006c0c9001201d407280e30152016c712859f03ba03540b28f7702a605ac833817303da3cbc3d387af0f6200343e587770002051483786cb062a081c83685c3020a414c32880871d7a1e8c16b81b5209505ce144828320aa414c0b8c65b02023ffa0b5c00900b63ddc03a80d52136089410d828320aa412c1ab905282cb0154004805b1c4a03540a9811d00da0ab43bc8883077a09449de415380120e4c078c3a31a2605fa03ac00900163a9c8bc807500b63eb4147917d20ea03c40d583a5298a05fc0d0916e81e3002c03a800904f6016c7d6828321aa0a3c8be91791d4e00e406a811d01c60ab40728ffe80eb0024005817300163a9c01c91790b3207b43d7877701aa01d48b78145074a000203ac00b1d4e45e42cc80d5195a002403a817f074603c203ac04b0336006a004c00b01520014183816b1b12089c0a98393035617241d2800902fe45bc7d6807503fa0a5c1034075801601d20a9c005001605ac183803b00aa36242cc82270662115c06a80f1023a4a9c13d82ad0ef20b544418b5e8193002c7538e5d0192053e1128e828193094400d82a50016053c125800b00360b5406480f514ae08420a7c24b0036024407280e3029e03d20a0c00b1d4e089472e411da04a3b6a054c251049602a400582d10596006c9e0811d1fbe40a48b78a57044e0d3c002411d8036002c12580a901aa047452b834f000a36240d48457007600f41d289ca823b002c05486ad01aa11ac7eb891901ea06041d28e630ac205144aa40f59a823a9a054c2510496002c00d80f5015207f414e81038e2611aa054c01b020602a437c81408153002c12a824b003603d407280e305aa040c0a780a9023a56d46488c651fbd053e85882eb057e0f8a081c01b0016092c246810e81eb095400d800b0152035400280911b06362422b803b05f60a9408e803d13960b54ada839304260e94382915700125284275894e81e3035408140a98016092c2ba80a92c020d3c0028d89003606942d5803b02fe483c23d40a99fae092c2ba810f01c615ec0fe82d50152059206cc1451f1d029e2d2834280ff3b4c1138fc4808b584423484811f49001e003800b008a246485895d6808f40bc6a7917c808b001c00ac00b1b11001e126800b008a3f5c0058015000e0114023807f043611ac0bf803d0302061c731892307d611f446b8331054a412c737862b06ed01fe0238045000e00540058255069208d49e8846b0436248c07490a31efe00541f285d70b564f44005803d04aa00a431680a72bae26e42fd8319004622143218e2d2149011e03f8045000e))))) (q (q (q (ReplayFast.packedGroup 6 0x34e5aa82371502001c5ae826326062d6c26381ef076e4784540930316b6131c12f8b4f04c6001c09c8b5708320a0410784df01a5083e98182630832001c1408539040e2d6c5ac851904c608dc0038b5d15021d2c3638861105235ac1b4884f10ca22b4263813916ae09ac334800d03e2083ca778b3c84d7098c20c800705022d645408b5d16b61d2c11b86c710ce1e0443087df098e07140be800d05f62d144ca90b32699097e131825f046d04e6981813916b22a0425a8237000e2d741318b5b03de0edc8f04139950212d4244826b040e04e4135820704c6106400384ef083e0a02135c43515023554135426396a60ac400380cb0ea206fc13142df800e0952158cb530562081c9818a8116b6524443288ad000e2d544938b5727ca0952167ccc929ae1c7c1b942b1840e001c5ae8237169e2a04150c5c90e8a13541508899116656645d542a18f0a1e6430a819f25e5097e034825e850308dc5ac8b5d16a22d4c1dc882910c2357c135d30316b5099625c868b0f0e067c05f425f96b6097c6ed823684bf1d1c10c82068457032c3a894aa84330e4c03b41e980ee05e616882d309be12b409cc05f01961d440df800b05f60b2c0bc87091ace1b7409c94a1050207a41769537291a1fcc4208b8716822e4c4ce8b8c82f3145c298817880bf032c3a8800b05a60b44165880f165a1c4446e86df0a2e35942568077294a099402f81799fe2466c63a830c80bf032c16882cb0016017c0bc42158b42427a101c00b2c11075e00589c0809f072c02741c3801657da068c57501a106fe005837082cf002c0b3417d801609aa0b4c00b0b0d057600594ec8297002c84c4139801656ea09bc00b24210036005800c8243002c18887572421047e2a682ee82030a3c17340e18016459a06dc299020103462c282fc817f03847c640a9842201a454640a58b9255ea04ac21126e2086203cc17919c60a32036c7d927d61e5409581c70e9222cc346831b0292052c65a94810d7205a40778055006e16dc2ca864900da1dcc3e583050f4a583436a83fa806b4834911857d0aea12341788078803700d4340801b11cd00d6981868100362b94004800b106e43fa00dc00b00361a046579303059a00d404a9223014a0e841da84c92aa2346a052c01b054e1a046579303000e00d404a9223014a0b3471b80bf16fa126451982b1057902960bf827b001606442f98121014a38dc43883930c6502967d3847d22d50256003803500360b341538009001614c48f08ac305821ecc16d403580361a0c1c280350a62057409c403580360b141669303195e1a040048099006a38dc0e180950742386a01ac01b0cfa1a0c12f82cd053a474c1bc81d7006a001c15e849d1466034412a409587420ed411584c92af204da00dc01b00e70be48e9401b8012002c02d801b02fa12a4215846a80e329ec57b873d155100d600580090582016c56187b9000e002492582d7066a047c5a4401b801600d4ada80070196016c150800900160b541998335023e0c940398b4903210026005818706620a84003801b001a0c4c05f82630012032c09986ed0df212cc2c683908013001c0058187001a0cc4131801b017e0c4c98182b3054205bc02d817b05f6359c06d80a5076a12b4004872500e20e44249809480e315f42bf807105be529c61040958a22211c0e18aed0429002604e801b0726001c159826905420cc40c3805b02f6002c05f8095001205fc06680c704860f2422785e910a6064405440c794aa189c5be8390812b18a416b80d1085a0b3c04a401ba5da4c0c003833102de061c0bd800b00ee003418982630036031c7938c310b19031e0df80c70afe0b7c2c6401b800e0cc40058187001a098c981831500ee386c00d805b1c4a0acc04c8d1b0bf2064403887b30afa2334a918202862b001c0bf833102de061c02d817b0016384c8498c1f08fa003413181bf0afa01c4090421583220482101cf63123205fc7d68ea722ea1ad48a640a984060482000c001015104de0008214801b00040064029805204da127c001049d0c1e000867080f300a403c40a580020292033c00100cd0b8e00082e2860300046474077800201da069c02901a50bf601483e0846b000411a4139805204e217cc001094d0bde0008c7885e700a41e042f180521cba177c00118290ace00082b285db000460842eb80022e92170c00109150b7e00082ee85bb000449b42db800235ea16bc00116e50afe00084f48577000466642b180021c8a157c02907990aa60149184854300043fd4297805239ca14ac02913490a46014887684f30004aef426f8052274a134c0012865099601489d084c70004ac3425f805226da0c9c0290325095e0148984815f000405742558002095a129c00113fd09460008a06849b0004477424b800223aa122c001143908ee0008a12846f000450a421980022842109c001143d08460008a22841b00044fa4031805200c20fec00113f107e60008a0a83ef000453541f3800229220f6c001146d077e0008a46837b000452541bb800229820dcc001147506d60008a628367000453441ab8002290a0d2c001143506860008a248333000451741958002293a0bac00114b905ce0008a1882e30004502416d800228020b5c00113ed05960008a0882bf00045144153800229b208ec00113f504160008a3c8207) (ReplayFast.packedGroup 6 0x1ec045823504d2045413a407b80d602b4005823505f2016416b846b0dda1be40c0817b02de0b7c1da83af096601445f080c680d701ec02ccd85001a492a02bc0ad23a6492c00580a3001600243884029811602bc0be83110016100483c81b72845003eb0992e9048d0006025800f033600040148e2480034f3c000808300ae053c753405781060004035800f1a260e4c025819b0cd202741fe93cf095a026422e88cf00ae167c3ba87a70f5e1ea43b1877710fa039402c822521f101669fa909b038a53446e893b9281602e434591b72a16037202bc1dd1f5a380c8ac9179229a4354656833d10be015c08d80ef0f4e1d840e2813f00b20202041c00f02661b2c152833100c34c0c632400180d63d9400785ab000204cc7f580ef279e40b401e8e5d013a0ff480f804b0336344c36582a50df203ac1788643019a3f4c0418fdc8003003c04e91c90096066c80b84071a260e4c7fd86cb043e3f740008ac322fe08cc7e9806122be09bc244840312c101ae007804b033600a2007c349035a003c9e7917d2062089488382b3046601ac653827b06ae529a007c05b013a0ff4203804b279e003c491902b22ea3ea40448001047e08948808d59125a05ec52a91632582095c38b400f813a0ff4203804b279e036c7318fa31eca3eb40448001047e07741128f771f1e24b40bd8a552582095c38b8fa5001e16dc04b40db813a0ff41ee8407279e11fc09b8463051e0db43d387ad239e223406d810122b204c48bc410188fe0a3c1b687af10b6040432188a92076149206dc47f06da1eb44468d5922ce089410d810121fa42940ed864302f6000411f90cd01b60a645d7413788fe02741fe83dd203e04dc813857109e220d209bc09d080e4f3c09b82fb0e2104de816809d23920ff47fd816f08fe017480f85d7067a166c981893d0cca529c0c48d3703d2230444e87a50b860c4c103413180ba380c2b2867703b61d14357856f0c8a435422186650c2204c2023d075008e247c8bc412d8c920402062c0c500b904a611982de8137026c0598134817b071c19787f30f2a2a449c44025898204b446f937f19ae009200fc117096a107200dcd4720e9001e37586f70e0a1c040659303000e100400d8683003e02f41e582f3052a083a05ec7010e0a001c200852d28a23bfa00fc7010e0a1bdc37580070802006c1fc801f09660eba00fc67d0d0649a477f401b800e032c24680bd080214b498187050e02006c0948137057a007c1c784991f61033e26281f2803f1bdc37580070a5a032c246801b0252007c20093030e0a1c04067820f89c63c9c1a2401f87b6007c1c64137884651149184129800e0fe41da801b01964c0c09482fd19e60af2094c705000e14b41fc840126061c041da80cb1dfe3bf4a28401b800e0fe420093030e0a1c0406583af09da0ebc1a28f2702521a9a003c6f70e0a04dc00382a70036001c225820e8037006c003c0cb091a0d743828701241a3bfa000c00700010176003805c80cf001c03342e3800e0b8a17bc00705ed0ace00382b285c3001c17042d7800e0b5a17ec0070b790bbe003849684a3001c12842ed800e2aaa173c00716250b6e0038bfe856f001c63842b5800e2bfa158c00715f506d600381b48367001c0d941ab800e06aa0d0c00703410a060038a8e84ff001c60d426b800e2e5a131c007182d097e0038af282a7001c0a9425b800e2be212ac007192908de0038aba8433001c62e420f859a001c1ae82d72a260b6a0f2c055145905861d285b700aa39fc2e7404582fe21c40224031800e124c1c0837909be01740188161108d077e13e90d6835f032c76a41a7958e3a0a0c5cc7f23ad0526336827f21ad03fe6b183a51aad03b611183a506890206040842e81c7071cabe80e303be172426a84fa81c71e2c98188e31855037e1f483c481af4c0c008c00717e200740f28bf117e61d2c07181cd0aae219c436878101ae2fd40a4819d0022037a06bc01d01c62fc40e6807d0023038c00e806500c62fc45f9874b046e07344c381a70136035c0c5875100be032c00881bf06260b2c2ab8bbb01a62e84432886d04b604ac22087d9056a0adc48680ed01fd062e07181a701360074032806317e22fcc3a581cd1306261c5fa90ef29220b3c43285c30b8e22b40c58bed1aaa356c46c8cd7035e17d44ca418b803a2fc4071818b17ea5244430882917e6073487781a7046e0e4c244820f1ad626548af82271fa5083e0c58237163a4f945f441a781c600740328063046e2c745f88bf30e96062c0e681a717ea43bc05f8307059e067c0598be9121a4f940d7c01d17e2062c5fa949110ca21041c98983130e349c5f6886b1b6235520d3cbf117e61d2c07181cd0022155c0d380be802312b400893d883172f6c10c818a834f21b40ce81488317038c5f88bdb17ea073400e806900f9052600e818b029208645ed418b81c62fc40e68be9017209520a4c393003a05245f6812d0d5a038c5f881cd17e6083ca6b88651082260c4c3818b06d2124438f868f0d2631ecab685930bea21ba0c5c23726c22c720a4c20f0f32007411b8b1d17e2038c0e682550d3a067c05c8be904be137c8e083792a2206bc0d38fe1029204341d88807031600248bf425f803a2fc45f980e317b601a4945425588820b2c5d0423784660952107c01d03ca2fc209cc4070009)) (q (ReplayFast.packedGroup 6 0x1ac63a409384f61ab412e958510ca22b40f8913f15261a1c09d9422811f131411b8dcd18ea0074045c5190069020e0908087039a020c12d82ed0a3253ec9a888c2810f13143a381fd01aa055428c86d709fe213c430854e810713143a3866d039a1adcac281570b8e170c432886110ce20ec456884f112607c489f80510e361c7c344851909fe13f431b848329f606742eb88ff010e1552040ccdd23ae011627683a9008900be262866d005e1464035c51f003a00d601a812100a203540f8926f29d1014609082c9153900d6abc811d046e2adca7491e125f621841db8925156100be26287470cda09ec356854f10ca20ec2438485086600ba018c2c9156900be1a4800b005e12348d48031003a00d408983d90322060c90940359f4e54bc01a837a806314e4101805b1f5100be7d7917702ce14e4af6801c80534c0c00a8031005e034c01488e3011d00a60148280805f00a414082d3040e0054124802903420b9c05b81cd2922219c3c080dd013200c40ea40298062005402f82070052083447180d300a200bc018805f040e0054014820d2922219c449886110521f0c47180d309a6072403585f902e60c743098bab0116069496d9321248e03049cc81fb02a20ffc775823a805f00c402f8207002a00a4106949110d2238c069806b0bf205cc3a582130d1609240fc802f0da20572014c03100be0054014897d0f6a020453782492af2034a040c0150062017c014897d2b0a219442087b50102081c03488e301a6020ca6c8369049200c402f897d12c20b8a041c249161d00a6040803100be081c03585f9002a020cac287b510ce1e04014806911c6034c1a0808b01264d344c0950681270924585408b849200c400582e306f2034408740298f6a07341038a6f00522a1c9f28157150500a63da8a6f2b0a219c3c08981291a00a2041c03100be3442040c03100be3444018805f040e0054040820d11c6034c1648094810300c402f820700d6005409182291d0501ae018805f1a2200c4035851700161c44334801500be081c040808301a6238c1064083849207e47be820c8103017c10381cd29d255b4432871f115a44fa035c03100be020c00a806b039a1d2c91f931b040e020458382490655020e00a806b247e07343a5931b0106022c04983411a75024e005853922e9022e018808b011f017c103408b802a01ac91f886d0ff2269c3058a990d5a1acc90180d3066a12b4005917d0b664cbc1da406b806201ac00a408380620054009806b80be081c0358f6d0c2607e412482ba8103133c0524075800e4782009c74b039a48fc4d38a99013e46c4432886110c621b498d871f0e3a1844307860d0aaa1f7c42787bf104606740cf80b3016a000c1fa83f7067a0e8c2cb808100f613fc1e3833710421db403a87a104c21b4c009865280f70cf403d83c7066e473c3b687fd0f4210ec1a9408183ba0784117407b87761ff41a98439086e47f2009c59707460cf403d87b100ea4cd411781e105b2004c04083c7103a473c44687fd042a228c07b408189fe0eec44e821480f7208445283c7042a13fa03ac7bb0f62081499a822e80d713141224031866200c2028c24903f100c617d801501a64d043fb886900620bec00a80d326821fdc434894105f60054069800b25ea145c02881af040d01463568d10806312b44a04015806209ac108801500a2034c16f81cb223a18445bf8057800e10b2028c01504d6084419882d304922a341038b11038a1d149d09311111e02643e1930b04390056018826b0bf22dd400a835900a20cc419982d3040e015c04c853901f5014613585f916ea00c410880d311ea1fbc3ef80510452088429c800d000e116c5a5405184d6034c3a682df002a17e45ba8211027204d405c8b7f085a308c0a38004802b09ac2fc85f700620e4c1088051002a19a406582070e8a015c06982df185204d405a80b916fe4d849f2817f06d22e3441e896a80af09ac1088331059209245468b411622071409592e107064c3c5a5814d0efe52cc92f40158062014413585f916ea0054198817c80a309ac2fc8b750016026429c800708290056108826b01a623d43f982df002a18c400585ad0bf22dd42fb8031072630a409a80b1016a02e45bf842d2ba64f94314817f07960a445c6896b0fd6081a00ac031002a015c0698051040e07a41da4057866209240eb83ce80a300c4135821111ea09dc27d403196d209ac108803105a62a341508206806300c45b4826b0422034c3a688f527121fcc0cf8795151a341c979403181522da2014c24901a5008615c93eb1e4a16dc7a740179c660154654400f83463e3a003c00b001e074c18887570242001c0be88dd0e1627b40498a970042005c013808b011e453c154811306f20b0c3b34007801e048418881d30016001c0b482c10db200a40188235015a016c03a8c9d055d00c602f820301860a9c997402980160c4499682c102421d5c0e98b490126063a007c00f000e01ea007c05905ae002c00780290a6228d4a8983d307aa15d42c2901305ed00a602c82d7001e4884998806b0296022c1349223015e476c02b400f80b24cc40be81c30a7201ac0058d67030208d405682d701161f843a8809902f605bc16f93030b5a0ed41d784ad00a2031c0588029227a003c42380310fd20c0413680bf180d01ee035805905ae) (q (ReplayFast.packedGroup 6 0x45c3368cb5039e0c8c0cc4031805605d200fc01f006100ae0158051895a55e2015c02b020a1d2c27382d105d62362015c2df0022137c0788051058a057c189802a80a30b7c00881b909be03c43a582bf095a00a4175866d237a057cada82df002206e400391e105f203247d7851922ee06140d1403781320b7c00883930466002c6c4809128da00ea017c063028600dc6008bfd17f2262c16780bf1aaa09946e880b31b610046035802f00220142023c1e7231900fe0348fec802300bc0058d89002200bc1d28090805f01ac00883a100d6004411a842d005e00fc0258047047e02245d18a54808f004403583a1002201ac0238d13001601c2023c06b0022002c023807181da0f5a023c06b00220dbc03882330016016c023814080e301ac112805b031901660058f8b1ebe089c763404f801603ca008c24900210066005910322f20894816401180d60044005801922dd00ce29c800c80334c0c00c86ad0991004698180330bf20064356804f0a720042027c31f1a3500460089303003200cc3a2805900e2013c47a92ef01c62b02038c019037a033cabc4011a60600cc2fc801100e201666118059085901c69818be300321ab473a93030066002c0f68bdd17c607bc05c83b7017e026441f406f8016088c76180171b0e0a7a035d30327ae0062034c00b21be089c788401980ee0062028c00b12f100767218f37074a254a00cc01d2606006402884ed06dd014698184ed0992070200cc01d003204f401f40198032014417d801d00d601a455e930304162bf2035c0f1004e071c19487f710d2252498181f680a304f400e83a106920da400c801d00d61324028406b827a002c0d493550011014615f83a7102a204c3fc886705de09fc0789585183100be005891901ea3f5c1d183a502fe00047ef4019866200740d182cd0052092419883330016006402893bf005e0bd453391030512410a028cbb1043900be00593bf005e000407f40198032206200ed30300ee0072024c00b131a0764022c2df046616dc0fa401d9866310400580490a2e147c28c8045184e30f400691e124960072024cc41032a0734019874b247e4c6c5948249117e2f9a022cc410a2e146461e86dd02d200345e4846f02fd00d600c93be805f358c20583a314ce440c85b8217295d00761fe8fd68007000c00e401985a6075c124830902320b2416685db091a0d3a00ac05d00060074981800b0562005428b851904b6003436e812100ea0bb4115823726da239200ad3030029000e00193030562017428f801580ba0ac445f82370622017c15a80190091000e0178027013e17e400a8035008a1d140139303001a245448b82bf1572026c61485170a6223d488e90e3026a000c5748af70fee1c742e4819d016a1d9421c87ec808b00d400a87450bf2009c04f802f2606245448b82bf15722aa404d8c2911ea4474871813505fe000c3f785c90b8e02d403787650fbe1dcc3698304806b4c0c3ab803523a60be40df4035805e0484013824900e2012200ac02f004e011417d8311006a4c0c55c874d065a01dc189830f0fde005403a82cb15521f7c57b91d1153d01261668028808b00bc02f8035a6062bf2018c2d1005100be013809f004e07342fc88f1005e0b8453f803102ae29ca018c0270bf223c401782df05c229fc1648a710d1a0b3401488f711e61d2c1c9807514f2146c6af91b10aaa219405980b500061f640978764805f00bc018802707ba00142fc9309001601d456e805b0012146c8178fad220a0a2400940318bf2009c98481cd158201dc0ab8ae2805f17e41ee802f0c52002c0138005085a4d84ad58235015e3a9c0bf80491fca40bc7d680a72b0a45bc43384931126038431a8163068d00be01381cd005e00c403b8ac502ae2bd2018c90f0bf2009c98481cd0e960e4c03a8aef0a36357c10491b10aaa269c4308863033a02cc05a80030e3a183c306884f1046140427f83f70b2e01ea017c5f9004e0f74314800b039a001421693612b5608d405783691d4e05fc024826522f241d42cb902f1f5a0e8c1a190a0804f00c403a802f04a24c0c0b8874b004e00a406a80cb00be1d440df82fb062207f408e82cb05ba10a40b5402f804e00a4981802f02e100c69818171004e00a403b802f82ca00641294027859a04740139303038605c433480cb04a60594262808b18e9009e981801d02e2094c28f88bf059a047200cc66d098a006401a802f08660114013825f04ba00c2022c90502d900d600c86ad072e00d2017c4c50e8e00bc02281cd2b0a154c8d4851904b5011600c866d02da0114776811c808b00640b6802f055a13143a3866d26e622c4422819700a100be00c866d10ca22b4022802f1ab605b2022c0190cda356c12f402f8032131412e82c9156a009e3458034803301ac017810d0a9a09ec3568083003256d4356827b0a9a00bc086806b010600642628045004d00d626287470cda44fc99988b1003a21a401a85190a9d01164a788cf0662348a013c02f021a1314336827b21ae0524141827929d255e443288ad03e22a4c1888ffa80330be4040827304e21a8400c8027089a011414b408380d600bc086854d00161314356800d23a6145c29c82f918ea00744e0808126661a34549406b80d600346d691d280d710cc01784c50cda09ec89e8083011e024c04382eb09de) (ReplayFast.packedGroup 6 0xa1c009c00920f5003e0018005054a09ec00582a31d86258c3d391b5059a0b7c006822704660e4c007807f1b820494027400f9c663bdc77d80431d8900260948e32800b001400a800f0012016c0008029000e3a747748013004a16641d2803905be011411986ad002e00cc26684c10b1a0c0c6014009801e00a40c08009001e0b7c0c080010052001c01c801d004e4c0c0f5801f006a08b200fc01f005100d61198017008a3ca4356858c804f001c1d2822c803b001c4a7400f8016009c111800f003a009c01a8bc307260134011800b00523ee416f83d703d63bfc6c3804504821ab456c932f0eaa40549384035801600a40038e9d1dd2004c1d282df046601bc0f1814504fa0162012c007004a0a244574025800e0092013c00f0b56002c0038027251e0134376818526b212a407c81770996064c01a86c9284500d62138243049d009e00e800f000e009c065858d0461009e0058029000e2e24141803e803f001c82982831eed002600380091c91007600780070d960182009c0071d060a2413e8e44801f002c01480070026003c19888e100b60b1c009800703fe089c013400f801e0056001802e801f00a40078001002a016c01a40158002002c2318007207206047218f371f5e254c00e82850d6601147b9400f8052004c0058463000e003c0019103034e278485e83a5002a07fa009c0070516077a007c00f069203a2007c0291072001e007801f00b6004c0038029007a0a32007c3310076004c01e800e807704cc007c00f0026007c000804b000e504c01ac0291ce208f474191031f1e00cc1858039051e416c0948016801f007c16f8013030e001c1ab8001279e012c0148349260600d41658d6711a20424572800e806b004c00f8187000e4f3c72f958305a9007e00f865b000e00ea00fc0350662001c00f865b007700ec009403d8b5600c201dc0cb265d007e00f8035800e00a40738012803f002c003801305be007c02680fd030a02346b388d0803f001c001800d006a0b2c005801f03a20b940c5930315ca011a00fc0070006003401a82cb0726002c2318029051e007c5c482e5031608c201ac3930016118c01a801e806f41f47198eb6806b0b9437140199ef606c47de400780260a6401a82cd05be0a6c14e801107264f3c2318233000200647128159028208940034035853209ec005829b053a0b3476182df12c608cc3d391b507ae088c7198d868067036474140138026000c1da80108063017ca07402f876a0032015c3930019009e14290c28047032c01140259f1e0a0c8284021a11a0ba200fcb9503a225744c686b30091006e0ff822319360d144d183d7002b1acc0224013800a0b7a007d02922e2021414780e91f4d003600882de80130a0c73b4007a0ea40bc7d68e330512531a001c06b00ea001c00493030016000c00282df1826098c2168bfd001a20fc4f380d6801b4c0c004806b00060014081800705be10b45fe80b904c62ae40e280751826026406e877d10520ee401280d68007000c002c3110016092423580351b05000e004802501ae000c002809f014200da001c009004a035c001800705be08cc1c99303001600047128e9b0322006c0c3805f0026005c00c400380124c0c01280d70006007c009809f00be06040024009895a55e419382df00120044003842d2606002c0128003001e137c0bc805f00ce0c0c0c280e90ba608e462a400980120c9c16f8011000e10b4981800b000a0e4c1198ec31b1206a401e803b2952005c02286ad0019002619382df002200540128008802b0c9c16f80110132001c216930300be003c00a874d004e0a4c56f400f800e002c00f8013001a095415b80b904da026404f883f043100360e382ef0fea224c3fb87830fe622b43ec87950026007c256874d001a0bec18182ff0052003c9bb8bd318e61b7c133815b1769003e11485f901ba02e45e980331891003616f80110016008403a830f001a01cc8e98e830a72199487e9107220a068c06291ad19a6003a012c00b000e14e420680010825008616f9553003e004ca9b87f511261fbc3ef87f7105e1d340088233095a02f404d806500c601d4010900117324ddc9508d6b044216d4273802517b24b34649402586d21fbc3ef87f30fb20e4c244915f276e0ae4406881b01be4b345ce8cc32b690086a9b87ef0fbe1fcc3ec88410e9a0b7c11989db13ae31cc5e98c6f1e4a47fc96685c30b8e0964100802518da56d45da812b004202ea009c01f095a00ac12e8031003e00ac3a582bf05be004411984ad0016001c03a842d17f630044c5898f059e01f42e1806500c6004c29c863b0826026408f819f01662434017848917ee044428c84a11b8e41a2009c01f095a561443288ad057e002c06b809f0bf226ec28d80050e3e004c8ba818300120a3433491b68063007c256802b2b0a219c3c0874b00160c1c0f789eb01320edc41f80d68057014413f8747003e0b7c00884ad0016139c01593e505b60c1c04c8007107d00ae3a3801f05be004425680d7013e0c1c02b82da803f0b7c008801f036606ac01588e302a500ae0d9874f095a137c02e81b502f2045c083401f85be004401581030062137c033801f037500c601581030e9a092c12682df00220e4c25681f72a6e1fcc3fc87d90062139c0348029058a066403682b880d31f4408181f7057e)))) (q (q (ReplayFast.packedGroup 4 0x240a28d0f0a4e41fa004c0091ef5004e00580150002001413d9335003a1e9c8da82cd0025007600a805b044a00540078f8f000a001c15593d104f600e400e83a505d211cc880401d800243fa00ac00f0016088c005800f07ae01040059075000a0b3413d80152669006623991a2801f0014166800b000e0a8c152800f0002061c16f8233003200747278e7b1d7e3b040968eb8803b3a9c75480071c920db43d6888d003a4f8473b401d800e39e40968eb08033001413d80070072258c3d787ad0f1e223400c917b003a462c87294b11f890076002827b000e007400f88c501de434a00fc00721ba04b48c3401d800e3e247dd839b1f810066002827b0072258c3d787770f4e46d4719801d20f600641438f7a803b1e9c8da8e330072001413d801d1f5e00dc84083a5004100763d391b51c663ddc1438052801f002c00282a5054609ec76189630f5a22340078003003a001c8be8ebf1ca239f49f08eb4803b003c68f800505460a9413d800b1d86258c3d6888d001e000c11380071c8238a471793e11c7500563d391b50011003e00282a504f6002c1518ec312c61ebc3c780070006003c00a918b21ca3f14a589190802b003c0018005054a09ec00582a31d86258c3d4887d0f5e1ddc3d391b5059a005400cd0851f5e07948c640158032) (ReplayFast.packedGroup 3 0x1c814400984f601e2003c023015500160018029059a0004814802905be001415180070022016c00082a714b60a8c1c9822307ae006c0ff82290d6601147ea4005800a0b7c0008011072608cc7128e5d205a005c7e9400780023fea002c0011a8a3972000c0050002000c166802e800300140058007001e0054009800900b63a0c00082251d7d0006000800504f6001c2cc82251cfa3ad475d80191ca1002600a805b001e001c0028015002600248818001059a002c13d82252106462c8c78fc500aa0514239802b0059004e9e881830555002600a805b0016001413d93350f5e1ddc00e878f0f4e46d41668013074a)) (q (ReplayFast.packedGroup 2 0x42a007c33104f60ccc21e800f27e601344d8826f0492586410e400f84f620648ae88e1059209c2003c003076a001413d8007009a17446a4812701f2003c00881af030a017a008c00105aa02ac814400fac464de43939422800f000498180070d5a40a47b28fd31cba40bc816859302c1001e00082d5031a) (q (ReplayFast.packedGroup 1 0x34002c003000a001c198800f00120ed402d85ab0062233a004c00f000e0cc40048004801f0ed40038331000a09ec199843d001e12a42d5803123a6) (ReplayFast.packedGroup 0 0x58005000e0cc4981805f000613240009028800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32099 : (runProg 6 (evenMask 217) (s32099,get4 s32099 0) p32099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h78 h84 h86 h88 h92 h104 h106 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R (R Z7245 u82 82) u116 116),(R u1 Z3 1)⟩,⟨(R u22 Z1032 22),(R Z4745 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1959,Z5730,Z1959,Z1959⟩,⟨(R u126 Z2787 126),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u1 Z212 1),Z3799,(R Z7394 u83 83),(R u1 Z212 1)⟩,⟨Z1295,(R Z4968 u76 76),Z1295,Z1295⟩,⟨Z2156,(R Z5845 u106 106),Z2156,Z2156⟩,⟨(R u126 Z3004 126),(R Z6829 u68 68),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4074 u76 76),(R (R Z7714 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R u22 Z1505 22),Z5418,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2319,Z6100,Z2319,Z2319⟩,⟨(R u126 Z3220 126),Z6937,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u78 Z714 78),Z4516,Z7836,(R u78 Z714 78)⟩,⟨Z1800,Z5564,Z1800,Z1800⟩,⟨(R u113 Z2532 113),Z6342,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7080,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7267 u82 82),(R u65 Z25 65)⟩,⟨(R u22 Z1086 22),Z4821,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2002 u40 40),Z5756,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),Z6696,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u22 Z266 22),Z3847,Z7459,(R u22 Z266 22)⟩,⟨Z1324,(R Z4989 u76 76),Z1324,Z1324⟩,⟨Z2230,(R (R Z5927 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u14 14),Z4316,(R (R Z7748 u40 40) u104 104),(R Z485 u14 14)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5460,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2369 u62 62),Z6155,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u63 Z3244 63),Z6993,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4540,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨(R u49 Z2549 49),Z6499,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,Z7136,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7289 u82 82),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),Z4855,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,Z5784,Z2104,Z2104⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6730 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R Z7585 u116 116),(R u15 Z320 15)⟩,⟨(R Z1393 u83 83),(R Z5013 u76 76),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2252,(R Z6022 u68 68),Z2252,Z2252⟩,⟨Z3100,(R (R Z6882 u68 68) u116 116),Z3100,Z3100⟩⟩,⟨⟨Z574,Z4370,(R Z7766 u116 116),Z574⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5517,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4578,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1893,Z5660,Z1893,Z1893⟩,⟨(R (R Z2645 u83 83) u116 116),Z6550,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3531,(R Z7167 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3758,(R Z7356 u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1254,Z4890,Z1254,Z1254⟩,⟨Z2140,Z5814,Z2140,Z2140⟩,⟨(R u113 Z2955 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4014,Z7626,(R (R Z379 u24 24) u40 40)⟩,⟨Z1470,(R Z5033 u76 76),Z1470,Z1470⟩,⟨Z2285,Z6070,Z2285,Z2285⟩,⟨(R u127 Z3162 127),(R Z6908 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4426,(R (R Z7818 u40 40) u104 104),(R u79 Z657 79)⟩,⟨(R Z1760 u106 106),Z5542,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7042 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4653 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,Z5711,Z1930,Z1930⟩,⟨(R u113 Z2732 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R Z7198 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z7 1)⟩,⟨Z1064,(R Z4749 u76 76),Z1064,Z1064⟩,⟨Z1969,(R Z5735 u106 106),Z1969,Z1969⟩,⟨(R Z2802 u86 86),(R (R Z6650 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7419,(R u65 Z226 65)⟩,⟨Z1305,(R (R Z4972 u76 76) u106 106),Z1305,Z1305⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R Z6837 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4084 u76 76),Z7718,(R u65 Z452 65)⟩,⟨(R u126 Z1530 126),Z5422,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2340,Z6112,Z2340,Z2340⟩,⟨(R u126 Z3224 126),(R Z6943 u116 116),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u78 Z718 78),Z4520,Z7845,(R u78 Z718 78)⟩,⟨Z1812,(R Z5569 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2536 113),Z6408,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7104 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u22 Z1096 22),Z4827,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2024 u104 104),(R Z5761 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6713 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u78 Z284 78),Z3858,(R (R Z7470 u40 40) u104 104),(R u78 Z284 78)⟩,⟨Z1333,(R Z4998 u76 76),Z1333,Z1333⟩,⟨Z2240,(R Z5960 u68 68),Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4328,(R (R Z7752 u40 40) u104 104),Z512⟩,⟨(R (R Z1627 u24 24) u28 28),Z5471,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u126 Z2377 126),Z6168,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3250 127),Z6999,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4546,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1846,Z5611,Z1846,Z1846⟩,⟨(R u113 Z2573 113),(R (R Z6508 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R (R Z7154 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R Z7296 u83 83),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4861 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2121,Z5792,Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3934,Z7592,(R u79 Z340 79)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5017 u76 76),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨(R u92 Z3110 92),Z6891,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z588 u28 28),Z4378,(R (R Z7778 u40 40) u104 104),(R Z588 u28 28)⟩,⟨Z1712,(R Z5525 u106 106),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7023,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4594 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1899,Z5670,Z1899,Z1899⟩,⟨Z2664,Z6556,Z2664,Z2664⟩,⟨Z3542,Z7172,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z159,Z3762,(R Z7366 u83 83),Z159⟩,⟨Z1267,Z4898,Z1267,Z1267⟩,⟨Z2144,(R Z5820 u106 106),Z2144,Z2144⟩,⟨Z2965,(R (R Z6774 u68 68) u83 83),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4030,Z7632,Z406⟩,⟨Z1480,(R (R Z5038 u76 76) u106 106),Z1480,Z1480⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6075 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 Z3208 126),(R Z6913 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4470,(R (R Z7822 u40 40) u104 104),(R u78 Z702 78)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u49 Z2515 49),(R Z6280 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7048 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z881 22),Z4679,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1934,Z5717,Z1934,Z1934⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,(R Z7216 u82 82),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R (R Z7254 u82 82) u116 116),(R u1 Z14 1)⟩,⟨(R Z1072 u86 86),Z4813,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1973 u104 104),Z5740,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2814 63),Z6658,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,Z7440,(R u65 Z237 65)⟩,⟨(R Z1310 u28 28),(R Z4977 u76 76),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2214,Z5860,Z2214,Z2214⟩,⟨(R u63 Z3031 63),(R Z6843 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z463,(R Z4098 u76 76),Z7729,Z463⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5427,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2344,Z6132,Z2344,Z2344⟩,⟨(R u126 Z3228 126),Z6966,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u78 Z722 78),Z4524,(R Z7852 u116 116),(R u78 Z722 78)⟩,⟨Z1817,Z5575,Z1817,Z1817⟩,⟨Z2541,(R (R Z6422 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3420,Z7123,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4838,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2029,(R Z5771 u106 106),Z2029,Z2029⟩,⟨Z2870,(R Z6720 u68 68),Z2870,Z2870⟩⟩,⟨⟨Z300,Z3863,Z7481,Z300⟩,⟨Z1356,(R Z5004 u76 76),Z1356,Z1356⟩,⟨Z2244,(R Z5970 u68 68),Z2244,Z2244⟩,⟨Z3082,(R Z6874 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),(R Z4341 u106 106),(R Z7756 u116 116),(R u15 Z531 15)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5481 u106 106),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6190 u82 82),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R u127 Z3254 127),Z7007,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4560,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5622,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2595 49),Z6520,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,Z7158,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7321 u83 83),Z88⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4869 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5799 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6746 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3994,(R (R Z7614 u40 40) u104 104),(R u79 Z346 79)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5023 u76 76),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2260,Z6042,Z2260,Z2260⟩,⟨Z3124,Z6897,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z631 15),Z4398,(R Z7794 u116 116),(R u15 Z631 15)⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨(R Z2476 u40 40),(R Z6230 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7030,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4610,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1911,(R Z5680 u106 106),Z1911,Z1911⟩,⟨(R Z2672 u20 20),Z6566,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3566,(R (R Z7179 u82 82) u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3767,(R (R (R Z7379 u40 40) u83 83) u104 104),(R Z166 u20 20)⟩,⟨Z1282,(R Z4953 u76 76),Z1282,Z1282⟩,⟨Z2148,Z5832,Z2148,Z2148⟩,⟨(R Z2987 u62 62),(R Z6788 u68 68),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,Z7692,(R u1 Z415 1)⟩,⟨Z1491,(R Z5043 u76 76),Z1491,Z1491⟩,⟨Z2300,Z6084,Z2300,Z2300⟩,⟨(R u126 Z3212 126),(R Z6917 u83 83),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u78 Z706 78),Z4478,(R (R Z7826 u40 40) u104 104),(R u78 Z706 78)⟩,⟨Z1787,(R Z5552 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7052 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z935,Z4715,Z935,Z935⟩,⟨Z1944,Z5721,Z1944,Z1944⟩,⟨Z2753,(R (R Z6634 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3615,(R (R Z7224 u82 82) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7260 u82 82),(R u65 Z21 65)⟩,⟨(R u22 Z1082 22),Z4817,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6674,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3832,(R Z7450 u116 116),Z247⟩,⟨(R u92 Z1315 92),(R (R Z4984 u76 76) u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2223,Z5895,Z2223,Z2223⟩,⟨(R u127 Z3045 127),(R Z6851 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4108 u76 76),Z7736,(R Z481 u14 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5436 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2349,(R (R Z6144 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z6987,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4532,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1826,Z5582,Z1826,Z1826⟩,⟨(R u49 Z2545 49),Z6442,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,Z7131,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R (R Z7284 u82 82) u116 116),(R u1 Z38 1)⟩,⟨Z1148,Z4850,Z1148,Z1148⟩,⟨Z2090,Z5777,Z2090,Z2090⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6724 u40 40) u68 68) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,Z7578,(R u15 Z309 15)⟩,⟨(R Z1366 u28 28),(R Z5008 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2248,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2248,Z2248⟩,⟨(R Z3094 u28 28),(R (R Z6878 u68 68) u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z556 79),Z4350,Z7761,(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6199 u82 82),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨(R u127 Z3258 127),Z7014,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4572,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,Z5653,Z1873,Z1873⟩,⟨(R u49 Z2607 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3506,Z7163,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R Z7351 u83 83),(R u1 Z101 1)⟩,⟨Z1235,Z4879,Z1235,Z1235⟩,⟨Z2135,Z5807,Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,Z4006,Z7618,Z364⟩,⟨Z1452,(R Z5027 u76 76),Z1452,Z1452⟩,⟨Z2264,Z6058,Z2264,Z2264⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6902 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4410,(R (R Z7801 u40 40) u104 104),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1751,Z5537,Z1751,Z1751⟩,⟨(R Z2501 u104 104),(R Z6252 u83 83),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3295 127),(R Z7035 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4634,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1922,Z5703,Z1922,Z1922⟩,⟨(R u49 Z2707 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z7192 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R Z7387 u83 83),(R u1 Z200 1)⟩,⟨Z1287,(R Z4961 u76 76),Z1287,Z1287⟩,⟨Z2152,(R Z5840 u106 106),Z2152,Z2152⟩,⟨(R Z2991 u62 62),(R Z6813 u68 68),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4064 u76 76),(R (R Z7698 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1497,(R Z5048 u76 76),Z1497,Z1497⟩,⟨Z2313,(R Z6092 u116 116),Z2313,Z2313⟩,⟨(R u126 Z3216 126),(R Z6930 u83 83),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u78 Z710 78),Z4498,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u78 Z710 78)⟩,⟨Z1796,Z5557,Z1796,Z1796⟩,⟨(R u113 Z2528 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7062 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R Z941 u20 20),(R Z4739 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1955,Z5726,Z1955,Z1955⟩,⟨(R u22 Z2769 22),(R (R Z6639 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3619,(R Z7239 u82 82),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z7246 u82 82),(R u1 Z4 1)⟩,⟨Z1038,(R Z4746 u76 76),Z1038,Z1038⟩,⟨Z1960,(R Z5732 u106 106),Z1960,Z1960⟩,⟨(R u126 Z2790 126),(R (R Z6645 u40 40) u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R (R Z7395 u83 83) u116 116),(R u1 Z213 1)⟩,⟨Z1296,(R Z4969 u76 76),Z1296,Z1296⟩,⟨Z2157,(R Z5847 u106 106),Z2157,Z2157⟩,⟨(R u126 Z3009 126),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4076 u76 76),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u65 Z447 65)⟩,⟨(R u22 Z1511 22),Z5419,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2326,(R Z6102 u82 82),Z2326,Z2326⟩,⟨(R u126 Z3221 126),(R (R Z6939 u40 40) u104 104),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u78 Z715 78),Z4517,Z7839,(R u78 Z715 78)⟩,⟨Z1801,(R Z5566 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2533 113),Z6344,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7096,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7268 u82 82),(R u65 Z26 65)⟩,⟨(R u22 Z1093 22),Z4822,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2015,Z5757,Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6698,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u14 14),Z3848,(R (R Z7461 u40 40) u104 104),(R Z269 u14 14)⟩,⟨(R u92 Z1326 92),(R Z4992 u76 76),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2236,Z5931,Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u78 Z491 78),Z4318,(R (R Z7749 u40 40) u104 104),(R u78 Z491 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5464,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2370 u14 14),Z6162,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u63 Z3247 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4542,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,(R Z5601 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2550 49),Z6504,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R (R Z7145 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R (R Z7290 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R u88 Z1165 88),Z4856,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2105,Z5786,Z2105,Z2105⟩,⟨Z2912,(R (R Z6731 u68 68) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3884,Z7586,(R u79 Z328 79)⟩,⟨(R u92 Z1421 92),(R (R Z5014 u76 76) u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2253,(R Z6024 u68 68),Z2253,Z2253⟩,⟨(R u92 Z3101 92),(R Z6884 u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z576,Z4372,(R Z7767 u116 116),Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z758,Z4580,Z758,Z758⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨Z2652,Z6551,Z2652,Z2652⟩,⟨Z3536,Z7169,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3759,(R Z7357 u83 83),Z146⟩,⟨Z1259,Z4891,Z1259,Z1259⟩,⟨Z2141,(R Z5817 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4018,Z7629,(R u88 Z382 88)⟩,⟨Z1471,(R Z5034 u76 76),Z1471,Z1471⟩,⟨(R Z2289 u106 106),Z6072,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3163 127),(R Z6909 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4432,(R (R Z7819 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1761,Z5543,Z1761,Z1761⟩,⟨(R u49 Z2510 49),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z7043 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R u113 Z2733 113),Z6608,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3593,(R (R Z7199 u82 82) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7251 u82 82),(R u1 Z9 1)⟩,⟨Z1065,Z4799,Z1065,Z1065⟩,⟨Z1970,(R Z5736 u106 106),Z1970,Z1970⟩,⟨Z2806,(R (R Z6651 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3814,Z7434,(R u65 Z227 65)⟩,⟨Z1306,(R Z4973 u76 76),Z1306,Z1306⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R Z6839 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4086 u76 76),(R Z7724 u116 116),Z455⟩,⟨(R u78 Z1532 78),Z5423,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2341,Z6120,Z2341,Z2341⟩,⟨(R u126 Z3225 126),Z6945,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u78 Z719 78),Z4521,(R Z7846 u116 116),(R u78 Z719 78)⟩,⟨Z1813,(R Z5570 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,Z7105,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4829,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2025 u104 104),Z5764,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R (R Z6714 u68 68) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z288 78),Z3859,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u78 Z288 78)⟩,⟨(R Z1339 u82 82),(R Z4999 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2241,(R (R Z5962 u68 68) u82 82),Z2241,Z2241⟩,⟨Z3068,(R Z6869 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),Z4332,(R (R Z7753 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5474 u106 106),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u78 Z2378 78),(R (R Z6172 u82 82) u83 83),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3251 127),Z7000,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4548,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5613,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2575 113),Z6512,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R (R (R Z7300 u40 40) u83 83) u104 104),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4864,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2122,(R Z5796 u106 106),Z2122,Z2122⟩,⟨(R u49 Z2926 49),(R Z6742 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3974 u76 76),Z7596,(R u79 Z341 79)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5018 u76 76),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2257,(R Z6034 u82 82),Z2257,Z2257⟩,⟨(R u92 Z3113 92),(R (R Z6894 u40 40) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z590 u28 28),Z4379,(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z590 u28 28)⟩,⟨Z1723,Z5528,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6222 u82 82) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z7026,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4605,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,(R Z5673 u106 106),Z1900,Z1900⟩,⟨(R Z2669 u20 20),(R Z6558 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3553,(R (R Z7173 u82 82) u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R (R (R Z7370 u40 40) u83 83) u104 104),(R Z162 u20 20)⟩,⟨Z1268,Z4899,Z1268,Z1268⟩,⟨Z2145,(R Z5821 u106 106),Z2145,Z2145⟩,⟨Z2968,(R Z6782 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),Z4033,Z7689,(R u1 Z408 1)⟩,⟨Z1481,(R (R Z5039 u76 76) u106 106),Z1481,Z1481⟩,⟨(R Z2293 u76 76),(R (R Z6076 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3209 126),(R (R Z6914 u82 82) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4472,(R (R Z7823 u40 40) u104 104),(R u78 Z703 78)⟩,⟨Z1770,Z5548,Z1770,Z1770⟩,⟨(R u49 Z2516 49),(R Z6288 u83 83),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R Z7049 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u22 Z882 22),Z4680,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1941,(R Z5718 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3603,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R Z7255 u82 82),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),Z4814,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1974 u104 104),Z5743,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R Z7441 u116 116),(R u65 Z238 65)⟩,⟨(R Z1311 u28 28),(R Z4980 u76 76),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2217,Z5864,Z2217,Z2217⟩,⟨(R u63 Z3035 63),(R Z6844 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z473,(R Z4100 u76 76),(R Z7730 u116 116),Z473⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5428,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R u126 Z3229 126),Z6982,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4526 u106 106),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u49 Z2542 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,(R Z7125 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7278 u82 82),Z35⟩,⟨Z1129,(R Z4842 u106 106),Z1129,Z1129⟩,⟨Z2083,(R Z5772 u106 106),Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6721 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3864,Z7484,(R u15 Z302 15)⟩,⟨Z1361,(R (R Z5005 u76 76) u106 106),Z1361,Z1361⟩,⟨Z2245,(R Z5988 u68 68),Z2245,Z2245⟩,⟨Z3085,(R (R Z6875 u68 68) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),(R Z4342 u106 106),Z7758,(R u79 Z550 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5488 u106 106),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u126 Z2388 126),(R Z6192 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3255 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4561 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5623,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2596 49),Z6526,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R (R (R Z7325 u40 40) u83 83) u104 104),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4871,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5800 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2935,(R Z6747 u68 68),Z2935,Z2935⟩⟩,⟨⟨Z349,Z3996,(R (R (R Z7615 u40 40) u104 104) u116 116),Z349⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5024 u76 76),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2261,Z6044,Z2261,Z2261⟩,⟨(R u63 Z3137 63),(R Z6898 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4402,(R (R Z7798 u40 40) u104 104),(R u15 Z632 15)⟩,⟨Z1736,Z5534,Z1736,Z1736⟩,⟨Z2477,(R Z6232 u82 82),Z2477,Z2477⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7032,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4622 u106 106),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1918,Z5683,Z1918,Z1918⟩,⟨(R Z2673 u20 20),Z6568,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3569,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3769,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R Z167 u20 20)⟩,⟨Z1283,(R Z4956 u76 76),Z1283,Z1283⟩,⟨Z2149,Z5833,Z2149,Z2149⟩,⟨(R Z2988 u62 62),(R (R Z6790 u68 68) u116 116),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4061 u76 76),(R Z7694 u116 116),(R u1 Z424 1)⟩,⟨Z1494,(R Z5044 u76 76),Z1494,Z1494⟩,⟨Z2302,Z6086,Z2302,Z2302⟩,⟨(R u126 Z3213 126),(R Z6921 u83 83),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u78 Z707 78),Z4482,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u78 Z707 78)⟩,⟨Z1788,Z5554,Z1788,Z1788⟩,⟨(R u113 Z2525 113),Z6315,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z7055 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R Z938 u20 20),Z4716,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1947 u40 40),Z5722,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2756,(R (R Z6635 u40 40) u104 104),Z2756,Z2756⟩,⟨Z3616,(R Z7225 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R (R Z7262 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R u22 Z1083 22),Z4818,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1998 u40 40),Z5750,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2837 127),Z6676,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3837,Z7451,(R u22 Z250 22)⟩,⟨(R u92 Z1317 92),(R Z4985 u76 76),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2224,Z5903,Z2224,Z2224⟩,⟨(R u127 Z3049 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4116 u76 76),(R (R Z7741 u40 40) u104 104),(R Z482 u14 14)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2350,Z6148,Z2350,Z2350⟩,⟨(R u63 Z3237 63),Z6988,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4534,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1827,Z5584,Z1827,Z1827⟩,⟨(R u49 Z2546 49),Z6444,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7132,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R Z7285 u82 82),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R Z4852 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2093,Z5779,Z2093,Z2093⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6726 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R (R Z7581 u40 40) u104 104),(R u15 Z314 15)⟩,⟨(R u92 Z1370 92),(R Z5009 u76 76),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2249,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2249,Z2249⟩,⟨(R Z3095 u28 28),(R Z6879 u68 68),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4354,Z7762,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2401,(R Z6204 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7015,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4574,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5654,Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R Z7164 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,(R Z7352 u83 83),(R u1 Z104 1)⟩,⟨Z1236,(R Z4884 u106 106),Z1236,Z1236⟩,⟨Z2137,Z5808,Z2137,Z2137⟩,⟨(R u113 Z2947 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4007,Z7622,(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5029 u76 76) u106 106),Z1464,Z1464⟩,⟨Z2273,Z6060,Z2273,Z2273⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6904 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4414,Z7810,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1754,Z5538,Z1754,Z1754⟩,⟨(R Z2502 u104 104),(R Z6256 u83 83),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3296 127),Z7036,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z811,Z4635,Z811,Z811⟩,⟨Z1923,Z5708,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3577,(R Z7193 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R Z7390 u83 83),(R u1 Z201 1)⟩,⟨Z1288,(R Z4962 u76 76),Z1288,Z1288⟩,⟨Z2153,(R Z5841 u106 106),Z2153,Z2153⟩,⟨(R u126 Z2992 126),(R (R Z6815 u68 68) u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4066 u76 76),(R (R Z7705 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1500,(R Z5051 u76 76),Z1500,Z1500⟩,⟨Z2314,Z6094,Z2314,Z2314⟩,⟨(R u126 Z3217 126),(R Z6931 u83 83),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u78 Z711 78),Z4502,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u78 Z711 78)⟩,⟨Z1797,(R Z5559 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2529 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7066 u83 83),Z3378,Z3378⟩⟩,⟨⟨Z1023,(R Z4740 u76 76),Z1023,Z1023⟩,⟨Z1956,Z5727,Z1956,Z1956⟩,⟨(R Z2774 u62 62),(R (R Z6640 u40 40) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3620,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7247 u82 82),(R u1 Z5 1)⟩,⟨Z1049,(R Z4747 u76 76),Z1049,Z1049⟩,⟨Z1967,(R Z5733 u106 106),Z1967,Z1967⟩,⟨(R u126 Z2793 126),(R (R Z6647 u40 40) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R Z7397 u83 83),(R u65 Z221 65)⟩,⟨Z1297,(R Z4970 u76 76),Z1297,Z1297⟩,⟨Z2159,(R Z5848 u106 106),Z2159,Z2159⟩,⟨(R Z3015 u106 106),(R Z6834 u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4078 u76 76),(R (R Z7716 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1523 u14 14) u62 62),Z5420,(R (R Z1523 u14 14) u62 62),(R (R Z1523 u14 14) u62 62)⟩,⟨Z2327,(R Z6104 u82 82),Z2327,Z2327⟩,⟨(R u126 Z3222 126),Z6941,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u78 Z716 78),Z4518,(R Z7841 u116 116),(R u78 Z716 78)⟩,⟨Z1808,(R Z5567 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7100 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7270 u82 82),(R u65 Z27 65)⟩,⟨(R u22 Z1094 22),Z4823,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2016,Z5758,Z2016,Z2016⟩,⟨(R u127 Z2849 127),(R Z6706 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u78 Z275 78),Z3849,(R (R Z7468 u40 40) u104 104),(R u78 Z275 78)⟩,⟨(R u92 Z1327 92),(R Z4993 u76 76),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2237,(R Z5954 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3061 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4322,(R (R Z7750 u40 40) u104 104),(R u78 Z502 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5466 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2373 u14 14) u62 62),Z6164,(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,⟨(R u127 Z3248 127),Z6995,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4543,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1838,Z5604,Z1838,Z1838⟩,⟨(R u49 Z2551 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R (R Z7152 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R (R Z7291 u82 82) u116 116),(R u1 Z44 1)⟩,⟨Z1171,Z4857,Z1171,Z1171⟩,⟨Z2107,(R Z5789 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2917 49),(R Z6735 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,Z7587,(R u79 Z331 79)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5015 u76 76),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2254,(R Z6026 u68 68),Z2254,Z2254⟩,⟨(R u92 Z3107 92),(R Z6885 u83 83),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z580,Z4374,(R (R Z7776 u40 40) u104 104),Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5521,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4584,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1896,(R Z5665 u106 106),Z1896,Z1896⟩,⟨Z2655,Z6552,Z2655,Z2655⟩,⟨Z3538,(R Z7170 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z152,Z3760,(R Z7361 u83 83),Z152⟩,⟨Z1260,Z4895,Z1260,Z1260⟩,⟨Z2142,(R Z5818 u106 106),Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4022 u106 106),(R Z7630 u116 116),(R u88 Z393 88)⟩,⟨Z1478,(R (R Z5036 u76 76) u106 106),Z1478,Z1478⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6073 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4442 u106 106),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),(R Z5544 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2511 49),(R Z6272 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4667 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,Z5714,Z1932,Z1932⟩,⟨(R u113 Z2738 113),Z6612,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7200 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R Z7252 u82 82),(R u1 Z11 1)⟩,⟨(R Z1070 u86 86),(R Z4806 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1971 u104 104),Z5738,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6652 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R (R Z7437 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1307,(R Z4975 u76 76),Z1307,Z1307⟩,⟨Z2211,Z5857,Z2211,Z2211⟩,⟨(R u63 Z3025 63),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R Z4096 u76 76) u106 106),Z7725,Z459⟩,⟨(R u126 Z1533 126),(R Z5424 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2342,Z6128,Z2342,Z2342⟩,⟨(R u126 Z3226 126),Z6960,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u78 Z720 78),Z4522,Z7848,(R u78 Z720 78)⟩,⟨Z1814,Z5573,Z1814,Z1814⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7106,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4833,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2027 u104 104),(R Z5768 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R Z6716 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z291 78),Z3860,(R (R Z7472 u40 40) u104 104),(R u78 Z291 78)⟩,⟨Z1341,(R Z5002 u76 76),Z1341,Z1341⟩,⟨Z2242,(R (R Z5964 u68 68) u82 82),Z2242,Z2242⟩,⟨Z3071,(R Z6870 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4334,Z7754,(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),Z5477,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u126 Z2382 126),(R Z6176 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3252 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4554,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5619,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6516,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3493,(R (R Z7156 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z7302 u83 83),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4865,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2125,(R Z5797 u106 106),Z2125,Z2125⟩,⟨(R u49 Z2929 49),(R Z6744 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3976 u76 76),(R (R Z7612 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5019 u76 76),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2258,(R Z6036 u82 82),Z2258,Z2258⟩,⟨(R u92 Z3116 92),Z6895,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z618,Z4384,(R (R Z7780 u40 40) u104 104),Z618⟩,⟨Z1733,Z5530,Z1733,Z1733⟩,⟨Z2454,(R Z6226 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R Z7028 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4606,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1901,Z5675,Z1901,Z1901⟩,⟨(R Z2670 u20 20),Z6562,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3561,(R (R Z7177 u82 82) u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,(R (R (R Z7377 u40 40) u83 83) u104 104),(R Z164 u20 20)⟩,⟨Z1273,Z4901,Z1273,Z1273⟩,⟨Z2146,Z5824,Z2146,Z2146⟩,⟨Z2981,(R Z6783 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z411 1),Z4034,(R (R Z7690 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1482,(R (R Z5040 u76 76) u106 106),Z1482,Z1482⟩,⟨(R (R Z2294 u76 76) u106 106),Z6078,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3210 126),(R Z6915 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u78 Z704 78),Z4474,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u78 Z704 78)⟩,⟨Z1783,Z5549,Z1783,Z1783⟩,⟨(R u49 Z2517 49),(R Z6292 u83 83),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R (R Z7050 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z888 u20 20),Z4694,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1942,Z5719,Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7222 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R Z7256 u82 82),(R u65 Z19 65)⟩,⟨Z1075,Z4815,Z1075,Z1075⟩,⟨Z1975,Z5744,Z1975,Z1975⟩,⟨(R u63 Z2821 63),Z6668,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,Z7444,(R u65 Z239 65)⟩,⟨(R Z1312 u28 28),(R Z4981 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2218,Z5869,Z2218,Z2218⟩,⟨(R u63 Z3036 63),(R Z6847 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z474,(R Z4105 u76 76),Z7732,Z474⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨Z2347,(R (R Z6142 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4528 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z5579,Z1821,Z1821⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z7127,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,(R Z7279 u82 82),(R u1 Z36 1)⟩,⟨Z1141,Z4844,Z1141,Z1141⟩,⟨Z2084,Z5774,Z2084,Z2084⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6722 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,Z7485,(R u15 Z305 15)⟩,⟨(R Z1362 u28 28),(R Z5006 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2246,(R Z5990 u68 68),Z2246,Z2246⟩,⟨Z3088,(R Z6876 u68 68),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z551 79),(R Z4343 u106 106),Z7759,(R u79 Z551 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5489 u106 106),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u78 Z2389 78),(R Z6194 u82 82),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u127 Z3256 127),Z7010,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4564 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5628,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z7160 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R (R (R Z7346 u40 40) u83 83) u104 104),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4872,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2133 u106 106),Z5803,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3998,(R (R Z7616 u40 40) u104 104),Z353⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5025 u76 76),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2262,Z6050,Z2262,Z2262⟩,⟨(R u63 Z3139 63),Z6900,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4406,(R (R Z7799 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1737,(R Z5535 u106 106),Z1737,Z1737⟩,⟨(R Z2478 u40 40),(R Z6236 u83 83),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7033,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4630,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1919,(R Z5689 u106 106),Z1919,Z1919⟩,⟨Z2700,(R (R Z6574 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3570,(R (R Z7186 u82 82) u83 83),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3771,(R (R (R Z7381 u40 40) u83 83) u104 104),Z194⟩,⟨Z1285,(R Z4957 u76 76),Z1285,Z1285⟩,⟨Z2150,(R Z5838 u106 106),Z2150,Z2150⟩,⟨Z2989,(R Z6791 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z426 1),(R Z4062 u76 76),Z7695,(R u1 Z426 1)⟩,⟨Z1495,(R Z5045 u76 76),Z1495,Z1495⟩,⟨Z2303,Z6088,Z2303,Z2303⟩,⟨(R u126 Z3214 126),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4486 u106 106),(R (R Z7828 u40 40) u104 104),(R u78 Z708 78)⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R u113 Z2526 113),Z6320,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7058 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R Z939 u20 20),(R Z4737 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1948 u40 40),Z5723,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u22 Z2757 22),(R (R Z6636 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3617,(R Z7226 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R Z7263 u82 82),(R u65 Z23 65)⟩,⟨(R u22 Z1084 22),(R Z4819 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1999 u40 40),(R Z5754 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2840 127),Z6688,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3842,(R (R Z7454 u40 40) u104 104),(R u22 Z259 22)⟩,⟨(R u92 Z1318 92),(R Z4986 u76 76),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2225,Z5915,Z2225,Z2225⟩,⟨(R u127 Z3050 127),(R Z6858 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z483,Z4314,Z7744,Z483⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5455,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2353,Z6150,Z2353,Z2353⟩,⟨(R u63 Z3238 63),(R Z6989 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4536,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5594,Z1828,Z1828⟩,⟨(R u49 Z2547 49),Z6448,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,Z7133,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7286 u82 82),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),Z4853,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,Z5781,Z2096,Z2096⟩,⟨(R u88 Z2889 88),(R (R Z6728 u68 68) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7583,(R u15 Z315 15)⟩,⟨(R u92 Z1371 92),(R Z5010 u76 76),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2250,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2250,Z2250⟩,⟨(R Z3096 u28 28),(R Z6880 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z562 u76 76),Z4358,Z7764,(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4575,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R Z5656 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2632 113),Z6548,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,Z7165,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R Z7353 u83 83),(R u65 Z127 65)⟩,⟨Z1238,(R Z4885 u106 106),Z1238,Z1238⟩,⟨Z2138,Z5811,Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4008,(R Z7624 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,(R Z5031 u76 76),Z1465,Z1465⟩,⟨Z2274,Z6062,Z2274,Z2274⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6906 u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4416,Z7813,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1757,Z5539,Z1757,Z1757⟩,⟨(R Z2504 u104 104),(R Z6260 u83 83),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7038 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4638,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,Z5709,Z1924,Z1924⟩,⟨(R u113 Z2727 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3794,(R Z7391 u83 83),(R u1 Z207 1)⟩,⟨Z1293,(R Z4963 u76 76),Z1293,Z1293⟩,⟨Z2154,(R Z5843 u106 106),Z2154,Z2154⟩,⟨(R u126 Z2998 126),(R Z6816 u68 68),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4068 u76 76),(R (R Z7712 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1501,(R Z5052 u76 76),Z1501,Z1501⟩,⟨Z2316,Z6096,Z2316,Z2316⟩,⟨(R u126 Z3218 126),Z6933,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u78 Z712 78),Z4506,(R (R Z7832 u40 40) u104 104),(R u78 Z712 78)⟩,⟨Z1798,Z5561,Z1798,Z1798⟩,⟨(R u113 Z2530 113),Z6328,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7067 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u22 Z1025 22),(R Z4742 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1957,Z5728,Z1957,Z1957⟩,⟨(R u126 Z2781 126),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3632,(R Z7243 u82 82),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7249 u82 82),(R u1 Z6 1)⟩,⟨Z1063,(R Z4748 u76 76),Z1063,Z1063⟩,⟨Z1968,(R Z5734 u106 106),Z1968,Z1968⟩,⟨(R u126 Z2796 126),(R (R Z6648 u40 40) u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R (R Z7416 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1298,(R Z4971 u76 76),Z1298,Z1298⟩,⟨Z2162,(R Z5850 u106 106),Z2162,Z2162⟩,⟨Z3018,(R (R Z6836 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R Z4080 u76 76),(R (R Z7717 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u78 Z1529 78),Z5421,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2329,(R Z6108 u83 83),Z2329,Z2329⟩,⟨(R u126 Z3223 126),Z6942,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u78 Z717 78),Z4519,(R Z7843 u116 116),(R u78 Z717 78)⟩,⟨Z1809,(R Z5568 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3410,Z7102,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u22 Z1095 22),Z4824,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2019,Z5759,Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6712,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u78 Z282 78),Z3854,(R (R Z7469 u40 40) u104 104),(R u78 Z282 78)⟩,⟨(R u92 Z1330 92),(R (R Z4995 u76 76) u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2238,(R Z5956 u68 68),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4326,(R (R (R Z7751 u40 40) u104 104) u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R (R Z2374 u14 14) u62 62),Z6166,(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,⟨(R u127 Z3249 127),Z6997,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4544,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1840 u40 40),(R Z5610 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2572 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R (R Z7153 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R Z7292 u82 82),(R u1 Z45 1)⟩,⟨(R Z1181 u83 83),Z4860,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2108,Z5791,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R Z6738 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R (R Z7590 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u92 Z1424 92),(R Z5016 u76 76),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨Z3109,Z6888,Z3109,Z3109⟩⟩,⟨⟨Z583,Z4377,(R (R Z7777 u40 40) u104 104),Z583⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5522,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6216 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4590,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z5669,Z1897,Z1897⟩,⟨Z2658,Z6554,Z2658,Z2658⟩,⟨Z3540,(R Z7171 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z154,Z3761,(R (R (R Z7363 u40 40) u83 83) u104 104),Z154⟩,⟨Z1262,Z4896,Z1262,Z1262⟩,⟨Z2143,(R Z5819 u106 106),Z2143,Z2143⟩,⟨Z2961,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4026,(R Z7631 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨Z1479,(R (R Z5037 u76 76) u106 106),Z1479,Z1479⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6074 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R Z6912 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R (R Z7821 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),Z5545,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2514 49),(R Z6276 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z7047 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z5715,Z1933,Z1933⟩,⟨(R u113 Z2739 113),Z6624,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,(R Z7201 u82 82),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7253 u82 82),(R u1 Z12 1)⟩,⟨(R Z1071 u86 86),Z4808,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1972 u104 104),Z5739,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2811 63),Z6656,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,Z7439,(R u65 Z233 65)⟩,⟨Z1308,(R Z4976 u76 76),Z1308,Z1308⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u63 Z3030 63),(R Z6842 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z462,(R Z4097 u76 76),Z7726,Z462⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5425,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨(R u126 Z3227 126),(R (R Z6964 u40 40) u104 104),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u78 Z721 78),Z4523,(R Z7849 u116 116),(R u78 Z721 78)⟩,⟨Z1815,Z5574,Z1815,Z1815⟩,⟨(R u113 Z2540 113),Z6420,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R (R Z7121 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4834,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2028 u104 104),(R Z5770 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z6718 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R Z296 u86 86),Z3861,(R (R Z7473 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1355,(R Z5003 u76 76),Z1355,Z1355⟩,⟨Z2243,(R (R Z5968 u68 68) u83 83),Z2243,Z2243⟩,⟨Z3073,(R Z6873 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),Z4338,Z7755,(R u15 Z524 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5479,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u78 Z2383 78),(R Z6184 u82 82),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u127 Z3253 127),(R Z7006 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4558,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5621,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2594,Z6519,Z2594,Z2594⟩,⟨Z3495,(R (R Z7157 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3733,(R Z7305 u83 83),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1218 88),Z4866,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2128,(R Z5798 u106 106),Z2128,Z2128⟩,⟨(R u49 Z2930 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3990,(R (R Z7613 u40 40) u104 104),(R u79 Z344 79)⟩,⟨(R u92 Z1433 92),(R (R Z5022 u76 76) u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2259,(R Z6040 u83 83),Z2259,Z2259⟩,⟨(R Z3118 u116 116),Z6896,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z630 15),Z4386,(R Z7788 u116 116),(R u15 Z630 15)⟩,⟨Z1734,Z5532,Z1734,Z1734⟩,⟨(R Z2475 u40 40),(R Z6228 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3274 63),Z7029,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4607,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1905,Z5676,Z1905,Z1905⟩,⟨(R Z2671 u20 20),Z6564,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3564,(R (R Z7178 u82 82) u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R (R (R Z7378 u40 40) u83 83) u104 104),(R Z165 u20 20)⟩,⟨Z1274,(R Z4952 u76 76),Z1274,Z1274⟩,⟨Z2147,Z5828,Z2147,Z2147⟩,⟨(R Z2986 u62 62),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4035,Z7691,(R u1 Z414 1)⟩,⟨Z1490,(R Z5042 u76 76),Z1490,Z1490⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨(R u126 Z3211 126),(R Z6916 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u78 Z705 78),Z4476,(R (R Z7825 u40 40) u104 104),(R u78 Z705 78)⟩,⟨Z1786,Z5551,Z1786,Z1786⟩,⟨(R u49 Z2518 49),Z6306,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7051 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z934,Z4710,Z934,Z934⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨Z2750,(R (R Z6632 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3614,(R Z7223 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R u22 Z1081 22),Z4816,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1976 u104 104),Z5747,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3831,(R (R Z7446 u40 40) u104 104),Z244⟩,⟨(R Z1314 u28 28),(R Z4982 u76 76),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2219,(R Z5890 u83 83),Z2219,Z2219⟩,⟨(R u63 Z3037 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z475,(R Z4107 u76 76),(R (R Z7734 u40 40) u104 104),Z475⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5434,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2348,(R (R Z6143 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z6986,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4530,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,Z5581,Z1822,Z1822⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R (R Z7130 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R Z7282 u82 82),(R u1 Z37 1)⟩,⟨Z1142,Z4849,Z1142,Z1142⟩,⟨Z2089,Z5775,Z2089,Z2089⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6723 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7486 u116 116),(R u15 Z308 15)⟩,⟨(R Z1364 u28 28),(R Z5007 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R Z5998 u68 68),Z2247,Z2247⟩,⟨Z3092,(R Z6877 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),Z4346,(R Z7760 u116 116),(R u79 Z555 79)⟩,⟨Z1659,(R Z5490 u106 106),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6196 u82 82),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R u127 Z3257 127),Z7012,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4568,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5634 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2598 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R Z7348 u83 83),(R u1 Z92 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4874,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z5805,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z4002,(R (R Z7617 u40 40) u104 104),Z354⟩,⟨Z1447,(R Z5026 u76 76),Z1447,Z1447⟩,⟨Z2263,Z6052,Z2263,Z2263⟩,⟨(R u63 Z3140 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4408,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1750,Z5536,Z1750,Z1750⟩,⟨(R Z2479 u40 40),(R Z6244 u83 83),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7034 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4633,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1920,(R Z5690 u106 106),Z1920,Z1920⟩,⟨(R u49 Z2706 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7191 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u1 Z199 1)⟩,⟨Z1286,(R (R Z4959 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2151,(R Z5839 u106 106),Z2151,Z2151⟩,⟨(R Z2990 u62 62),(R (R (R Z6811 u40 40) u68 68) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z429,(R Z4063 u76 76),Z7696,Z429⟩,⟨Z1496,(R Z5047 u76 76),Z1496,Z1496⟩,⟨Z2304,(R Z6090 u116 116),Z2304,Z2304⟩,⟨(R u126 Z3215 126),(R Z6927 u83 83),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u78 Z709 78),Z4490,(R (R Z7829 u40 40) u104 104),(R u78 Z709 78)⟩,⟨Z1791,Z5556,Z1791,Z1791⟩,⟨(R u113 Z2527 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z940 u20 20),(R Z4738 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1950 u40 40),(R Z5725 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u22 Z2766 22),(R (R Z6638 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3618,(R Z7238 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u22 Z1085 22),Z4820,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2001 u40 40),Z5755,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),(R Z6690 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3843,(R Z7458 u116 116),(R u22 Z263 22)⟩,⟨Z1321,(R Z4987 u76 76),Z1321,Z1321⟩,⟨Z2229,(R (R Z5926 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4315,Z7746,(R Z484 u14 14)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2359,Z6154,Z2359,Z2359⟩,⟨(R u63 Z3241 63),Z6991,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4538,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1832,Z5598,Z1832,Z1832⟩,⟨(R u49 Z2548 49),Z6496,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R Z7134 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7288 u82 82),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z4854,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2102,Z5783,Z2102,Z2102⟩,⟨(R u88 Z2900 88),(R Z6729 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7584,(R u15 Z318 15)⟩,⟨(R u92 Z1377 92),(R Z5012 u76 76),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2251,(R (R Z6018 u68 68) u116 116),Z2251,Z2251⟩,⟨(R Z3097 u28 28),(R (R Z6881 u68 68) u116 116),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z567,Z4362,Z7765,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4576,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1892,Z5659,Z1892,Z1892⟩,⟨(R u113 Z2634 113),Z6549,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z7166,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u65 Z129 65)⟩,⟨Z1248,(R Z4886 u106 106),Z1248,Z1248⟩,⟨Z2139,Z5812,Z2139,Z2139⟩,⟨(R u113 Z2953 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4012,Z7625,(R (R Z378 u24 24) u40 40)⟩,⟨Z1469,(R Z5032 u76 76),Z1469,Z1469⟩,⟨Z2276,Z6064,Z2276,Z2276⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6907 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R Z7815 u116 116),(R u79 Z656 79)⟩,⟨(R Z1759 u106 106),Z5540,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2505 u104 104),(R Z6264 u83 83),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3300 127),(R Z7040 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4652 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R Z5710 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R Z7197 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3797,(R Z7393 u83 83),(R u1 Z211 1)⟩,⟨Z1294,(R Z4964 u76 76),Z1294,Z1294⟩,⟨Z2155,(R Z5844 u106 106),Z2155,Z2155⟩,⟨(R u126 Z3002 126),(R Z6817 u68 68),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4073 u76 76),(R (R Z7713 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R u22 Z1502 22),(R Z5054 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2318,Z6098,Z2318,Z2318⟩,⟨(R u126 Z3219 126),Z6935,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u78 Z713 78),Z4514,Z7833,(R u78 Z713 78)⟩,⟨Z1799,Z5562,Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R Z6338 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,(R (R Z7075 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u22 Z1027 22),(R (R Z4744 u76 76) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1958,Z5729,Z1958,Z1958⟩,⟨Z2782,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2782,Z2782⟩,⟨Z3633,(R Z7244 u82 82),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32099 ok32099)
