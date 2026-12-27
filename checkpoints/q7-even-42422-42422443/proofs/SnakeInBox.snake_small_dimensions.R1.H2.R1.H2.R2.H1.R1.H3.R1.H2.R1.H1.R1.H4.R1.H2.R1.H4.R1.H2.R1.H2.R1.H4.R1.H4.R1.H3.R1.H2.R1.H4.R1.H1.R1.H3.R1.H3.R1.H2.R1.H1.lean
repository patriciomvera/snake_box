import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 109963645616186) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281687560) (lf 76971317166092) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 70926084186217) (lf 1044946171204288580) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268778629) (lf 12080021539) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723149) (lf 105012487815176) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101255881) (lf 97861098684436) (lf 15101255881) (lf 15101255881)) (lf 16980599027)) (node (node (lf 13892706443) (lf 1116976278525018136) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 1044940128856637490) (lf 64324987297813) (lf 64324987297813)) (node (lf 942181) (lf 1062952873400696868) (lf 942181) (lf 942181)) (lf 3195139)) (node (node (lf 12416458905) (lf 15033172012) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1062924286098046984) (lf 1548349) (lf 1548349)) (node (lf 16712081641) (lf 111062083518506) (lf 16712081641) (lf 16712081641)) (lf 3522863))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 117661435084876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 93467883945996) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 1044943972986585158) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 15033983072) (lf 10403029131) (lf 10403029131)) (node (lf 16040452239) (lf 9396019212) (lf 16040452239) (lf 16040452239)) (node (lf 1117015867253129368) (lf 127550328700948) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 14020102025499227619388)) (node (node (lf 10805715085) (lf 8265042148516679974936) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 1062954528037240892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 129749620506660) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 14698373275) (lf 1117010363385823276) (lf 14698373275) (lf 14698373275)) (node (lf 103916332548252) (lf 93467615510536) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040943787) (lf 97864320057394) (lf 16040943787) (lf 16040943787)) (lf 3244349))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 846753703544717324) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 24740957888517) (lf 1008885487811002384) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816619602099) (lf 105015708942372) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698520733) (lf 891803990382395428) (lf 14698520733) (lf 14698520733)) (lf 1007727)) (node (node (lf 10182836931263069331474) (lf 131951865233436) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 13556768842) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449944167) (lf 8707709970787567370278) (lf 7449944167) (lf 7449944167)) (lf 3440925)) (node (node (lf 12684894365) (lf 138550143057966) (lf 12684894365) (lf 12684894365)) (node (lf 680003) (lf 74772294172680) (lf 680003) (lf 680003)) (node (lf 132507057873101) (lf 108863999754296) (lf 132507057873101) (lf 132507057873101)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 8855419053356566134862) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 4563697684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 9150697582724241866934)) (node (node (lf 918820095555379338) (lf 8265042144118633463824) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638579221) (lf 860285396771553322) (lf 31339638579221) (lf 31339638579221)) (node (lf 778319) (lf 97861098684452) (lf 778319) (lf 778319)) (lf 2105473)) (node (node (lf 12282159239) (lf 963869282075574316) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 12818743378) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 801734199945347114) (lf 66528037642343) (lf 66528037642343)) (lf 3162407)) (node (node (lf 1269911) (lf 8855337974269622157364) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 76968230027276) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 103361878196284) (lf 7584210991) (lf 7584210991)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 131953878499386) (lf 15100813457) (lf 15100813457)) (node (lf 127556839325832) (lf 6272640659568023879692) (lf 127556839325832) (lf 127556839325832)) (node (lf 1657395039200723048) (lf 15838576708) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13490135177) (lf 12483584058) (lf 13490135177) (lf 13490135177)) (node (lf 11068532865973856059404) (lf 9127583752) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430052505) (lf 1062947375842476052) (lf 14430052505) (lf 14430052505)) (lf 16846315739)) (node (node (lf 7600842263877932630150) (lf 100065759117336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12349513906) (lf 105015709040696) (lf 12349513906) (lf 12349513906)) (node (lf 106994141370981130044981282) (lf 127550328700964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 3959660571) (lf 918844280247222316) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 828737101985251336) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 8707908131370195288106) (lf 1925227) (lf 1925227)) (lf 3326259))) (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 136353133035596) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 6936804511016068513804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 8707908148962381332554) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (node (lf 1974447) (lf 105012756643852) (lf 1974447) (lf 1974447)) (node (lf 16846119115) (lf 108859436351508) (lf 16846119115) (lf 16846119115)) (lf 16980599021)) (node (node (lf 1543675923) (lf 9298239960631389061144) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 1564740) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 6936741474914936373286) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 33537051025429) (lf 1135030259721961516) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150149788) (lf 97865662087176) (lf 138551150149788) (lf 138551150149788)) (node (lf 9224444023324234301610) (lf 11946328114) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195205))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 138555109113976) (lf 12416508041) (lf 12416508041)) (node (lf 12322920488879339945998) (lf 1062926485121695756) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121147447)) (node (node (lf 81000834017446539126980612) (lf 7379508356586416799760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133603213615283) (lf 111063492804644) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843357) (lf 91267250044964) (lf 1843357) (lf 1843357)) (lf 2105595)) (node (node (lf 1237015) (lf 8265042150715703230492) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 1564754) (lf 101717107974297) (lf 101717107974297)) (node (lf 6912794663) (lf 1044926379994939430) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 270351) (lf 109963242962996) (lf 270351) (lf 270351)) (node (lf 11953940561512800755778) (lf 108860778528776) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 139104396091597) (lf 8707773031077955321912) (lf 139104396091597) (lf 139104396091597)) (lf 3490125))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 9298240000213807661152) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 129749620129812) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13872528070710259515448)) (node (node (lf 1140973579) (lf 9150593946049359642640) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299827) (lf 891817740988891178) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827023) (lf 1062947375842476068) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 1253401) (lf 1135006070465789996) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 630578715964833800) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860044900) (lf 846770192997908522) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326247)) (node (node (lf 1237135) (lf 102266795671606) (lf 1237135) (lf 1237135)) (node (lf 127008023044231) (lf 76970377510924) (lf 127008023044231) (lf 127008023044231)) (node (lf 110620845065368920025317422) (lf 111063291478076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 113263120072776) (lf 352291) (lf 352291)) (node (lf 58829979623499) (lf 91268860657676) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 1062977062656868420) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812045835) (lf 13691543628) (lf 1812045835) (lf 1812045835)) (node (lf 61026049777679) (lf 105012488208392) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843353) (lf 103358656905236) (lf 1843353) (lf 1843353)) (lf 16846119099)) (node (node (lf 1224988445433233416) (lf 112160387203096) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 105015709155384) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1044943972181000228) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 10537361555) (lf 1135017065582231596) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 9127100424) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960491) (lf 103366038880306) (lf 7449960491) (lf 7449960491)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109418018) (lf 138552290541646) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 101164465455116) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 15570206824) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 83572547584016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1564692) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 15838576660) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304224653501)) (node (node (lf 5570256915) (lf 100066027552796) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 129755190755396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693637) (lf 6936777503711955402790) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 10478020867438799962132) (lf 98967723868206) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516143) (lf 846751501300236296) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 846777889579302968) (lf 68727060930637) (lf 68727060930637)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 127555698213000) (lf 9298167929425630068808) (lf 127555698213000) (lf 127555698213000)) (node (lf 1071978770998051014) (lf 9395912716) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130791)) (node (node (lf 112710479093899) (lf 109960827043856) (lf 112710479093899) (lf 112710479093899)) (node (lf 6863008549520194945170) (lf 1826852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2072781) (lf 93463052107812) (lf 2072781) (lf 2072781)) (lf 2056439)) (node (node (lf 5838675991) (lf 927837185984806956) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 15570821224) (lf 12416622745) (lf 12416622745)) (node (lf 15638257831) (lf 111061815083046) (lf 15638257831) (lf 15638257831)) (lf 3490079)) (node (node (lf 221199) (lf 119858847760436) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 9127477256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1080994218402152652) (lf 12348981304) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3457359))) (node (node (node (lf 9740205138888510980100) (lf 13087506460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 127556167467103) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036119) (lf 1062940778772611092) (lf 14430036119) (lf 14430036119)) (lf 17249018089)) (node (node (lf 5301723147) (lf 783709901133545496) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286629) (lf 1062954526829281322) (lf 33538930286629) (lf 33538930286629)) (node (lf 1585337444088922144) (lf 891813885987192868) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249050865)) (node (node (lf 31337759285257) (lf 1135007169977434156) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 76974940848136) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860028488) (lf 846770196219133994) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3326251)) (node (node (lf 1318945) (lf 113261912113206) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 747674506507878412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 12617416764) (lf 16040943823) (lf 16040943823)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 6789167508031340363788) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011731837160) (lf 127556637229126) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033287691) (lf 14362894422) (lf 5033287691) (lf 5033287691)) (node (lf 11745452199) (lf 860285394758287372) (lf 11745452199) (lf 11745452199)) (node (lf 16711950537) (lf 103361878130708) (lf 16711950537) (lf 16711950537)) (lf 70926889558125)) (node (node (lf 9731956877) (lf 123155503644696) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 105015977476156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 671780) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 12550627475) (lf 1080976068271767596) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 91268592222216) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846266603) (lf 11945934898) (lf 16846266603) (lf 16846266603)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 123159932829786) (lf 15503581351) (lf 15503581351)) (node (lf 1495254455082893324) (lf 846753700323491852) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 13724936103172250681396)) (node (node (lf 24740152582149) (lf 7379400270195359711248) (lf 24740152582149) (lf 24740152582149)) (node (lf 63225878470707) (lf 12818743316) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794253) (lf 129750157590548) (lf 1794253) (lf 1794253)) (lf 1056891)) (node (node (lf 97866870866067) (lf 112160655638556) (lf 97866870866067) (lf 97866870866067)) (node (lf 1515577) (lf 108864469614662) (lf 1515577) (lf 1515577)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549)) (lf 3490073)) (node (node (lf 10537361549) (lf 112161863598126) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 8707709954294892953608) (lf 1597507) (lf 1597507)) (node (lf 110016824881924623630630956) (lf 909828284765208632) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375433))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 9298167931624653324364) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 8707908114877520871436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880247)) (node (node (lf 112710479093893) (lf 131951059927056) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 12818743332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266031079580) (lf 93463991631908) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 2023615)) (node (node (lf 12282175639) (lf 12080021548) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 1564788) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 11141021734) (lf 16577781927) (lf 16577781927)) (lf 3227941)) (node (node (lf 1319067) (lf 138550545711156) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1044909887320637448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 891816085010546748) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 9731907719) (lf 112161125400620) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 105012487553032) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843415) (lf 1044928579017981972) (lf 1843415) (lf 1843415)) (lf 8389615731)) (node (node (lf 9731956875) (lf 927825091356885016) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 105015306387506) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843361) (lf 1062950674377408548) (lf 1843361) (lf 1843361)) (lf 17248952545)) (node (node (lf 10330428900450345598984) (lf 13690830892) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 801715503818244104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257865) (lf 1062942977796112426) (lf 15638257865) (lf 15638257865)) (lf 3506477)) (node (node (lf 2214797329) (lf 136351656640566) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 846753699786424332) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 13288128580) (lf 16040714415) (lf 16040714415)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 112162668904506) (lf 15100813469) (lf 15100813469)) (node (lf 15638012103) (lf 1044912086343516172) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 1062960569982206020) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13490004101) (lf 12080930868) (lf 13490004101) (lf 13490004101)) (node (lf 11068316684945203691532) (lf 891817738707189768) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16711950551) (lf 891810587452260372) (lf 16711950551) (lf 16711950551)) (lf 16980599019)) (node (node (lf 11745222791) (lf 1134990677302935576) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447603) (lf 1062954527366152242) (lf 103916265447603) (lf 103916265447603)) (node (lf 876647) (lf 103361878130724) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 12416393353) (lf 16107044908) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 74774575480840) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175145161) (lf 127554758180906) (lf 16175145161) (lf 16175145161)) (lf 3162419))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 119860458373196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478226456770) (lf 8560054939110678544396) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 127556905664586) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 105012756365324) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 129749620391956) (lf 1794139) (lf 1794139)) (lf 14020102025499227553852)) (node (node (lf 10805715081) (lf 8855337958876459368472) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 105015977869372) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 1062977062656868388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457297)) (node (node (lf 8043618171440365453450) (lf 1008926169741606956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150198964) (lf 8560054936911655288840) (lf 138551150198964) (lf 138551150198964)) (node (lf 16846250187) (lf 108863597101106) (lf 16846250187) (lf 16846250187)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 138553498501216) (lf 1515687) (lf 1515687)) (node (lf 15906480269) (lf 9395798028) (lf 15906480269) (lf 15906480269)) (lf 8121147507)) (node (node (lf 42334217805837) (lf 1116971880478507024) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617462112403) (lf 105015977410596) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980336797) (lf 11140382756) (lf 16980336797) (lf 16980336797)) (lf 974959)) (node (node (lf 10182836929063844724740) (lf 136349911810076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1405154423445291032) (lf 1044946177043005514) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 7047274567) (lf 846767997195878438) (lf 7047274567) (lf 7047274567)) (lf 3473693)) (node (node (lf 12684861581) (lf 9150593962542034059310) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 1044909887320522760) (lf 1630403) (lf 1630403)) (node (lf 139104127639757) (lf 8707755016679445807160) (lf 139104127639757) (lf 139104127639757)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 83565836787736) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 8855446074954330406990) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 108856349065236) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2039929)) (node (node (lf 918820095354028164) (lf 8043708236831480463376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864371) (lf 860288695306485802) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843423) (lf 891810587452260388) (lf 1843423) (lf 1843423)) (lf 8658067577)) (node (node (lf 14429642887) (lf 981883680853491756) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 1062977068226936936) (lf 103916399648939) (lf 103916399648939)) (node (lf 66528037642341) (lf 6936804527508742930474) (lf 66528037642341) (lf 66528037642341)) (lf 3211559)) (node (node (lf 1269903) (lf 8265060178308352278580) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 747674506507747340) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 108864268189756) (lf 7449960527) (lf 7449960527)) (lf 3473751)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 1008894837687255184) (lf 136351925076026) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 6567788564747913576460) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 950340) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7379382255801213173892) (lf 13087752250) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856010252) (lf 105012487929864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16711868569) (lf 97864319909908) (lf 16711868569) (lf 16711868569)) (lf 16846315707)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 12617949362) (lf 891817741928415288) (lf 12617949362) (lf 12617949362)) (node (lf 1892581) (lf 129749620391972) (lf 1892581) (lf 1892581)) (lf 3293443)) (node (node (lf 6107144219) (lf 1008916274136809516) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 846751500763168776) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449976939) (lf 6936804531906789441586) (lf 7449976939) (lf 7449976939)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3309941) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 138552156323916) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 828739301813977100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 15570108498) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 16912769148) (lf 11476885643) (lf 11476885643)) (node (lf 16174669969) (lf 12818087956) (lf 16174669969) (lf 16174669969)) (node (lf 14698504347) (lf 13556596756) (lf 14698504347) (lf 14698504347)) (lf 139105067180221)) (node (node (lf 1812111379) (lf 10469343260) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418967) (lf 778308) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047258181) (lf 765703200681836582) (lf 7047258181) (lf 7047258181)) (lf 3195157)) (node (node (lf 18143888187405) (lf 1117024657037197356) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 801715508247674888) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 8707908135768241799218) (lf 1941613) (lf 1941613)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 1515657) (lf 8855355999663247949896) (lf 1515657) (lf 1515657)) (node (lf 12322920488879339913230) (lf 108861046964236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7986798679)) (node (node (lf 81000834017453136196747268) (lf 7527082309176361648144) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816619585683) (lf 516132) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980385997) (lf 801734195516096548) (lf 16980385997) (lf 16980385997)) (lf 2105591)) (node (node (lf 1677910035) (lf 9150593952646429409308) (lf 1677910035) (lf 1677910035)) (node (lf 12416639129) (lf 778322) (lf 12416639129) (lf 12416639129)) (node (lf 16040927463) (lf 1062940778772856870) (lf 16040927463) (lf 16040927463)) (lf 3408159)) (node (node (lf 516129) (lf 112162266251316) (lf 516129) (lf 516129)) (node (lf 11953832472922519257092) (lf 8707754990291166740488) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139104127590605) (lf 12348702776) (lf 139104127590605) (lf 139104127590605)) (lf 3359055))) (node (node (node (lf 13745036271621) (lf 10469269532) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 9298276037806919712880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 7784923156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 13872528070710259417144)) (node (node (lf 1140973575) (lf 6715317487938654404632) (lf 1140973575) (lf 1140973575)) (node (lf 29140480991253) (lf 12819185706) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 97864319909924) (lf 1843297) (lf 1843297)) (lf 8658034785)) (node (node (lf 13745439023113) (lf 12214255660) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393259) (lf 630578717038575624) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282160193960349040712) (lf 103365502009386) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162411)) (node (node (lf 1564823) (lf 7527109351664846848054) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 9395404812) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194347) (lf 909830486607085628) (lf 16175194347) (lf 16175194347)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 8707610877302113878028) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177961) (lf 127551134302276) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885787659) (lf 13691805772) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 105012755857420) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040009) (lf 12616957972) (lf 2040009) (lf 2040009)) (lf 9298289549712696230074)) (node (node (lf 1224996691971784716) (lf 113259898847256) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424767508519) (lf 1044940129259290680) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876131) (lf 1062958370958917668) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 10537361547) (lf 927853678659469356) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1044909887320260616) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266859) (lf 8560136024794692288562) (lf 8255266859) (lf 8255266859)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 123159664394326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 8560117989505461846028) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 15838642284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155085) (lf 7895891089861657165840) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 778260) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843419) (lf 950292) (lf 1843419) (lf 1843419)) (lf 17249050813)) (node (node (lf 5570453523) (lf 7896026204447548293148) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 12818743364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693605) (lf 801731997700866086) (lf 7315693605) (lf 7315693605)) (lf 3326229)) (node (node (lf 10478020867438799962124) (lf 7379508373079091216430) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564859) (lf 7305757404690416893960) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 103366441533496) (lf 68727060930605) (lf 68727060930605)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 9298239987019668127816) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 127552744914956) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130775)) (node (node (lf 86321394720901) (lf 112159850332176) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273753084066) (lf 12818464804) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1679517) (lf 891806189405683748) (lf 1679517) (lf 1679517)) (lf 2056431)) (node (node (lf 5838921751) (lf 1008901980485435436) (lf 5838921751) (lf 5838921751)) (node (lf 16711622837) (lf 15570108511) (lf 16711622837) (lf 16711622837)) (node (lf 16040911047) (lf 8707773021182350671910) (lf 16040911047) (lf 16040911047)) (lf 3522847)) (node (node (lf 188431) (lf 123157382692916) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 127552476479496) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416012) (lf 1062950674377621560) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3490127))) (node (node (node (lf 9740205143286557491204) (lf 1335340) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964965) (lf 12818743391) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650839) (lf 801734195516096532) (lf 16577650839) (lf 16577650839)) (lf 17249018041)) (node (node (lf 3154239495) (lf 810731499300421656) (lf 3154239495) (lf 3154239495)) (node (lf 64325524332597) (lf 105014769909802) (lf 64325524332597) (lf 64325524332597)) (node (lf 1585337444088922144) (lf 12348489764) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249050849)) (node (node (lf 31338296188937) (lf 12482723884) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260109979) (lf 8559919828922833928200) (lf 138001260109979) (lf 138001260109979)) (node (lf 136905372803303) (lf 891806189405896746) (lf 136905372803303) (lf 136905372803303)) (lf 3391789)) (node (node (lf 2214830105) (lf 119858981978166) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 765688905285795852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 8707908141265799938108) (lf 16040943791) (lf 16040943791)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 6936741460621285212172) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 129755660517446) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 14631067738) (lf 2885902347) (lf 2885902347)) (node (lf 11745452175) (lf 860290892316508172) (lf 11745452175) (lf 11745452175)) (node (lf 15101141145) (lf 111055641018388) (lf 15101141145) (lf 15101141145)) (lf 70926889558077)) (node (node (lf 9731956873) (lf 131951596797976) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 12819333180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 15570108452) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 14698111123) (lf 1117004865827602476) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 6936741458422261956616) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726091) (lf 97862038356018) (lf 15906726091) (lf 15906726091)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 131956025983066) (lf 12282290311) (lf 12282290311)) (node (lf 1495254455082844172) (lf 103363488743436) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 13724918087124272316468)) (node (node (lf 24740957921293) (lf 810727101253910544) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031319406406334308386) (lf 91263693275172) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2072795) (lf 765703198936973348) (lf 2072795) (lf 2072795)) (lf 1056879)) (node (node (lf 29139004497941) (lf 113260167282716) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 1044943978019749958) (lf 31339772813337) (lf 31339772813337)) (node (lf 15906709733) (lf 8707691956389057855526) (lf 15906709733) (lf 15906709733)) (lf 3522841)) (node (node (lf 12684861595) (lf 123156980039726) (lf 12684861595) (lf 12684861595)) (node (lf 565315) (lf 846751504521461768) (lf 565315) (lf 565315)) (node (lf 110016382146554406048989228) (lf 12348588088) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490121))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 9150666036628746534988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 91262015537172) (lf 63228026216531) (lf 63228026216531)) (lf 16577781975)) (node (node (lf 702640716170477700) (lf 136349106503696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1482805) (lf 11140587558) (lf 1482805) (lf 1482805)) (node (lf 794719) (lf 1044928579017981988) (lf 794719) (lf 794719)) (lf 1958111)) (node (node (lf 14429659287) (lf 900818886352863276) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487979) (lf 950367) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 1062940778772971558) (lf 15503777959) (lf 15503777959)) (lf 3260709)) (node (node (lf 1319063) (lf 7527172400960118521908) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 1062924286098554888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 12617023548) (lf 7584211051) (lf 7584211051)) (lf 3293523))) (node (node (node (lf 10268778631) (lf 123151745310764) (lf 10268778631) (lf 10268778631)) (node (lf 33538124849165) (lf 860280996443275272) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761481) (lf 1062942977795899412) (lf 1761481) (lf 1761481)) (lf 8389615707)) (node (node (lf 9731956871) (lf 963853888912719896) (lf 9731956871) (lf 9731956871)) (node (lf 33538661720085) (lf 891817741525762098) (lf 33538661720085) (lf 33538661720085)) (node (lf 17248821409) (lf 103358656905252) (lf 17248821409) (lf 17248821409)) (lf 1157563659344281824)) (node (node (lf 10268893321) (lf 13825065004) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 74771354255368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175145189) (lf 108863060230186) (lf 16175145189) (lf 16175145189)) (lf 3359023)) (node (node (lf 6509830169) (lf 138550679928886) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 76970377641996) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855513644349823500462) (lf 1062958370958917700) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 113262180548666) (lf 10805780625) (lf 10805780625)) (node (lf 13490512009) (lf 1062926485121433612) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662171752) (lf 671812) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10268844169) (lf 12215148598) (lf 10268844169) (lf 10268844169)) (node (lf 11068532865973856059428) (lf 909832137216704520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101255833) (lf 11945787412) (lf 15101255833) (lf 15101255833)) (lf 16980599003)) (node (node (lf 13892706439) (lf 95667712540696) (lf 13892706439) (lf 13892706439)) (node (lf 103366442524850) (lf 105015306780722) (lf 103366442524850) (lf 103366442524850)) (node (lf 942183) (lf 108856349327396) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 828750302635278472) (lf 16643981356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504349) (lf 765686706262540296) (lf 33539064504349) (lf 33539064504349)) (node (lf 16712016073) (lf 129753781469226) (lf 16712016073) (lf 16712016073)) (lf 3277107))) (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 123158993305676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8043708269824413548682) (lf 6936777489418304241676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 129755928952906) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1044940126306500620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844703002650) (lf 7785185300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 14020088513050675347516)) (node (node (lf 720655664502898824) (lf 8855355973274968883224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669463) (lf 108864469516356) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876069) (lf 127551134302244) (lf 1876069) (lf 1876069)) (lf 3490065)) (node (node (lf 1286173) (lf 1080987063388209196) (lf 1286173) (lf 1286173)) (node (lf 1135011022429913244) (lf 8707628889501600137224) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16846250155) (lf 891810590539431986) (lf 16846250155) (lf 16846250155)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1368201) (lf 136355548954736) (lf 1368201) (lf 1368201)) (node (lf 129756131049612) (lf 76971317428236) (lf 129756131049612) (lf 129756131049612)) (lf 8121147495)) (node (node (lf 80999653353768227677749252) (lf 1134986279256424464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133602945179827) (lf 12818350116) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843405) (lf 1044926379994693668) (lf 1843405) (lf 1843405)) (lf 909407)) (node (node (lf 10182836931262867980292) (lf 138548935098396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405189058262908980) (lf 1062960575552520266) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7047274535) (lf 909818389160558630) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 846764701413228684) (lf 100067638165556) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663171) (lf 1062924286098440200) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 111063023042616) (lf 139104396091621) (lf 139104396091621)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 89620398571544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 8265123247394833252438) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512453668770955282) (lf 294932) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 66528306077753)) (node (node (lf 918820095555379332) (lf 8265069165716397735952) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538661834789) (lf 860290894329774122) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827035) (lf 11945787428) (lf 1827035) (lf 1827035)) (lf 8658067569)) (node (node (lf 14429905047) (lf 1008905279020367916) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 127556167565416) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642313) (lf 101166478721066) (lf 66528037642313) (lf 66528037642313)) (lf 3260711)) (node (node (lf 1564827) (lf 8855355988668131672116) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 765688905285664780) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 8560181066288524214332) (lf 7449927727) (lf 7449927727)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 303139) (lf 138550948364346) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 6936723446222775697420) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107241) (lf 129749620506692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1138699) (lf 13423108168) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1044940126038065160) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 12348489748) (lf 1843401) (lf 1843401)) (lf 16846250203)) (node (node (lf 18143082815497) (lf 8855274908481676066840) (lf 18143082815497) (lf 18143082815497)) (node (lf 12617973941) (lf 12819300408) (lf 12617973941) (lf 12617973941)) (node (lf 1925349) (lf 7785185316) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 3959644179) (lf 1080973869248479276) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 74771354386440) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 101167015591986) (lf 7315742795) (lf 7315742795)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137479) (lf 123159127523406) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 7305739392490930634764) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 15838576722) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 16913031292) (lf 13624369291) (lf 13624369291)) (node (lf 1974417) (lf 105015306240020) (lf 1974417) (lf 1974417)) (node (lf 16846119067) (lf 671764) (lf 16846119067) (lf 16846119067)) (lf 16980598973)) (node (node (lf 3422724115) (lf 900805692213264412) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 1826884) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258149) (lf 93469628776486) (lf 7047258149) (lf 7047258149)) (lf 3227925)) (node (node (lf 33537050976269) (lf 1135039055815114796) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 6936804508817045258248) (lf 516155) (lf 516155)) (node (lf 62129722712109) (lf 1044932977870307378) (lf 62129722712109) (lf 62129722712109)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 1908921) (lf 9298077857433082495048) (lf 1908921) (lf 1908921)) (node (lf 131405532717255) (lf 8707754992490189996044) (lf 131405532717255) (lf 131405532717255)) (lf 7986667575)) (node (node (lf 86321394720907) (lf 100065222246416) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 1564708) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101173917) (lf 828755793682972708) (lf 15101173917) (lf 15101173917)) (lf 2105583)) (node (node (lf 1677910023) (lf 810743593928343596) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 1826898) (lf 16711622839) (lf 16711622839)) (node (lf 16577798375) (lf 91267250290726) (lf 16577798375) (lf 16577798375)) (lf 3440927)) (node (node (lf 778273) (lf 113261777895476) (lf 778273) (lf 778273)) (node (lf 97926681079912863791333380) (lf 891787500795248648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298240007368016167116) (lf 127555697705016) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408207))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 105012756471820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038389123694614) (lf 91264028819476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16712130793)) (node (node (lf 3154255887) (lf 85772107743256) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 11409285162) (lf 64324987412517) (lf 64324987412517)) (node (lf 193522637217886) (lf 846777889042399268) (lf 193522637217886) (lf 193522637217886)) (lf 8657969249)) (node (node (lf 31337759301641) (lf 1008906378532012076) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393243) (lf 6272523563778688778248) (lf 138001394393243) (lf 138001394393243)) (node (lf 13282196222757368004680) (lf 8560136020396645777450) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195179)) (node (node (lf 1564815) (lf 109963377180726) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 1044912086343385100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194343) (lf 127555966140476) (lf 16175194343) (lf 16175194343)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 119860189937736) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 747674511742386188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952557) (lf 111063962566726) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033271307) (lf 13825761358) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 860280996711710732) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1646745) (lf 1044938474622779412) (lf 1646745) (lf 1646745)) (lf 2072701)) (node (node (lf 1224996691971784712) (lf 117657945423896) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 1062954527768805432) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 108859436351524) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 12550643867) (lf 963882476215304236) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 1062924286098178056) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 8707709977384637136946) (lf 7181262891) (lf 7181262891)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 136353804124246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 8707691942095406694412) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681444) (lf 1062977063193772136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740152582155) (lf 6641530507245635469328) (lf 24740152582155) (lf 24740152582155)) (node (lf 63225610018867) (lf 1826836) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101288653) (lf 1062977062656868372) (lf 15101288653) (lf 15101288653)) (lf 16980484285)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 909835989198389318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 97867675353126) (lf 7852564549) (lf 7852564549)) (lf 3375385)) (node (node (lf 10478020867438799912972) (lf 100067235512366) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564855) (lf 103363220307976) (lf 1564855) (lf 1564855)) (node (lf 62129722466349) (lf 8707709980683172020280) (lf 62129722466349) (lf 62129722466349)) (lf 3260743))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 9298276015816687157320) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 129751768203276) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130743)) (node (node (lf 112709673787525) (lf 119856431841296) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 127556167467044) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2072733) (lf 909820588183601188) (lf 2072733) (lf 2072733)) (lf 2056383)) (node (node (lf 10268893331) (lf 819754091852234796) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 15839256684) (lf 16711622809) (lf 16711622809)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3178789)) (node (node (lf 778255) (lf 131953475846196) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 129751499767816) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135037413930598604) (lf 1044936276405190712) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539279))) (node (node (node (lf 9740205143287027277830) (lf 548908) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124898317) (lf 860264503768612872) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116066455) (lf 93463052107796) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315186360)) (node (node (lf 5301723143) (lf 10200907800) (lf 5301723143) (lf 5301723143)) (node (lf 31339638464533) (lf 860288695843356722) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585337444088922144) (lf 101160573141028) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249018097)) (node (node (lf 10330320810210796666888) (lf 1008908577555300396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 8707493781512778776584) (lf 138001260044443) (lf 138001260044443)) (node (lf 16175145191) (lf 11409063978) (lf 16175145191) (lf 16175145191)) (lf 3440941)) (node (node (lf 2214830097) (lf 123157516910646) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 801717702841630732) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 1044938475428446268) (lf 16040911055) (lf 16040911055)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 138551887888456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455051) (lf 765688907030675468) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986913395) (lf 13288505414) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 14631329882) (lf 5033517067) (lf 5033517067)) (node (lf 16040452267) (lf 105012756250636) (lf 16040452267) (lf 16040452267)) (node (lf 16711950489) (lf 557076) (lf 16711950489) (lf 16711950489)) (lf 68727329366077)) (node (node (lf 88520417976457) (lf 136349643374616) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730988573316399126) (lf 12617244732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990891) (lf 15838576676) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 12550627467) (lf 1008919572671741996) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 765686708007419912) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726059) (lf 1044932977064706098) (lf 15906726059) (lf 15906726059)) (lf 3473723))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 136354072559706) (lf 15503646887) (lf 15503646887)) (node (lf 15906480331) (lf 8560136003903971360780) (lf 15906480331) (lf 15906480331)) (lf 13724936101522781798452)) (node (node (lf 42333143965709) (lf 9664036880) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 105014769303588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794205) (lf 801731996492808228) (lf 1794205) (lf 1794205)) (lf 1056863)) (node (node (lf 83417800140907063963435012) (lf 117658213859356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 1062958376529264710) (lf 66524279136309) (lf 66524279136309)) (node (lf 15839592677) (lf 846767993974652966) (lf 15839592677) (lf 15839592677)) (lf 3375389)) (node (node (lf 103914654638221) (lf 131953073193006) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 891787497708224520) (lf 581699) (lf 581699)) (node (lf 110016824868412175078228012) (lf 1044936275599589432) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 1597475) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 9298276018015710412876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 93461307228180) (lf 50033618214931) (lf 50033618214931)) (lf 16577781943)) (node (node (lf 7526974222789667537028) (lf 138548129792016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 12819152934) (lf 33538930286643) (lf 33538930286643)) (node (lf 778331) (lf 93466273333284) (lf 778331) (lf 778331)) (lf 1958079)) (node (node (lf 12282159251) (lf 918833285130780716) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 1826932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076870068535266164902) (lf 1062940779310055462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)) (node (node (lf 1319055) (lf 7600959377255090946100) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 8707908112678497615880) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 1044938474622844988) (lf 7584211047) (lf 7584211047)) (lf 3342675))) (node (node (node (lf 13490004103) (lf 11678277678) (lf 13490004103) (lf 13490004103)) (node (lf 59927477723173) (lf 860285394489851912) (lf 59927477723173) (lf 59927477723173)) (node (lf 2040023) (lf 93466273333268) (lf 2040023) (lf 2040023)) (lf 8389615675)) (node (node (lf 13892722831) (lf 1008889885857513496) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299813) (lf 12819251250) (lf 64325524299813) (lf 64325524299813)) (node (lf 843877) (lf 12616957988) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 12416393367) (lf 14362001452) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 9126969352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712016101) (lf 8560181056392919564330) (lf 16712016101) (lf 16712016101)) (lf 3457327)) (node (node (lf 6509830161) (lf 9150503894947532996662) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 891789696731217932) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 108859436351556) (lf 1974385) (lf 1974385)) (lf 3539297))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 15100813465) (lf 123157785346106) (lf 15100813465) (lf 15100813465)) (node (lf 15638012041) (lf 76973598867468) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723052) (lf 15570108484) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (node (lf 11068532857727317475340) (lf 12818907144) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711868617) (lf 1044932977064558612) (lf 16711868617) (lf 16711868617)) (lf 16980598971)) (node (node (lf 13892968591) (lf 98966247473176) (lf 13892968591) (lf 13892968591)) (node (lf 103366442524850) (lf 860290895269298232) (lf 103366442524850) (lf 103366442524850)) (node (lf 942187) (lf 557092) (lf 942187) (lf 942187)) (lf 3260675)) (node (node (lf 1269787) (lf 16912449580) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 801715503818375176) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052579048063176) (lf 11409457194) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309875))) (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 131955086458956) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 8560090967907697573900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 13556940874) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (node (lf 1433745) (lf 1062954524816015372) (lf 1433745) (lf 1433745)) (node (lf 12765696389844702937114) (lf 13288128532) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 14020102025498824900668)) (node (node (lf 1204243) (lf 9298077831044803428376) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 557119) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 129750157590564) (lf 7315726437) (lf 7315726437)) (lf 3522833)) (node (node (lf 15944730714125) (lf 1117015860944044076) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198940) (lf 801715505026449416) (lf 138551150198940) (lf 138551150198940)) (node (lf 15772246187) (lf 127555295051826) (lf 15772246187) (lf 15772246187)) (lf 3178821))) (node (node (node (lf 9396355205) (lf 3441021) (lf 9396355205) (lf 9396355205)) (node (lf 1908903) (lf 138554572243056) (lf 1908903) (lf 1908903)) (node (lf 1695823) (lf 1044912086343778316) (lf 1695823) (lf 1695823)) (lf 8121147479)) (node (node (lf 81000833945388945089052676) (lf 98965710602256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816485367955) (lf 108864469516324) (lf 102816485367955) (lf 102816485367955)) (node (lf 2072801) (lf 1062940778772611108) (lf 2072801) (lf 2072801)) (lf 115457138689183988937637950)) (node (node (lf 10182836931263069331460) (lf 7527172387765978988572) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 111063493148746) (lf 12416639157) (lf 12416639157)) (node (lf 7449927719) (lf 11140628518) (lf 7449927719) (lf 7449927719)) (lf 3522845)) (node (node (lf 270359) (lf 102266661453876) (lf 270359) (lf 270359)) (node (lf 42336097181701) (lf 74774575874056) (lf 42336097181701) (lf 42336097181701)) (node (lf 132507057823949) (lf 8560199078488010473528) (lf 132507057823949) (lf 132507057823949)) (lf 3457357))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 8855446081551400173658) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 127550328438804) (lf 1761367) (lf 1761367)) (lf 13872528070710259515496)) (node (node (lf 1171471) (lf 8265123208911926280208) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 105014769516586) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827031) (lf 1044932977064558628) (lf 1827031) (lf 1827031)) (lf 8658067553)) (node (node (lf 7896026202252887867526) (lf 1080962874132037676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 129755190820972) (lf 138001394393267) (lf 138001394393267)) (node (lf 108807751488355205487820872) (lf 8707691958588081111082) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309863)) (node (node (lf 1826971) (lf 9298077846437966217268) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 846753699786293260) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 8707755018878469062716) (lf 7449731119) (lf 7449731119)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 112163608428616) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 747674508521160716) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194349) (lf 7785300036) (lf 16175194349) (lf 16175194349))) (node (node (lf 1006739467) (lf 13423370312) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 1062954524547579912) (lf 61026049810471) (lf 61026049810471)) (node (lf 2040033) (lf 1062950674377408532) (lf 2040033) (lf 2040033)) (lf 16846250171)) (node (node (lf 10035172900632860393480) (lf 109961363914776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 12348809272) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 13288128548) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 6107389979) (lf 1117002666804314156) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 891787497707962376) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742763) (lf 8707691962986127622194) (lf 7315742763) (lf 7315742763)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 136353267253326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551710789) (lf 7453313345080875483148) (lf 59928551710789) (lf 59928551710789)) (node (lf 137455464243378) (lf 129757942218856) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 13624500363) (lf 6715299469142098378768) (lf 13624500363) (lf 13624500363)) (node (lf 16107552912) (lf 12818350100) (lf 16107552912) (lf 16107552912)) (node (lf 138003407790235) (lf 15570108436) (lf 138003407790235) (lf 138003407790235)) (lf 17249050861)) (node (node (lf 5570207763) (lf 98966515908636) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 127556167467076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852630117) (lf 8707628905994274553894) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 85835946946058649289785356) (lf 1135043453861691436) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 101164197019656) (lf 516151) (lf 516151)) (node (lf 68726792478797) (lf 1062947376379822130) (lf 68726792478797) (lf 68726792478797)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 1908873) (lf 8265123239698251857992) (lf 1908873) (lf 1908873)) (node (lf 113813078204559) (lf 111060070252556) (lf 113813078204559) (lf 113813078204559)) (lf 16712130803)) (node (node (lf 112709673787531) (lf 7896026197850478526480) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213598867) (lf 778276) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980385949) (lf 846770192460890148) (lf 16980385949) (lf 16980385949)) (lf 2105535)) (node (node (lf 3691192343) (lf 11677319212) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 15570108479) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257863) (lf 108862791794726) (lf 15638257863) (lf 15638257863)) (lf 3473695)) (node (node (lf 221207) (lf 117659824472116) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 111059801817096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135039063399416036) (lf 129754720993336) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440975))) (node (node (node (lf 9739988966106397196292) (lf 10469531676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 12818571300) (lf 33538124898341) (lf 33538124898341)) (node (lf 16577650887) (lf 11140382740) (lf 16577650887) (lf 16577650887)) (lf 16712130745)) (node (node (lf 5301739535) (lf 7895909108658213191704) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 1044940128319766570) (lf 64324987412501) (lf 64324987412501)) (node (lf 193520556818464) (lf 101159633616932) (lf 193520556818464) (lf 193520556818464)) (lf 17249050873)) (node (node (lf 31338296188949) (lf 1116992771199516716) (lf 31338296188949) (lf 31338296188949)) (node (lf 102816351084699) (lf 630578719186059272) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044872) (lf 8707709972986590625834) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3309867)) (node (node (lf 8191210140627507527822) (lf 112162400469046) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 1062926485121302540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194319) (lf 129754989428796) (lf 16175194319) (lf 16175194319)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 123158724870216) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 6567806579146423091212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 13288226886) (lf 17248952553) (lf 17248952553))) (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 765688908842614796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2039961) (lf 1062952873400696852) (lf 2039961) (lf 2039961)) (lf 68727732084845)) (node (node (lf 1224996691971768328) (lf 119856968712216) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424633258023) (lf 105015709433912) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 13556596772) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 14698127515) (lf 1008918473160097836) (lf 14698127515) (lf 14698127515)) (node (lf 95509714816837451367415836) (lf 74774575611912) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040960235) (lf 846774594265645106) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (node (lf 1495254455082893380) (lf 828739305035202572) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 112434676557187077582389300)) (node (node (lf 42333143932939) (lf 85771570872336) (lf 42333143932939) (lf 42333143932939)) (node (lf 63225878454323) (lf 127556167467028) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101288605) (lf 127551134302228) (lf 15101288605) (lf 15101288605)) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 13288333382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 6936804525309719674918) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 103914386186381) (lf 109962840309806) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 8560136001704948105224) (lf 1564847) (lf 1564847)) (node (lf 68726792233005) (lf 846777892800528440) (lf 68726792233005) (lf 68726792233005)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 8855446073854818779212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978770998018190) (lf 9396191244) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577880279)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061900174174208146) (lf 129755190755364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980222109) (lf 11408850980) (lf 16980222109) (lf 16980222109)) (lf 2023663)) (node (node (lf 10268893319) (lf 837768490630152236) (lf 10268893319) (lf 10268893319)) (node (lf 1116994424628740248) (lf 15838576735) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781959) (lf 129753513033766) (lf 16577781959) (lf 16577781959)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 136351522422836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 9127755784) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399366860) (lf 1062950674914705464) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3162451))) (node (node (node (lf 9740205143287027277828) (lf 1597484) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59927477723179) (lf 105012487421960) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553853078) (lf 11408850964) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056315)) (node (node (lf 5301985295) (lf 900803493190008856) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 860290894866645042) (lf 64325255864357) (lf 64325255864357)) (node (lf 2105569) (lf 1044936275599491108) (lf 2105569) (lf 2105569)) (lf 17249018081)) (node (node (lf 10330428900450345598996) (lf 13422362668) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 74769206771720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16712016103) (lf 1044928579018194986) (lf 16712016103) (lf 16712016103)) (lf 3457325)) (node (node (lf 6509830173) (lf 131953610063926) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 828739301008506892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 1062952873937961020) (lf 16040911023) (lf 16040911023)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370608674) (lf 113263388508236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129207314800843) (lf 7305676342096147333132) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 8707908146763358076998) (lf 8255348851) (lf 8255348851))) (node (node (lf 9597722763) (lf 15033720928) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 12818939916) (lf 16040452263) (lf 16040452263)) (node (lf 16711753881) (lf 5503483924) (lf 16711753881) (lf 16711753881)) (lf 14020102025499227619436)) (node (node (lf 9731940489) (lf 138548666662936) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1044940129527726140) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 950308) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 14698111115) (lf 1117005965339246636) (lf 14698111115) (lf 14698111115)) (node (lf 139100905971869) (lf 7305676339897124077576) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943819) (lf 1062947375842623538) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 131956428636256) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980237) (lf 8707709956493916209164) (lf 13758980237) (lf 13758980237)) (lf 13724936103172250566708)) (node (node (lf 42334217707533) (lf 900799095143497744) (lf 42334217707533) (lf 42334217707533)) (node (lf 92487031319405306755432466) (lf 105015306240036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980336845) (lf 846767993437601828) (lf 16980336845) (lf 16980336845)) (lf 1007735)) (node (node (lf 10182728842672787832836) (lf 123155772080156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 108864469893190) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 103365233573926) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 10805813389) (lf 136351119769646) (lf 10805813389) (lf 10805813389)) (node (lf 614467) (lf 9127362568) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 1062950674377506872) (lf 139104396091627) (lf 139104396091627)) (lf 3260747))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 8265123242996786741326) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026183699) (lf 97859890610196) (lf 63228026183699) (lf 63228026183699)) (lf 16577650871)) (node (node (lf 918813498284261508) (lf 7527172381168909221904) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579237) (lf 11140849702) (lf 31339638579237) (lf 31339638579237)) (node (lf 778327) (lf 846774590507466788) (lf 778327) (lf 778327)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 927840484519739436) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 127556167467090) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 97867943788586) (lf 1908841) (lf 1908841)) (lf 3326245)) (node (node (lf 1564833) (lf 8265042163909842763828) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 1044909888126124040) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 1062952873400762428) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 9731907717) (lf 13087653934) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 860290892048072712) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761433) (lf 846774590507466772) (lf 1761433) (lf 1761433)) (lf 8255135803)) (node (node (lf 11745222795) (lf 1080947480969183256) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 105015306502194) (lf 64325524299797) (lf 64325524299797)) (node (lf 876645) (lf 1044938474622779428) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 10805780617) (lf 14630469676) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 1044909887320129544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241481) (lf 8707755008982864412714) (lf 15638241481) (lf 15638241481)) (lf 3506479)) (node (node (lf 10805813401) (lf 8265105215404137693238) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857281687620) (lf 9395535884) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129856946281) (lf 13556596804) (lf 62129856946281) (lf 62129856946281)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p32558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb41b044a589ba1292234c4df08d111b626f846c88d7137c235444b89c2112a209c3bf082511961e0846489db136c27644ef89b613ba788c2171e213c0e1d98f029df3085c77c4eef87663bba792c1fd09e53b6e2ca8eda9d7b0f1475e4ea3878a3a8a739c3bb1ce53a2e2998e8a9d3b0eb474e4eb3878a3aca74ac3bd1d290a961db82a488b313a422c4265842e0992134c21704d1099e10b826688570f142154425878a1092211c3c50845114e274845288a313a4228445789d2115a198c3b506610cd61da8334866f0ed419b437f87660dfa1bcc3b306f10dde1d9837684830854120426b842e09aa168c21905a10b5610c82d487e30f0c1f8447789ce11da197c3b5065d0cce1da833285b3086416c42d384320b4a16bc21905ad09b610b826c87e70f0c1f943ef87860fba1f5c3c307d50fb61e183ec884f0f142134429878a10a2258c4e509613c261e18f089dc7085c7714e75876a39d2791c7f50e6f20dc39b474b8e96075a790c041079d33d667a8041025e051478fced5079d3c763c887e58ff61f923c7c8370f1d3c6e0ca81c49e3318ec78bc3cf1e2b1ebc4154f13825a3bea788c29b014e09a2787c73110553c362ac85510ce93c2e2df85c50a453c26031855b07e53c1e10c86870d020b62081c10301fe00b21e7c3bb079d1d1e3d287469e0b08140c24f038d0e0de227ac4db09e93c061da8159065d199e3338eff8fea20d641b88349dfb0a641334efb877601040a18ed5079d3bc677889429df30f142d385229de33bc44c2437b87660dea77bc1d903c206123b8c7a30ee13bd616c802d04c206741be45558ab2155436f42bd84260af2779c1ff03093bc61c48a0a9ddf1a1c1bd4eed80e63bae40587158fde1c52774c3c30806153c1f74ee781da0a5a1bec3b306f93b961d9868706f93b8e2d380af04d51a8637186330d413b86295856c84af084404982569c07163c2ca8e02929717dc2f98522928f0844049825c91bf237c4a380bb13111bfe13c86fe91d323a405d894a9dbf0ff429583ce9b93372476f89c5067e275a76fcdc9120d1dbe1df85950ede3b6a76ec03d07a13b6e108809d04b90f4629883d08dff10d4298858f07760844049803d0dfd1ebe3f787ae9db304bc01f83011cde39a40a147318fde1cc276bc6170c221b7a76ac7b10e671e8c3994ed38a2a145c3494ed18a1a143c349445589c603f422a4ecf8bc20ec407682949d9b17842d9860689e7136c37684f29d9714bc34e85bc94b314cc2c7821101263a2c12d8e490ea926a604e825a8f0720f43c14997932e16cc2da8a58932f265c2d889a89d930814763c0fd02493b167628e090a6a38ca762c52f0a62382a18cc3af06313b0e38987a89d8300dc1e64ebf8786017408383f29d7b02942124ebb89ce057c016819103dd1dee428877a9d73077c0f681249d6f1fcc39fc8450e7d393e72787ca9d6b1a0c340852281cb167c2fd40e181c2004c0724eb3814a109a753cc4f1c123a9c6ff4c4f989e10c42178c54989f389421a8c4e9d63168c2138423004a1a242914eaf977e3ab65ea842f179d3aae0e881129d53062c2534ea7886610bc6214ea58bc2182272cc4e9020e3962751c0a508513a865df8bd5086a2dc274fc53b0b3617423fcc7fb0ff13a7633f818f06bd17ae1d9868f0bd61b7a74dc4e507661a4436f4e9985de04b40a24e978a5a088a74ac54900a20f6a749ccdf1d2301c472dc7570e2720fc389480985fa09f411247038f521c0c4048e5a9d1f20443ac4e8d8fbe214439a43c987760f22745c20d007609fc1124e898b1a16ea743c045023e037a742c20d05fa09bc1124e8387760f42740c58f04f216ea73fc36903dd39f61e685bd1cf71eac408c82f102104760de811d01b539e617e8e778d3a18f2386c7af0e1a1dae3ae8cde8e131c24414863c8dff09743b586ff0f4e0f4273ac65f02ca0cca3dec7bd107a1e9a110c03d042209c429c82209ce714d402083d09ce304bc0a24e6f8a6e0c0411244f183ee075c278874910a21fc2736c3c10c4204bc2324721908621143904e6b828a39a63ad872f902e1cba733c1510c8e05e4732c66b1cc71ce43fd88389cc3028c06d4e5f8cda19c436f4e5d878a169c05784269cb714142b64e4b81460a6413440058a8a00142b687619c961d8272cc5f908a9395e27485f908b139560ac834903091da627484548e1f1c3c3b44e538ece1ede3f787b69ca31b1c304884f1c9f214440c4e4d907a1ef23d9c6ff0f65001600280010a8a08ca725c83d100d1f1e41087c699ab163c2c68cd49c9320f43b54e47806e00d46834e4582b607ba3ecc7090fb1390e2a183d88f831c0c40447858e121e123b7c4150f821dba3b1c83f0ec51f0638687c08edb1d8c41f876c9c8320f43b04e3f8a8a15b271ec1170e471fdc2ebc8210e45057e0af81630059174e2eb850d0ba538ee0b0815d005938e60ab8155005938de3cb88511081043e05d810e9b9337241a0833d121137264fc833b123936e671b8dc9086a36e271bc433086236fa66fc20d04410b7671b82dd19bd36de6128bf905da310266fccdf1a060b7c6cb42dd85e60b741788cea99bf0b8c17b8cde9b1733b46c582ed1b6d38de6c68cf305ca36ca02dc05b00be07ba1e5c3bb07952da671b8b69006200d45f04b699c6e2ddc01d8b689c6f00cc01c803f16d5) (ReplayFast.packedGroup 6 0x40460ca83990389403e1d9819503dd3f3608285ef1f9940360ca837c9f7f01b47df500b846e0a927ecc2690be23f62804c5f9020e115a7f1c1531fc5401e2c38250a00b028c8014fdd9fba0f32801c59d04d13ede1ce8fb6a003078c788837c9fbf0d847ef81b29cf316c437281f71cfa39e47944fb990023ee2755c1f50e4a1d147554fff81de07d47fece7d0e471c8c0894fc58dda07f47e24fbd9f7a044a7fdc1fd1f0a04527fcc04501b53fde02682349feb01b40bc4ff38b4a09aa7f8c67b0d451d0639c8790836b1d040da4fef9fbe06c27f6c4491fd71f443fb4fe985663a727f3c793109d3f960fc8fc49e531b9c7944fe38c9a0c627f0c6e503ea16cc05d8eb09f2319343e7cf910f9d1f563a687d48e8f1d1c0d94fdf8e8a1e7a426c1890cfa21340d947ed8b661fb273cc7f70d8239e27eec56d1fb71f043d44faf87663eba793cf2709e93f662d387689faf155c1f84fd587c2114a7e9c73f03653f4615685d29f9f1f843fa4f9d9f3a11227e6c3e108ad3f2e3918f9a9f9303bc0894fc79f0e0f3a7e2c5df01de3ac27cfc5b11f3d3f0e3ef87f109e918ae31586609d77034c75d4fc1829a052c15e87850e0d3e5e0c48f96832306440c9802c9f2f0e347cb4fbf829e05e27dec5d70e9d3eee3f487cc9f7320643034fb7832a3b923dec7bd079d3ea637681fd09ea178407687f10fee1dec2eb881f1d9e3ea40894fb58cae1b7a7d9c40d1f63179c2244faf8d160dec7d6c62b0dbd3eae2f382949f5309e43034fa78ada3e963e087569f471a3c1be4fa18dfa1d541124f9f81da17847584f9d9e62044a7cdc0ed02253e660c48f978cfa0d827cac59d04cd39162738e449f2709541b04f918fc211aa7c7c06d02293e360fe806d1f1713d479181789f131f044074f878ebe1ec271ec06d1c793e1639184f49f071dec38f4f8183d206127bfc67f081a129a7bece3b06693dee07b844a9ef316cc7584f778d2212c279cc1f701763c9479c87f703a2175c0894f758c9a3dce0a9846a9ee305641994f458bbe3d12167c68b03320b3c1bf4f558b621b940c5867b081a1a8c7aa84a68e831d0439b81769edf1cfc3a5484d8d461d1e3a3884c9edb09fc6104f6b831e3da633f83609ecf06cc3a181129ecb063c2534f6385960cba7b0c15906693aae75581b29ebf05440bc4f5d8bbe11227adc55b07e13d660f181249eaf19ec2534f558f76212a7a8c53304fe3a2c7a5ce8f0b793ce60fb8f4a8833106472c4f3783fa177c4d4cf390c0d1fb63728f511e491aee33e89a90bc2095440c877b0f2e3cdc14a460b8e761fb2302c60b0d7618127a9c1f709e93d463f987f71052207c7a7c6a30d82181a7a6c7f909e93d2e7928eb703653d263fc877e9e8f006c1354f4581de11227a1c5d702293d060c481b29e7f02940714f3d83663adc27a4f3b8bbe0f542254f399e6a13d279bc1d106c13cd63fc88229e673aa408a4f318f961c7a797c5e7052d1d0e2eb87429e5b1f643d644a58cf61292795c4311a0d3ca627a86a31e4f20a43f94f199e4a3bf639181149deb20a43514ee78f5e1d423b8c7710ea53b7e05380af0ed13b760fe80bf1c7b38f427a405380a601540f74ed9801e1d42145c77705153b3671e8f249d83075c4024eb18226181c754c72710493a6629a8f189d2f17bc30c4e938cf620f2742c0ef022939f637384f49cf3207c3034e6f84a60d82725c2191de913c626d84f09c870eec73e4a59806a3a4a4d4c6e51d99216e29b8e78821f07d40874859886a3b7242bc0371dbd1dbe04e876e90ab085477e485387623b9a428c20d1db10f461dd83d0908b09fc52c484387763b0241fc595135120f626e8ea8906f0ef4721482f807e39ba410c5371d091fee1068e96823b011408e47ef878a3ac23f5c0411d311e9610b8e4a843b083410e429587620a5212cc21104b10976108825c84bf084412f425b8422096a20bc3bf082d0f6e1de83da86370ebc18d4235841e08d2118c20f046108ce1078232845f083c117429787620a5a20ac3bf08290c761d7831c85270ec41494223841a088a10fc20d043d08961068224857f084c15f42bb84260aea1e6c3bb0799118e1e0846287b30ef41ec446187821182253c4dd094d112627084488e9b1e943a647938f4a1e4a3c0c7a50f011cee3d2873a8e4f1e9439341d78ff6075a3a2c7fb0e891f263fd87c88fa71fec3e947bb8ff61faa392c7fb0e491e8e3fd87ba8e731fec39c475f8f461d7a38ec7a30e391c5e3d187168f131e8c3c4400f8fde003a38dc7ef0e351f6e3f787da903f208440f47d190421f423bec8210ef91dde41087768fc320dc3f04829908a210a3f4c8450fd11f1642287c48f3321143cc4773908a1dca400c85110011c2e428870a8fcf21443f347df90a21f7a3e5c8510f951e5e42887968f1721443c54817902e20a23cac8170f291e8641787a08e3320bc38c45e9907e17a23ffc83d0ffd1bf641e86fc8faf20f43eb46c790ae1b1a427c85b0d8d205642986c6900b2164363480390aa1b1a400c84f0d8d17a640a85e88a13200428447ff8ffe14223a9c8050a111d46401850883af1d440eb474f8e9e075a3a6c75303ad1d263a681d68e171d240eb400f8e16003a383c707001d1c16382800e8e031c0400746fd8dfa003a404c20d0a5e20221aec3ad06b90d7e1d6835e86c3)) (q (ReplayFast.packedGroup 6 0xf6c5378b3287b70b6c5a19089076a0f6c56a8ac7157e0fdc3128ac1049229e401b804f15b2188c1748ac320b61a541e787b10f5a1c5c40b80730c6a189e0b490568c4b0b8c56c43db85b62a141ed82df0086422459f8b65162e150c1fb82491522013c31383ce87b72d0c58242b58c4a0ad416d8b4314de0f6c56a82ed16010f6e16d8b4321122a145638ad7157e188c1ed4a8585b62d0c17682f704862bd2537cac505da2be215ac62521120ad45928b2f158a150c1228a8107f600d411187570f8215b44f5c66504862c222d7cfa50ad10ad631290890b5e188c55b8a6f158e2cf415a83fd2156428459a875d085e1ebc42142b5a1122cf415a89eb150a163c82e8ae894df2adc5378ad70086428c5478249162a088c3328a7d8eae1f048284a6f956e188c58983db848a29e4537854304260eec1d583db1592417455e858f214a1d422d7c62516a20eec8448a7d158e2cf410680431672188411187550eba1d6c3d7881710ae0f4431e90b10b5e1ffa53ec3f714fa2b4c56b8afb80862bea569c3f70a860eec1d983b5076e2c4c5698621168a090428a851705b2008c1368aab157a0104108858f1dce0f3a5a2c3f707760ecc1da83b70092006c00e805705b229e428e885704da1e9c55e821116892c4e02183f715f73f1c11146258c4a2d445898b6315f62cca581c04f02e201ca57dc2db15b2010c7e387fa94fb422457c8afb157e2c0c0218a7d0ff52d8e84483b3076e2cfc5998b43157e2c0c0218b630a2a29f466f8273211929f67ce824514f92d8e02183b3076a0edc120801b00ae29f47ce8cdf04e6423a5a1c3b3076a0edc16982d10a2e00741204b13a1120ade15b8b2507f642ba15bd08907ee0ff415b46258c4a2cbc55bcad516c60914546908916760fe40218ab7168610bc42187b10ebe090c11182df16252bbe051826c956f4174577827321122cec1fc804f0086090c66f8b130eba1c540398171156d2b8e04980c88c4b18948568ae3215f09145404ae395c609145474ae3856a2b8c542c245150942a63e0856a95c741740219089048a2a0c53d83f7215127ae02183bb2162084c1d987530ebe1fec66f82df04e642bc7718ae3049229ea15ac043077642c4109840b085e163485789eb056a1d4c859c75f19bd42c684483b5076e14fc2a1824100ae2a0a857c6d507661b741da83b7215e14542d48241003609924f5c42f00864224112875d0f5e0f341fb82b7848a2a0a15ac3b3076a0adc15a89eaa15f0ecc1db827304ce091453d50ad8c4a091453c4625a1121892855c3fd0086422482e8ae9215309cc853cfc719bd0f6e01b854307f6013c1de8213085e16341e687a70f621ea43d987ff0e2e0f6a852c03707f61ebc1e74f9d806e0fec3ae87af108610d42178f9ca14742941fd90a31085429601a854307f6013c1db87b10f521c5c3e080710ad6042c2fe82aea14700d42a183fb009e0ef442b87a70f621ea43d987170ebe1f0441b807300e2337c2b5856d03f203bc05f86e90b6a177c7584f9d8a860fec02787550eba1d5c3d987150f8220dc03980710ad607e407785ff1f3941761d983b714e7169c057826c8c4b0ecc1d583b716662cfc5398ad916ce0eec02183fd009e150c3128af30c4e210c21a842f15522d1c052905c8c4f0ed43d887a90e2e1d7c3e080730ff615b40b482db0682198c1ab8b168c4b150c02782130b1e09cc66f87550eba1d5c3d987ff0e2a0f6e3e0883707b618a4313862500e615ac2b685df204a1ba43f28804a14300d417687fa968b150c1de87b30ffe20dc2ca858f088e109c5a2509f9f4a15aa84ec58f0ffd42661238adc93fb42644fe509ba0421e467a68790a1330cfc5145097825e188423150958a5a3e9c3fd50939cb6337a848c4e101ee075a847c26515c142361338ae0a117003c3ae5089876a0edc843c55b00c60902842c59b1d45420e04590818036037283fc75f044541f604a875d0e36032a83dc05907e141c60d29070a0f30e344b950778eb6205c31b49b5936a0cfc4825075873e24aa839c59b0b9941c634a83a6a0df20442dc506d843a41ae82f80c8a0d3291419f89f68f031e04427506787660edc82c506587660edc7ca506382863c3c31d50618126032a82fc7190eb141762d3826ca0b70ecc1d150598146099282bc66306ad415602783daa0a700fc0a18e699cd2088a828c3f70a863b82827c54f07e14136314813308c5412e11290498c76411e40b875aa08b188c31d43ad875a19f4400504380861c341e44fad8c5a3eb2820c67d0d4540fe6468dd1060233ca81ec03f043940ee05e81f503653ec607b8fb0a073191c0a8846a8d3f3c9c34f50378152027c2224fed83fa03bc7f684f4a06b00d429b82f7206701cc39cce5b04451cd632381510dd607ec0bb87350e721f7c41c846b0cd60f4c2af8408a06303e407d802ca05f062433e835ea05b197419b502b83fa3f22814c1fd09e9409e326815306353e661ca82551f3140960a8864708d1295e158830a909b0e3442647938f261ff24d2ce3b005a0b0c199499794ae265c4d2502383ee062c79e5017867e405a810c33f029e192418d4a57932e29a42db8a56a03f059423b501d8cf63ca280dc1fb02f140663238668a02f053c7c550158b6a16c44d74f6983163da2809c9030b6223fa494c5b512513e2e37581fb1f15) (q (ReplayFast.packedGroup 6 0x6b4735822495c3166c2134ad58b4e10a2564c447153104c604a8433019102461e0813101221bf255cc18102fa07ba557c545009a08ca556c39d05ad2a6604a858d15312aa62a183fb009e0f62552c58f04f2251a54ec5451fed1c063b18700953310cc20a4a958e66050a549c43507992a3636886cb0d6d29c632f901e8f43010c1124397844a0e5c3d08758907300ec01a8b6e8e1b1d8c3ab4229959a026454e8a950a72010c185870d151a08a457b8a71160a088c3ae875b0e62205c57b8aad10722bfc7388621154920e61d98956845314e402183bb07662a4c55c8b23025a088c3aa875f138e20e41ad822915e52a4e55886230a72010c02b83b5025a2a4c11187550eba1d6c3c18731102e0af40a1863b062205a43318357160d2a4e09686230a72010c5578222951b1c3429c804315322a4c54d8a8d155204b41128623155f1d543ae875b0f061cc4553c817057e1fac552c38d0c792a8e29c804304452a56566809915621c3457e8b59025a2a52386c70d155a0c045824a9d959a026457c8a9d155e2a8c09682eb16662a563118a9495472be402b8aaf15460c4458482eb007e2c6455282230a662cc45778ae704de40f2552caf9155e04b4175803f076a1d743ad8731102e050c0b4830b16660d5c29b862315912a8e01f82eb025a2ccc29b862304460af43c18754952b00fc29b822307661d743ad8731102e0514838863c8e1b0bb41758ab8857314e40218cde84db1c34741422ba1222012114c057041e0ecc1db82b9136208ac11487530dfa1624046826c951b09bc13e8a9520ca2a9a538c26f20ce2b82536c59b0ba91e2615f87890ea520e61da89c48e1f1c3c3d84729809a2afa04cc0991599129e37e872888cb10b47394411904e18da0b7ce410465026604c85390a6e2cca04cc411165205bc2328aa9165210440b7846515262a8c0978a6d00860ecc1da83010c42088c04c875d0eb61cc440b8143028a18ec31e81f3094d1196558846516be2d94180812f14e2010c11180990eba1cc43d78143028a39cc1e7816902e2069421683f510722a32545c0150046037a4f4c58f0b751196021824d08ca0c04111875d0e621ebc73983cf085a0fd44f481a51ce2051c588816902e22a2c022808b14eb006c06f446580862b5423282230eba1cc43d781451d0606944f4c42d01c120e6022908281bb005401180dc88cb0bd458b43ab9d0639ec2dd416f9562015c1d5810b1652010c20882f504461d743ad87310e2a205c59e846502de015c021810b05ea088c3ae8715167a047c548461f802a008c071416f87660ed408f8a8b025e188473881430c7618f40b784a7867e129c1c689e8894f0ac41d983b5067e27a40c481b30e7a1e5c1af902f0c3e18f2232c0570086042c17a82230eba1c5459e8aa5049e29d21d5cb290822010c5588b5916920c0411187550fae04bc04c862109be118a04cc3010446188409783c100ae083c1d587550eba1d6c3eb8731102e118c2328e71028618ec31e864702a219ec0c581f30dc619ac7338839009a1eec0eb86fd0132129a59ec04d02e201ba59dc6211ced2ce62358a9f87a6115a416d07f1059186e287851d0ba9182e2d88eb08947199431d441195622ca402183bb00ae15141078b390ff61d543ae875b0e621ebc40b84a31ce6215c5a487d7025e188473881430ffe118c232863b0c7a07cc0a884110cf620f4332860b02f1128e54f84a320ce2baa251c0430ff62d843ae87af0e620eec02b854507660ed409781451d06215c0d2842d09460b6400a802301ba047c54344a38c36128a59ccb290086015c2a283b3076a0edc16d830105f60b4416981270046186c28e826d15522bcc5b08b230946337c13983a30d6a2d9a251c3bb00ae083c3aa875d0fae1ffc3d784650b1e165474184a316ce2d1c2169084966b11048424aef87660edc2ce8aee965f09fc66f4b25843e2c5674785ba95bb16ec859881293d70edc15743db80e23bac2b5405795ba09145928b2915ba2b3458a852d00ae10b484489eb079a1ec43af8add164a2b3458a852d21320f6c3fd4b2595ba09145668035150d2c5684c8b50962714cc01a8cde9617150c2b54b0184463e1c1e6405795ba091c02b4af593da0cfc50d4ae98a3a09b256ac12f16c12b4e76183ce9593198c31d4ac585ee088a55fc037079e3b0c03847518f6e1d42541c7a7079d1ed638487b48ee316543b88eda95030cfc4b549eb87ee0ff454147e38a2a175202bc057056f0adc296852b15890ade597853915a9015e56e83db159a015c15b8b2e8fa31e3c3a442b78086422459d82230eba1ebc1228a8d07f20f3a15ac5150b99015e56e8acd056a0f6c15b89eb0776010c111875d0f5e215c02b42498fa21f8a02bc2b507b62b3402182230eae1f0484483b5076e42c45408057049209042858515157e2b1e2fe85d0957f15a42b5866507ee2c2a540c04304461d743d7908915060fdc1e749eb95ba27ac55f822293d72b748448b250a861d5c3e089eb0ad215ac33283fb1612092454049eb8eae1f0456e9089164a150c1da83b70bfa27ac2b683fb1502015c1208ac18a1614542e849eb93d62b7215bcadd21120adc56e8acd07b62bec5994abf806a42ba55bce6302ed2a162cd8eb294fb010c53e822294df013c03946358cca275a312c03f02e240ca1edc2db1686) (ReplayFast.packedGroup 6 0x34161fe83fb1a091ce65c88d0707fa346a037c73900dd45f62a19094a2f7010c7415179809e44845855167a2ce2f528bbc309058e0e9a8baca410c0627d28b9c36f03dd45c6324833f0cd5444e376911309e945be09b81ee9b7303f405080a509d245142294c2f9b7230d4615842f185d45b63868222a2d7059419a516982de1d5270fc01d01151e8e3d1882297bb2f7470883f91c3d41be8378758a2cf38241fc8e1a9663152459851659b762ebc1fc8dc0a28735d46bd83f9174138a67148c59086238425d5c13722852e0e01d876b15c51d1e0c587471fe12c5e58b8b8305d62eaa8b1c363061106c60e781b0a2c30c047f2515f8f1e0c628aec363074d456e23b84a0a2b3233419e88c6a2af246c1a08a44a2ab25048118a3a9a2b348c5ca83fd1a15338e1778c5c98c7345463182ef19c544e60509138a0bb1bac82e51538b6628aa526c5b30b6a29328a8c5b31a39453e0d0837e9d873b0c03b4e658c9239947df514d998e452e0269118a293151455791478ec215aa5cbcb17172d44ce5c891331a0d2f365e68bdf07ee2f1a8a2c06108e20fc28a1c36505ad450637186330cd144fe324814f1d8144f6375913b83f613d207ac01101e944ae8958984a27306dc06d5137885e210a3b6c76d04653a563b387b71d2944d605081b701c5442e009910aa2670fe46875131809e2afa3dcc7df0f7144be36686d70afa19d2301c6e90c0544b61b4826aa2570cf44b5505182764142894c3d508d5449e0e180e0a24b1344891c4d501c137ee1fd83fd1bf544867758070836b04ec0f981b4a0bb417427a511f846e0cd288ec237167d04c638d8130a23719243355119806e01c488bcec31085445677f84f48c071924301866b106a2072889c7f7103e180a888c7af211d443e4b98387130d443605180de894f129c0a2510b8036022a884c03707fa441e0268aaf216201c2882c04501bd440e02c83eea203188c87fc12d057d43f659e83cca1f739041878230a1f304b481250f7906219a287ac0ab04d1434601a90d082670f040994b258a662c923b8c3bf0ee138f60fc8e3c9c8714c472144a38a52128a59dc2ff16752d1e2178b4694fb14ac53e462585ea18927dfc1f91f7d1aee1c586baa1b7152c86d50f3823e3fe2597c03b165d42d601f90b4a03f00f480f50bd8a5642f2848c3b121213ece07b8fb29eff063c7bf50f1872a3ce2875c53921d5434e0b090d2a1df00d45774b3f82b22cfa41cc043107140be1c6902ea1db07dc73e48598776216242bc3bb10ad20fe108883e905f083441750eb80860f32874c5430a8a353a873c219042e43961d190e3875206541bf508f8a56423a7f2c5391fc943862a5854d0dbd0c663248318a1bf13d47f5844a8a3314642888586a1bb01841f650db8b2e14ec29150d98aa60fba86bc05d03dd434e11d83349793080407d81ee977b2ef45e490d307f6381a5e4cbc9177d2ef686b8bc91779435e8698df8a1ab0fdc6874dad9c3a0fdc7184da58a8a08ca654cca905d60c046d44ca999660bb46424c8399060bb41758ca89907320c1808da4996f32dc6d68301190d32de17682eb196d434e1fe83f91c312f265e983f717914346849806ea19f3eb416b44e989d203f40f750cd8b4e02bc26b84c30851432e2f88522a1931c8c79250c78b661b9430350c581de177c22544ab815a12ac2144fe580863f92861c0a304d543060c590bf83ee06ca80cc6eb2031409631182bc9f871bac0fd8fc3204942f61fb8f20a17704bc8294e6b807e39ac11150b9a03242de3ef8830a16b0bd411150238dd6408a859c023002a036a581c0331605408684f822295cf00fc5734b65807e2d9277dc041079e1e9c3c1812d057a408477d472b8e261caa858ce410e2142be026856d0ec208ca856c0a304d142ae2ce87a4a06700d40269032a14b1a542e9509d9dc20f22766c1fd1d991e261088527213918a61888230826704cc31487889fb70ab42e74ee19fb63b8276cc6210c75116e22d8ed8a1471ec438e8ae2a14304cc15f50999fb60f3a847c3fd10851f562ce826a88bf1bf422f87fe88931f54224508d81de3fea844c3d3081142162ce85cea1071bb44d4507f9e6a181a3d0c5390f4141c6028854907b13c3e3108f0f1ce1417677f866aa0af07ec828c1770e6e1fd427a47098e121eb23f1c50b0fc5407e2188e829fcb3a0c7c387a0952b2a543d8442b815e169c21540f58036036a078c0f101ea1bf27d5c363074539a6734813c9f3b0d8c1d0426d808609b2787cf0f0c793d6e1998335058a08f42914f5981ee3eaa747c1f71cef2d9c27a4e679daa04fa731c12f0c423b625c3ceff09d92de63768f2516cf3cd43044aa98f621c5c5548a6e954f188c09683cf0f4e1ec43d687830e662a9a5b2c30104452aa63d487c10f621c5c3d387b30a862aa4027856b1fca01c25b1c59b08452d8602c83ec96bf1b9c3534b498d2206841be4b478b1a0eae29883aa968b018c7ad4b4387363bba59fc34b06692cf67ed856a966707647ac4b3180a208ca591c2a904d12c661388ba4962f2c5c17682ef16ed2c5e5bc8301170d2c461ac8aa48ed71c6c3b54b098a9e0fba573c27b15cd2c1e16b8b058a3a09aa57fc3631dc51e1e3ed878695932b241f74afd8dae186257cc2fd04f6089257bc36304d52bce2ce85d095df14b466f4ae785f6)))) (q (q (ReplayFast.packedGroup 6 0x475405986d30d9a474c35b91e907020e6c86c8bbd11de24dc500921124454616090879123a61b3436986b70736410a3c9c793145229142da8984a2eb28a45208985147a46d44a1504389761b742f885f51d4636e422980e3228a005490450179c821d543fd4f418a72410a79ad1871e6a181275bc255052524ce10a825091df260451f893314811e462688791055a0a9c2cb85d10a7623bc1028085242523be3c8924911dd28d65138983128246c450449f7944e260c4a08a0901863ada499c9bb142e281c2b282551b0523be4998597055a174429d912f054e1e442d585d911de019c04384c70f26180c90891850dd626a480b4603923227d419f860291df09447a080110036018c0718409177a25dc4878a1b13da283c49b833f018630c23c8c2ad0b2e0d4c126834706a2092c3c888ef11d7135c2e84793923a291452081fb2105180e51f89f50c06285a3c8c339098e16ac2ec86b522ea102423d83d306160ac43c88a4513f2250c5208a350dda1e4a3c8c791123623b44848919122a1ba43c9cfe30f263d4a3c8c7910dd2181c40e88230fc21e3c47587f9247a07cc27a4791a43227dc9078a3f0f2246328bad175123a29144a18a410dda07cc4d45175a496295c8ba524b9236243c3018908a30b246c8c2890ea2eb45d40fd84ef0dd61fd43fb878f103e463430389f6a4930e7c18648ef873e0a9c15691fd01fa143c100834704963b1c8568fb711dd491e2218124a48b1b3436b8674a487151484a52418d6a0c328afc0cf01aa38ea7adc34723ae3d6a5c1c27117053bbe781915f1ddd48fe0ed81e90249484e1289213030948f68c6903913fd24ce35a919291df1b6c18548eb8f1e24cc47588ef02a60c62499c78f0fc2463481c89328db71b6c16c51158862371280cc6eb222a40621afc1e103d202c471c41cf8632073c1af523b91ba0e4c463523980a208d271bce371f2d48de17d8cb2a46b07cc45b52338b2e1732918c6db005948be0de820aa44b4894487522d918e236c1a088b0a45744cc17b8e1d9c1638741fc8bd6a2b3456446d521382b2484a914c0450115489e46d88b1067e2332849d09300e542060089080a44b0d044e44e438b1e390a850c6232141488e0c48b96a4431b8c521516f870a280236dc6dd0db604d48b74d9199fa36441768df0a43f154c1f9521d98d20bbc674521b81fa114a90cc6eb147d485e1768c88a42b03ec0324a59809e2962909c05f1e8148460fb81fb11d9269686989a482ef1bb40bb5157a2ae2752907ca3f03f6246a906c55307d547f628591fca417007c00d8011047638ec0325209834613a2903ccab196210bc64e5205923207cc49f52039fc60acc50352018a7647428baca3f142e15948ba51ff8dba1b4c36d86cd21c247448fec50d0bf547ee29891189e831b7436986db0d9a3d028fcc59f084d47de050809f03dd39fe36e86db23c646cc73f51f58022004c08451f3826e0d9416851f180ba0fba8c0c64707aa460423551ef8b4209a2244c40909120fca8f6c0ab03dd47ae79a91869e8315541204eb38b3e3aca75bceb71e8147a6008801b01c5479e49b8a17141e46d450a51e5842e086444d914f111138de71b90408d7f18cc37586be89e3062c27851b1a36213d28f1c5a104cd38962068e2493cf16cc2da89e6a02f405c4fb51e189ea3fac7bd51df803e0fba4a8c0ed12a1477628b851d0bf52ade0a78649156d43d61bc90f506f5457e0ce82688e93457c3a451dba3b60cda099c2130265476e0f0837ea323165c2e7424981ee46441248f3aa3b306541cc82c106f5475e10a8219066147562d090ac83631b4c36686b709a2473a0bbc1f309ea1fd43f987370e7e06c40bb46bf8d7e13d28e9c6d30d9a0e7c35b4fefa05e0e340c48feea3a3152c2c351cf8b2e1742865c5f521953c8e5c8817118c905d67918174a39b006401380e2a3970e4c49551c7868e08dc8e35051829e07ec19d9050a39308dc1a6916aa38f0b1419851c58d9a1b5c1a98674a3872a044c251c18372038a8dfc2c50665344668883f91a1146f61b18c82a37703bc3e751b9821207ba8dbc1f7116d446e1b1919a970f2e1c88d46bf8fea1fcc41a88290cd21afc35051b583ee46d25cbcb9709dd46d627787f301861cfc86051b3814e09a27bfcf7f1f773eec7d951b18fe6030c39f8f40a35f03dc3e7c1530f9d4226033908896bf18cc5af47cf87aa19343e751ad94e212828d5cdcd1b820fdc6dd51a991ea0d044ac51a7825e39aa5afc6e303f62d7a897c353225d46961a3919c956f2adc33451a386c6099a8d0c6eb09e924b605e892ca33f008c00e81089d6f3adc277519d858239d2813cd8307fa35d2793c165066d2d7e7938b5e996f320c63183fb162d320e65b8c83204e34928cdcca91a3e31941778ce4972f3adc85f4b17962e2e5a8cccc530cca315a301c5650c05465e7f590c4a32b2dc462983fd1885409e177830119cd3a5674a8b309fcf0ebc3268fe7204d1f3e3e7844a9d1b435468d41799d1a05e28c9c347061935ee6bd83f71ae936b66d68e0aa1ab4354683519182a2462a5a1c2c11685463e0f08336a31b053c18c4f4183ee0e247a051898dd646228c5c3d50c8e11aa8c4c1fb2135461e37684ec990732dc6334c639906318a8c2c5652225437e0e890dea3073c24204518183a6112a8bfc38f1281) (ReplayFast.packedGroup 6 0x29401643d189ba137c31083d11e5a118296ac09f014a1da2209c09508254b4e37c8e96a5a3392404d825d031a1bf2967c03100e13f3e2798fcf08d53b7e2f78edf20054b3634e852f0b710a5e07b82968e9304ac094812d0e914b2e8f18a730ed14b261da86550dbd2b560578ad4971f018c5c74d738ca619d2688c017004a037a02dc05b04813386670830105da3202682cd731aee0fec5ce492d817e24b25c6cb8d1a0a34425c7c55b07dd2e365c98b8d07ee2e3a7f9c36b1fe5338663082ef19c14b1e7d682d2a09714dc82552c5860239aa961c1f5072a02ec0d952c18d0e0dfa797c0f71e5d4afe361866aa57b14ec2c352bb8ca2193c29152b987a6402295bc59d21854ad637a8f0b0c9e19d2959c5df0c0d4ac6323866a869f0d3c7b04ff5855e041c2fc928f1cb1338e0fc8ff497eb2f841778bf49997338c66552af804a10a2578c27115e101de059822880eb01dc0008074a55b0e6480652ab87d64834954c5570dbd4a9e8708586a54b0854152528f9dc60a928d8c243251d460602e83eca1771ba48d847cf931e26843e7896e852f179c7d890bb052d1e0627083b10bce1e0414b481d8bbe1ba42b28609103a208c3f09180a54705640c25289a51232ba734c03f1cd14a86127824d0309401e10a851b0a26401a8c0c7d32301477e28d91dea53f25dc4e4839114394a7628585150b9d4a6e13b8cfea377177c8dd529987d60fc402e8768a52f07d41ca80bb0e8d4a562d18422a52716642e752918da61b2430c4b678dd22d9a947c24503094a361218336a5173d647d890bb8fa61dfa0a3c5750af63ad20a0c5392175000e0a3800302813a3e3768e8e9b3704bc0968d9aa51332741fb8ca6a50f1bb43738a46967714bc59d525d8a724972910c6eb2441456e343915aa46b07e491a52198dd24862900c60d240146fe32c91bea38f19648e351c98caa47228c6c33f23193dee2f38f7aa50b00d43fd4b2f8a662cba8b5c65f22d52aa61fd8aa888bf0f0422f444989c211227e0c14f1f814a0e6e78c31086a36ea940c27f1999428e85183cc82eb07ec0ba506d807641b2938cc311aca09c4679523d97e648f260ec04518393cfe7b6927118aa09c468e4c1d887e3cfa60dcc1b04fe09e46684c1b983a09cc5fd4bf397e6306a667c59f08452dd66918b7518b12fce140827704fa2fca60dcccf17f209cc60d4ccf84fe333a93fc0ab06de04dc0d1527d80b243622fdc54b0bf549ee67f8c3d04e235b293cc47d20f549de1388d6a960314e40218b00a4eb2fc413a8cbaa4e701040218c649e2f14d40208f170c7d49c67b68d84a30f0824763507f8dda41fc8c349ff829e05444ff526f85823c0a7b6d26f04e63db2937cbff04f2335a936c52d07f6013c748526b99f230d41388d66999f09e41408cce96db2db413c827f170947f68fe91ce9c430ff41fc8e20a4d309ec1378c089e1f06b478752679c723c127e3c7a10a72010c7e352658a6a3492660c04d009e3302931cd0f1616346a930c7a11f0e43aa92fc30d063e0c2a92ec5310a56348a92dc52d0a6614e470852599a3a10bc68b52578c423a6292ac6230c79494e40b92518c4218f25cbc1f7172d434602690d0a49f17c4751921aa49b36ec5d783fd1b99409e8138ba0a4972ed46f683fd1bb52db65b6827316d52dd61388d8896332dd458c8b94a49301347485231809a48462998e91806a3a4411140e5889a0392907cd0b1af209bc6ef4ec3908600dc76151ff843248c28f3c0411d3106c626881b0a3a7188431b506d812609c483651d18a66088a8dacbb91be634046ef8037211e3e1c3fd47938f2624fa7efc04f009a353a4fbc93712ee0e245004791a38623d20d8c4d5055a0a9c3c881b1238a157c24b86cd0da61adc1cd83810bb2123c90284bb1fbe27dc73bc6ed1ced180e8a1916704e644ca0d8c603010a0d440d89042a2eb1dec7ac4793940e0e244c041b1898e0a9c15687930c060214102849523d20d440c2815b243e47f48ff8bbd097606c41c091e712ed410e1028a35a47e06123c9c603092a1e443c98603010a081407e90431d911e4e36986cd07361ada301c603054e0ab407e91fd0f260ab451a81b08f27180c0f480fb01fa12343c949f1867e27c28adc39b06f91e4e86c84c70dae456a301c2ad054e1e443018087098e135436986cd0bb21e4c90291d30d6e0e041cd84bb236a3f7a55bc33f156d180e301920f146b0ab415385d9097628d27b4c6ed23a128d61c0839b073e48147ef9175146a1ba427a87f10fee1e5c3f3881f1ed241d44bc897312fe19fc81192110c0d3da68e889b91272280c51182551ed13f7e51c8a07127e28944dd8981031619fc06182551fbd4846219883ca41f1e444775205a422481251aca3f241e486451a523d987e35bc1388d00a44731546f782751b09180e2468602a4270e245015209802e00940714603898e0ab430185d923a71e4c50b8a0f12ee243c50c86eb03f647462da89a8a30b09547ac4603a30a180a477c6d30d9a1ada301c5d9055a131c3c9879109aa0a9c36986cd0dae128435b839b11de157c123824d23a245ac184850f0db607c430186eb1cee27da301ca25130228fc2da860291df478c2ec88ef0f2546d690891b491df049447781f1236b1bac4fb8b6789ea15945b351b18aca18228c2c2ad054e1e44263918523fe)) (q (ReplayFast.packedGroup 6 0x72e42e881b115a072c1dc82ab114a144428f8877074e173c2d98dee83970ee442e881b115a0aac45286e526c6225c2ef84e110e200ac0108511004e147c00c83c51eee22740c5867b1eaa224443b85cf0b663fc442588410e8a111405990bf0e8e22840e581f3100221a4245849d11510ee640d885d115a21c41ca887685570aac1dc485d90ba206c43884c7114207dc9b18897077231fc56382ab11492b1e42e85110a3e2b1a63fc5ab0b921f4c45248eb810e102242ec81b004e00641e284d11126038c753481b87720aac43b88eb115a22949b188970a22147c2e783c510363ddc44e84d3112616cc1e28e24903721dc45688a50dca177c445838b218e206c414885c91d70ee41e284c3113a21dc9b188970556229447584d7112616d471248eb8a22147c47549a998fe322a42ec5b320811f4e2ef908289170f0c3248647110e29c444c43b985520ee222ec7f70bae40aa22dc4d310e10ee643088a507721174245845b0dd2123c454451981de10c421a8f5d1c9e4aca245c893114a144428f88770ba216d4704445b91264d8c44b88a50bbe03bc22d92b310461f4c7ae840d0862227475881f5096e21c222ec3b9112621849b18897114a22843768f3708b716d443b43b9914a4d8c44b8861051a0f0c79d806726de22841dc888f00da4cec5de88691132122c28c43b98926125445483f511421bb40fe85df078621a489e806900d61fc43fb89a91fda1f2c2eb881f0b1a43148158609012a150c29383b908ce29c474a909b110d0ee643488a9114221741dc88991f8612e444e845d08b54dbe2469363112e2294447806d10d2121424e8899103a22a279dc861114a4d8c44b80ef1e76228478cc1fd1e314db62eb87f71e493cee9b188970bbe03bc9b68115091a1c7c392888f0f96208c79d90bb1132120c454536d83f24dae2488868a6d30e3482053638bf24d8a9b3c88b0cf64d967bb889ca6c70f0c1e2810708b14d861e183c50bde11629afc5ef08a13e0e8158f831eb1395e0838e56a5ff14d497f535d8b62420a9add163061933ae0ff900e98d7374468f82f11be1317e64b8d01060237da174c2e905fa322a174cceb18d60ba462f4ceb85ce0bfc67553598d5e1aa436f5357887a1da271bc38d1c6d4d562ab865f20f54d4e35587e2a6a34d04753534f83ee3ca299ac6ef0ce9194e2ab865320f546e62f7927c99c3338499a51738b2e166436f501b829e0cfc80d50a7a3ee46e27b9c539214d0c9e193917282f319340a881791ee54d362178dc4a697029c05485a8a4b7496c854d25d1a16149c68450a78086429a59ec7570a0642a21e4c3c90a8a2cf29a4c5570ca60fca9a3d31b18a54d1621e8428950b110454240c9812a03229a1cc6705ce339a9a0c0fd01f2109a6eac5350a56375215fc623057d4cfe295854521f906a60d4812b028941ce21e907295f714e457d533d9bda38c434e8e2ea43f17bc90f533b81de3cec7f58f24a67313441d4533783fa468215ec62305c60af278fcf1f00053c9e32f8f269dc30ff4770908ea66b368468653338ab6090c73a8240925b10d46cc48bf925a22fa775ceeb0ad94cc62d184a908514cbe05785a704d14cb628b850f0b0d4b2e25492949b2f18848254c7f85da0bf41808c7e9917322c17582fb1b2d322e64c82e519150d3e32a834e8fa3053c3e8918ca0c706241c681b29f6b099408092ca845b1e0c1078623025a1ffc37e822d2049139e2738fb49b733eb416c460b8dca182a1aec18906b92be6310812f20c5115629b8af88393082405284550dba17d46dc411780e242c47fb41118222072408b532b875e053c3a6532983c20dea993c52b07fa2afa0e7c387039d4c963768f4ca3db099405391eca63b4c7462b489191262244016532384964c86122916aa63f14b410f4f2b9e56345a98ece0b086a38ca98dce07086a38ba98cc59b08514c5e2bb857d0a454c5629085130ba9445661891151b754c4e28d85130b0d49961408bf69b4333846d082eb1949417e2959264a02b10d468e40c58076089482f80c4935740544d585b714d54c4628f85110b994c3e28a850d0b0d4a9610b92a485870b0c1974d798322071260dcc1b1af2342c1388c488e031c04119530d807206b4065530b8a662c54597413182621d72984c5450ad54c1e720822ea60b047c91451af8bce46ba981c58f0b790af62a283110ada201c7208783046a002415e53018422024c37e52ffa03e3c54928482d8a6e20b4928476d8a76184c2e744ff81264bfc27f84fd0eda096a97fccdf22d21d542818e4904b545a68b48cde839f0cf415986490cfa073c4189140839f1e2c3cb81cea5fb03b47de45f7876e17dc36f4f3d83ee3cf297dc5c90c314be62a783ea8337067c0cd52d7808a4b5a97bc1a10d220dea0cdc19b00594bd60f1844f09614bce1008ec69ccb0cfc73252afa55e148a978c3df0bea115a7bbc1a11eed1a362d584448d131a243468522a5df17bc3b452ed81fa115a96cc53525b14bae2a686570a45299609390529057183c36f47db8fb620aa04ec4e109ba02742ca841694bf138426e84df09b629941ee8a5ea5d30be425152e78bde4b9637a86188acf14142b352e3814a3a1a970c44f23e14b7e13e8ecaa5bb110496dc0a501bd104e27084dd08254b661e78f2d08c3188426e84df08c130760e18c1ca5af) (q (ReplayFast.packedGroup 6 0x664224445580761152773c53920bd3b3e29690b4858705741614e7f8886449a733c39b24dd38960518ff2820700641468765020537ae1d7913e9adf084c7e04c8ba49e4bb2612c5a11cfd137e26f8fe68ee308443b848a9867e3efa451c521042e1db479f487781fa1da218bc87709aa0c5a44ad13d081e1fd243cc889031221b243bc87310ee086410b83171e061d9412a888890ef21cc10c8217062e3c0c444886d042e0e246b54317862e222443c88730eca085c12a8d6a908310b48da43178432085c1bb8187032a22543528879115621cc3b283b1004a085400b889b110a21b426e831710be036c45480bb10ee303418a8c24862f086410b86a51136137444a888506f219dc43c8873042a322c6f5887d10f222ac4398217062e35bc2d982ad11450c5e3b28879115621cc1d88219051e0ab445186e50b661a8c6ca8317108137ae10c821706ee06542219208991721e443985130a42085c7ed923c90f322ac4398219042e0e5443c86c710d919f633b867b0cfa479218bc3171001225610c8215042e0de41bb86d1231d21f66948cbf04e635023c2cc6905c233a23b2c87d0eca0a9c42f47658f0a21f43b282a91146322c44a4d7d9ad609cc67e4c8b81de21cc0fe821718fe3db405990c898ff177c1d64c7d868e0cba3c2c785113d31ce96083a094df1bc497d4a5799ca33cc1708c6490f321cc455838b11111e16262887d0f0a0aa443c48ad83d20a92206c67d081a3d9243cc2a70eca148428985d11a2200942138ea68f0b21f4153887d1a220aa42898521042e17443bbcf3f10f11d9608385f925491d8e93b8c3a8d4f086418446a5834222b22f9c219042e0e6c78145e38be60a92284c6a70d721a92225c1f3205e1e7c3fc8e7c87ab0f543e587df08961b0c894444985960dfa207c78f14ae463215dc5f923f106360c7867f06c20a243bb879c82e7188c1fc85490a6a00dc1dd804d041e0b8c188802b0ece1d943b187b70e2a1ebc3c2850920e229bc03883cd204a0aec2f1840f01de05cc0b6818d08910dee1bd8377185b16948564bb7a56242dc81c4b6d8a8a14b42b64add80822b7258cc041025e2b7673383ce958f184c7534a7183ee07d446b48ad8432085c348837e915307d442f48a5914a2ec41fd8ddc914b0fe41fb8bb69143195499a489d8a6a0f3a44cc6ed20ad225e1258bbc912730cc1fb8c2c91231bd42c08674911f2db458c488b87fa35f2443c6f5055d21fe32a833490ef03b47b792c2838f00dc0e3422b89c208aa40dc6e9103521c6934927490d307f499b80bf1f952186102834b010a4a8a41bc52b217a150c77347b58a521ed441b485d98ba31cc1768c7c909f0904128481b8aca3992115c5e70455200e2c082508fd34c94411445981fa11623e6c6ed0bbe20143fc8f528edf177c889474d886237aa2cac09504e2165412e41e783ce1b7a3a2ce4d0f4e407a363c19506ed117622e8f2486870ebc1a1451f841a00ec04a8fa084db14e413644ff807613fa22dc0350a662b721e2c58d085e16ea1e1c2c106620cbc3689328855714c489b41cb8a6209e42dd8e7b1085071e88b80728057152491c40278cea1b4435b40218bc23da200cc2ab038e22b40158021004e00641e181cb0a3d0f0e1e183c52435072e0e388ad039612ec44e41cb88b6225c45081c7115a072c43f840d1f663dfc3e687cb11161fa43f886c710e23edc129928a8d8f20f435c8f528557072c15781c7115a008400c802b004e0aac28fc4d111210aae155845b114221840fe81cb10fe0f1443b80bf1f363e0c38f82550f96222c7d9936488b7071c26388ac877307f408942ab8772225a0e3c2ab038e21c426988930b6e21da155c45b1126147c45281cb10fe1b1c15580b30772225c7d9840d0f9a1f1421c42ab8556228437384ed0556228428f88a50dce071c438881b039621fc3f887f30f9620a47d986a3112e0e049b0873d83c607740e2472383fa1c8c27a46c7838e21c425e889c88b7071c22d451f855622840e5887f0a23178483f448b8bc2420a1d6c1fd21050aae0e384c910e1071e40d81cb10fe0ec4288851f1152122c3718745075a22840e382ab102a1e647cc88768557137425a889c838f0eb445082ab03e621a40e384851131071e15581c70d8e147c45486e30e8a072c43f83b11036122c1e2888b1eee227426e88030fc20eb4450918b091a223a155c81b078a222c7bb889d0316147c45486e30916072c43f83b10e8a137442783ad11420aac3a6873d113205449b5473d878629c42428887029e21a2363c3c511163ddc44e818b1036147c45486e30916072c43f83b10a221d1426e88050f763d5c363877d10021cf421683c3112e0ee4452921b10c24b0c3b78ece90370f1433e9366875b1d1428f88a90dc6122c0e5887f07620f1426d81f709ea1fc43fc8805075a4d9a3a2c1cb10fe0f0c1e285d90bce114444b451f8556123c45086e70a3e227423e8899039621fc1d884f102a2125c43442ab839621fc1e183c501da03dc15588608a3f12e4288c6950a224c443a283b9112e12cc28f47458d2a144498883c3078a4d7c45081f70dce224c0e5887f078a225c27a87f10fe61f2c39f88291f663ec444e8f771116418c21993688a3f227444981cb10fe10347dd8e928a23224c0d283c5239a3a9a1dcc3c3078a4d7a155d21b112d) (ReplayFast.packedGroup 6 0x89c02b8b5d065245cc29151c1814247029b2c22700ae07bc71d805aa6c71bbc35b536188fa2d129acc6d10d9219d297dd2fb126d15660df81b903dd127e2398559065a059c24f866082df00dc026816ea6af14142b5533b916e0e5446e5333a55231928bcc3fb22f113f6163802c82df01c488c871109fa05ba994c2f520a54b160b381ee9bcb04bc9624bb39bca0ff45d9532586022bea7d2cf3b1f4a15ba98bc54321f931366268df0a62b378c5da83f91bb54c4671c8ceaa5f70e5450e52eb88e20fb287ec52b21f94b5e1808c4087b701342a283daa59305ec0bf81eea58f199462052bb9fe2037a95ac19103dd4ac6090811903dd30169588c050a4e300a958c52d0a663162895c33d13e9229e8958958910b0ea48ae830890cf229c433833f11094abe024808aa55704d40b352a985ea0be468f5069a0d2246a824c87f066a15342c34b658df212823b5c53716c9032601d876b007603226bfc621209104c601d827f02622cba626c3011925307e5ae82d48ee318843b84bfd97fa307c62682711afd307e139827f183d0dd61ba826aa54f12fc0d1506b812a41aa669ccd305ea0b7c6424cd3991a0bac6c64bfd97fa344c13c8cd29faf06740cc802c88eb11d47eb52a5815a10a2945c53b20e549de7d081249f0307747c04eb78bc23ada871d0e306f149d61008b4ca4df0edc0ad81ff1c8a0614040819086930d2477952699df21674222517b8a7245ea933c103054948f614c932e9c7f14a471f5217824607ba790c5351e4143e617790f894a71fac76a889c949702ac0f7498d949626344c485b1132129361808fc69497293452585b714a526961a389a4a19314cc10f44e389c6432285ec4e3217920ae271882aa3ef138c96350a789c6429a8b9c4e322e533ae2718ceaa3db138c9ac432789c60c9a72fc4e31cbd2ae62718ab8a1c3138c8f64db989c636e22fbc4e30bed433e27190cea01f138c9534ff189c647da7d7c4e32555016e271805a9f5b138c9644bc989c62f2276bc4e321c1305e2718ed696bb138c7d64b4d89c6403a596c4e31f5d014e27180528aab138c2aa45eb89c617aa36fc4e30dbd07be27181ee95a31bc42c093350da219447f886b6956b39647ec44e589c643241f744e3956a2d340978b2d00822b445ae9217105a1a545968539242e138c2728c171cd610b491e5255838643ca835ce8b007641aa927c0091cd148f60d284d8a4730fd457d4f138a6a3c4a90ec6210f11485e55a8b5d06022b42905c27f086a3d028ffc4d30751479616d83a8a2bf008c1354f1385de3c4a894c3fd15f5435e1138250a13b006c801505784e64c0a7c9c53905ea305a7c6c52b21393c7e0208f1e9f0f14b402691289ef312541ab4f4d8af2148a694c53705da4952688c035105931f617e827d043e1d6c3ac8817102218f42838eca982f45ec7c38aa2952f14ac0208e82952b39cc0208a9494eb2a8c29c8f8722f5227e07785df1ef1226e05182a904c9222651489110682272a441c15120ad21e628e850f0ba121c60088a7490db21c46948c0d04e232fa42fc6e71f1920ae30a882a8eef487418092168e8717042e385228d4b06f4730467d85f205c457c45f385b20b541818b48862b10fc893418fa65e3dda00bc01710bd00963aa91d0802f435c4418317004a005c0c785f3073e036c352876501da0ec410c8215042e21cc43c886d111202ec12a867d152e305c60481d7062a052463e88848d4b07d4436418f831e22aa33ec76504aa0c5c1c0877f0f3e0a543608f92831f217c3bb86a521ae1d0c2608765062e0e04439915f110619f444f889b07321b9c444818f1f263d343cf4743862e1a543a14777898a1a9634a8d110eee479498a8317004a148475384290d4a12dc1d347778d2a085c68893150eed479618b838110e6227c33e91cd8b6e07f479451b581763ff28c7c3f11779462e3928112a2bf07f40fc889f0922219a89fc2791a4d44de0598f3ea25343bc01a87550eba1d5c72087150c4f1f0454e830f0c4d18263768608a22f10a43b450e78fe23c92313c56d0c4e01ca86dc35306111d0e1d386a510e61d94076886d1156226c0fa80bb0316044c3a192c2a1af08648cd50cb8a76173a864c06121ad3d4e3768f529d5702f47554a8383fe3bdc0e2445f88be2a0a3a8c10500590006000800902850f663a883d8a17f1a1435b4f69936227244e689c5235e273a799c1f71ed115c60fc806d1e6642ea2b7c57109fa15ba85ec553255142de7298b30a137091c152506387221a8200cc019262d417e00c92d6a0630064957468980321a22817c01925d5066e00c819a9af300646bc4ebb80323aea0c8c0190321051e00c81469fe3006495a4fed80324aea7bec0191ef93f9e00c92669fb700648ff4fcb8032457a1afc01906bd3d6e00c8f5a9f83006490549a5803226927dfc01921953eee00c90da9f430064818494b8032252a785c0191e15392e00c8e4a9d6b006475a4e3b803238ea71cc0191c71057e00c815e805b006401645238032148a7cfc43d16c52fd65fa8c069a8b10cc21a8d449f33086410a83491e013e0e139827f18113d967b28cc69edf2fc47b2c279197534be697827118250f2e01e83ca83cf07940f34f5d8dca3e7a7abc0fd26ad0ba61c082e89eab018c9994f3b8a5a2b12612c29d18493cde87383168893))))) (q (q (q (ReplayFast.packedGroup 6 0x12c426c469f8dce1a7a8d4d1a91309506e378822700ae0854a0d53bfa77e1b7aa40d1cb12b151fe8878958a397472c4c3547d86120e6c16c547b86ce0b4aa3cc0ad084951de06680d3005951d629d85d4a7d3065c9f45275875249d41d154738d0e505a9f4c1e503ce06549f44ce98da233a2639cc7307513cf679e892aa87f0644a1f5471a0de08922aac0570aa951be28a8ea2a8db06dc958546ba17a4f6aa34c5c72781519e7538988a8cb14547ec83f2a13b42741f74ae584120492256c51715ca12b401681991da5518ea09892e9537419454d5461804602b4962545f871224baa2ec0cd01a60cdaa2dc2c106f551661608376a8af492c39c826f204d51565948afb1599514e1b9813705b1358e6148ced04e2358aa28c4a91669513e1be8199183e0de2572c19f033a1a4a19bc3b51c7600b40f78137066d2a6e5618a9b04e22b923c0c0f70f013c2e5998eb91d8e3c2aa26cc4304e235d2a25c36d074e065c76852c580a64b127e5cfcb247d512676f900300360fca611c3a9074e4f3c6115447898a128232dc65b0ab94f769ee8a2aa8773cac5ff4d6d876607ba66dccdb04fa336c1398d6c974b2e945ca406f806a01baa19c6cf0dba18628a3c545228e2a725d2d43b174935aea19827304fa35aaa22cd6319da09cc6da4d2f9a5e331a57ec6cb15f94a6e1d383a918470b041bf4b9b84e609fc6114b8597362e1413b8b8a973709cc13e8b9a99b74a6c66d5443836e0d941d3544198aa347413d8deea87f3f5c1d34c3b97fe09f461d543d9c3638241fb8e2e8cfb00cc33e543b84de2ee2a1cc539229550de6c2826f1bdd50d63b58cb0a867335c13b8cfca8630ea41d383030d21359e6b3826f1b69484617b9210a85f35d468382731c1150b65d08273172150ae13f8c4a95e316941334945a83a24d41c58944957b08a455e8af115ad2af613c827f157950a62d286de986b09ec61a542784fa09fc614542584fe36faa11ccf3186209fc6e752eb980609e466d528189c64bac0f74d95a6b235cc7d74c979bee377c64b8f131b2949ae3d883ce983349ac60c8279250130665fb8273183150862a68660a83f280c1c58a2aa83b0e541c48a0ca83708f4a085419943a0e2c50054178de21ada57acaf5121d50565ae830aa8270e3c1c88944a82316fc2e28eb527a14ece48c8a41207228ca999c911145240e451052a9922227f69d989fc9b534ccc642d2a905ee32ca170c2e105c60be464242e199660b846d44f718cba3dc2a07c351061144b6055912ca81b12d4215502986c60b4c28e90c28ccf1bac3339028a817077c0f58184a7e30ea49f883a6a81302ac13554078a764fb2a02c53b0ba119ae374866a94d31bac3718a68a80703540678fe6a7730dfc34593b8a263318c6708b17226250066318ce107f22c5a9ffc53b257a4a7435886ab201d05060b88140a7fb05c465853fb85820e9a9fcc30302711a3e345868f00314f061d986df205f17ac9e04ce98b5240ba3c3cce91a4e3484850878720994fde345837ea7174e2c87053f59b76199470546578de2195c36f53f3a592442a9f8c30306fd4fbe6468dcb1ba236ec84bce731e5b3cb484b53eda2e6173a786cf0d0cea19541204ebb819a3aea9f5d32f1d4d4f8e2d293e2a29f04d460f46918d22453a9f4d1730d254f9e29085130b9d4e6600d9398a7cb11bc2504f0b89c60fca32bd0bd07e2195c78553e386d6099a9f0c41d0ed14f7e4e9863314814f764e5891114521afe0fd86bea6a74eac9a983eea7b7138c1f853d98da20d9c19b53d788f60fca7bcc4931ef14ed635693b4a7ab14b473453d38b7e1bc42e286ab27a3197436f53cf8da20d9c19953cd874e06c41d053cb89c60fb27bbc3631ce9363e7bb84d8991f33e46c78c8ea7931bbc7d65155a2aa29129e3cbff15f6310a9e2c3511f014f0e2cc93c18d16148a9dfc4e70cb6148a84ccc8319c242642b7512ba256290280ec8dd11aa407446b4ca39b3e0bac651536ba6d629229deca43127e4a5c51c50b1a16201ca9bec9f526fa29029ddc1fb11614ee63478522a73f14549cf53b79c66199471753b58d661b7a9d9c33f13dd4ec60e084f989f2082a9d7c1c31cc124a62db8928a75b0da40db83a6a75742f41f7465d8cba196429153a9851a1d941db826106d238e40f753a788de3c229d2c47b0cc14e8e13593a18a3a0b622d1c5a30dbd05d60ba913a9b1f0bac6c75163a2c63b8a9cfc51d0cc133c66778cf707ee33c29cecc4b18860fdc629539b99c22c5c1fe8c82a733008c0b35397891a1bea9cac6b507514e4e23984a0a7231b7c1bf8b5d0cc14e3e1b483a0a71b0da405587d4a7170da40f7538988e6059a9c3c6ab0d621b7a9c2cab906ae4e0e33786730dbd4e063168692a6ff27b419e8a1aa6fb0cfc48c537b872a247a87ec1b1232111d603084749bf7029c0844d7ba2d61282504c94107122822682c1ff03892f7601e90fc963f19946f04a7f965229fc1fe8b1e9797376c6f683f71bc52e8e6bd8d82973f2f746fd8bc507ee2f2a445cd051746222c5cf4ba387ee0fe45d14dd98baa1a0429148b9818602fc45c4bb3817624da452c8a5176637629bcd19918610af6332852905794dde8b991ed0ba94dd633091eca6e73974753537181460dec132536f8caa19d29b5c9fb067e247a9b4c0bb12714b1e9638c3ca6cf) (ReplayFast.packedGroup 6 0x243c19d89ec9f23053c42f4efda6d2234a6b0c8d114223ffc49b4bb397662342518c7691ac204141f8445b88b609424fdc06d03fa3bf489d49c1923e27ec4e08a371462053c7c88f7aa9f30dc4a7c49519d0a254408a5513a48a4b925d2cb85174937a66ed8de9085e37ba22dc58108b52c562c78b14aa031b9c9b550b7a16e41c291dd23b116d50a68339429218553fe05d922f926223b419f8942a44b489450d43ab8b1e0eaa8fac4bd15a92af6054842888b7094422d9501157a0aa46bd86130f223cfc9978ac7088a4aa255ed5011af60ab4a80845b0c22184c154857b0aea185c3c88af50942249c91791f50c060ab43c885750af6184c30b8611002e11bc9e08abd182e051ca45c1c3074d249e1868dc888b70944a80861308b64a0c250846727dd116e156892708b64e4e216912688b7540430886170c260aa42bd8575124e0ab491791f50bfa35945d78cf31b9e163c139845aa3eb1284156801720ce416499793c1272611bc9c5845123ea4eba493c5750af6184c30b86112a26249ca45830d1b665204a7f947eaa270aa430995010942119c997934d27dd544653a8cf2aa1f39ec1e6550d815207baa85cafb19e554264e9891906822902a83c0bf018622daa82c2a9265d540e7ac8f4922793ece4bd894f1f6625faa41c92b22eb02f445e4d8fa2ea13ba578c55d2781067e57884d91b1e067c13251758fe2287c8ba89b895e3363c5789482aa03160c128541fa83e25e2a7fc2ad002e4f04368900ca88b2bec7044ce9874e33a49e049e59b762c04679492793ca249ca22490b923e0e2c48554fd89a20e9aa3ed47d06193bb6776856a962b14cc58a8224a9f7018c7be441b87e24be402e841b0ed141be8378cdea69b4d346dd4ce9a7f60c249ad82c919d25082a7cc5a50d2543765c790dca9ef04d416a54f58b6e0632a79c44301c153c67b98db0a9cb53946c654ef973e09f445254ed8b1e4c2a690c5232842167a66cc54f27b5300666c8c0104f23482a13d48704cd4a3e2fc8e57020e4a3a89fc0ed1df9444632e8334a1bb45ac1f590dd0aae0cd2884caf3239e0a927d1caaf22121d9c05f91108e1b1c345574d678bf2359a23ac33108ea0cba6b3c107054933767d18522999b1b7c85e8660986b19741984c07980e44fc66e492784ee09f46664925924a16cc49349e59ace33e231fc63f13ca30d467c5153a2a6289a932c13505b118fe4f2942724c918e69ad90c28a0318fc28086388e571cac0014e4fa566393c86254eb85fa36ca252ce7d1e321fc40e887e7094953a605191ef853a47ba3f4c7e90c09539e6b28dcf04e633caa72cdd105da33caa71cfbf10ed3ea601a8b6d009a1514403880b1c821c541198fa900e1538605d90c0a9bf04dc1be54dd826a0b5a4f2cc2919da09fc6da49e393c6279478c88ca9ac33efc2284a0b98a60fdc625438d9286282c1c68a48999710d45aa485d90ba332c17583011ac1368e6d18d9907ee369aa6dcc471a1209fc70854138a3a504aa67d4cf19f55336a6683f0870f281c1c38a42a81b503422254d98dce423291bc2fd246d31366268cfca3f3011412292669d2f186474b91f8a04314b42a29020a9af151411854419a36314c13f8e2e9877510461d827f050233f2911cd17086634725f9cbf3244553561b583a2a43f487c30c43938726272aa69c32106ca07ba6c8c1351c950ba61748d90872728ac1c98938a9a30b9467f54cf9ad241b461c54cd9da642f2a65cad51cb12d1e5a38d168e8f1b8c3a354c987be106c291449f83c2127aa63ce591e1153160e081bb03dd530e0de81b703dd530695682d8a97f0bec580548f885a3d0209ac135291d28265048982a94b0ab4a5285d2a97b1d0c2f6c5ed0ab952ee36c86cf0ce9332e6658cdca9730d940dd83a49f4f14b47d38cdea96f167c2114d6d826e04d46b682d289bf1b942ef84dea96b167c21445a39a0e40545ff459f8b3e168aa59ce0b1e82347aa54ce072952388aa58cb6120f617d443b54af872a2762a56c3b50caa45ca15ac50b0569528ea51932ea7a30ed49e854aba0124dcaa54c43118a552863d094a10439529e6a38c1108623542a52c1b123d92ba61b78ae905b149a628a850d0a3a49a2a51d0091cb94fee18693fb061152262d28ff3291209aaa50c03b007e2fa2a4fc6d303624fc2317c6d70da618bc7df549da65e11129cfd39f0dbd504e28785ce9b273efc22b4c958da21b4c2ae4c8783624e1a172cc9505f60b946434c959b260bac64a449f83b6071202fc05f093d2b461a98ad09a230bdc68841cb886a072a27fc27109fd35e618b8d78a397504c8e5514f83d6453a87ec2ad21f9294e0208a52a0af14cc82b509b8bf2426aa3dc62d28f529a63748a689ec705747b1434982b20d223a1d49d0e85514e3169452a93b0ab400b549b810601f404380170059155611385548e03083c380451f877e147a115c3b104551f3626e87cc8397163c0e547d1875e1f42968c21125a11d261d78748864f0ed4193530b84fe4c2a9b9c42d26e54d369a68dcea07f36a481f5497a92e290aa4cccf31ee636eaa4bc9d3072624faa4ad3df14853df68eb8f7ca92726c44e389d11efe2732a48c9cb14520cf44f7548f826e07baa46c6f50ce9522e18b9417828e505aa44c3710615521e28e85a528421b7a835c43320d552160fd8910a907)) (q (ReplayFast.packedGroup 6 0x2faa10ecf0f028a1cbc3ad821d1a12087a787ccb318ca20b4656421f9e1e087c5ff803918c93c3e10e8cfd17fe319468c8f0f1a3d524e29b9032a25739cc9444e1f802a387a686d12b1a133b9c68685291a111c0604a8700a90f0c8c1b386dea84f1d4422b4c9199220c046f0542187660b429f0c02d0ea24f82315c5570c55505e68f8f731c15417e83b821e9d2b3a546fc40dd802e037482f53cb89d24f2a498c9311eea24f29dccc9d195e0ff45be472b8e66000a039c72b00e513c60a784f0a7531b0484148b3957e33ea457c8af1eea22ca3a6c74d1bc1327ea638408990332048268c9ea6ff00dc0208b76a6f7122c4ea5369a926272a26fc4df147219ec52152fd8e1e2a72952cb911f8e2efa535cc9d1ee63192402c5e110091dc6a54943b294e15147b98e0b1bfe35d43b88e0494d329a437386ed14d51d460808750a08f411c280523b889a3e7a694ce311c160ff45eb4ca5907214dc11290471a51196e1f1865a993706b4558474d8e9a310263ac2fb05fa32925f4c54d23d908ae0c5822a8b2b326c5f4859518e9484e71183fd179d46d61dd83c11c0945a62a29168a2bf18b4806437383de0dcca6e514f85a60ba2895cee70a6e14b470950cf99fa3f1c6ed50679486420c5234ff78932120c1f64efd82160312776c1fb0fa5137e5218a2d13ea28fc26f8a329cab1a1c8fb4e5387624bf2710c0bd0221182e2ef860a9bfb0b4c8ee91f69b1f394c0154d7d8da21b5c36c93be9adb166c9524d619ada0b52626cc4d246e347c17f8c649ab726c44df8341120934860df81b9214d33a6a8785ba979b2f347108dfd07f6384a1bac0ab06e9200e2d2837122be36e20a3c803028d2a1e54383fd16a133769098938992f541ca414c7d9dfa25e2592c04d0a8a3bb2333c66713012b760c784d88ccf290c1ca893e8c2f07f48da457ba4424a5a0a3c14704a115d689589d2883716dc31e43939d6a1ada1afc65d1ec1051e1c984910726160c0a3866718fa0e4c0a3841b0c2e18441568017030a3954a05804702b615ec2ba82a915ba2c941af4bdba6fe2722333cbdb0836199c0a385830c2618441c981851dee4a8c7c0940b02b6336422b8f3f28464dcca484bdb8726051c20d8bda9497029c5254bdb8c2e184c30881851caa502c0ad8f3f05522b769ad94268837199c0a385830c2e18441c982ad01c2069420d8bdb02d2061477b92a32816056c8a788a719b232346dd8cf3175e37046c6812d0a720fe456e441b97b60ab41c986110c26185c0a3866701c2160c0c28ef72546502c0ad914f19b2106c30181c305ba272220dc6170c22106a5edc2ad0cce03840e1830c8ccf134c1c98583028e199c5ed8c7d830a3bdc951940b02b6229c66c8dbb1b822ebc1fc897697b70e4c0a386110c26185c156801718fa11142bd8575164b061472a940b02b634845ae940e8ccf134c64b86130cce1114a82933917e5199e64b83930c22160c0a38617055a005c07a8667030a3bdc951914f0af615d459293b907412c962ba857b0c2e18441568017030a3bdc951914f164a2f6a333c1470c2e18441c99067030a4a8c3334c9789a6184c63e84451e7e051c1c9932f1dc60a6c1868047275131f6186843f0aea15ec30b86130c220ab400b84d119d12b1e7c082a48ccf056c20dd487055242b20a3c147083640fc4ac441b855a0e4c0ff814708360aa4309866701c23cfc15680e10c264cbc7ce8ac71e025244a114667828e199c20d4c2385ea32c460bc27318ed199e1c981ff2671106e1c981ff055a106c07086110b06184c61d80170c2e07642bd85750cce2c940a381df08fe505c9b4947f12ee229c98a8f0107e20074867441b855a005c308861703b215ec2ba8667164a051c1c981ff0b06134460b936928fe25dc453841b2629305e15680170c22185c0ec857b0aea199c5928393028e07fc0ef85830c262fcc07a90b3219e2f6e2ba861302d211fc1f884d1128a4c546be8c96964b2cb466e441ba2d63d8420d865c8ccf051c15485750af60e4c0ff81dd0b06185c30986110abe0ab400b85fd265e1da45ed80b301c203d482c90ad085a0fbc9e085890c8213443338977207e2c92333cc17262a472c91d949728c6275c33383951d8a459c63e9132982f28746b08a1697b7184c2228ac7187625e20a3c5750af60e4c0ff81df03b6076430b8611061a363c9bd8c2309a20ab400b8147182e1a545b482db0aea15ec30b86130c2217f423f940f16ba148ca108589061e3cfc4bc85a3263a087429b882d0eaa1d6c3ac8e41102e204431e85b90a0a356c7fb8bda98470ab400b8c23074d4fae79f8978a6f7363c18685750af60e4c0ff81df03b6076430b8611055a0384a7e82ad002e0e6c611d3c118461b4423f93909b1f0aa40ee81f10c261844129932f0ed24dec2228ac71b1e28929bdd35b20b12c968b38b2522654da6a408db2a5f746cc9c54e3981b2034471c418f831e1a4246fc58111bd22fe9bd88ec915b11bc666487f915a21fa45cd2fb12ed160645c88be87270944309839288b7006c08293190ed10e4e2c0951526d2116c26482a92a2e0e4c8d4888927d63cfa1c9d283098e0ea41c98db2aa2f18442ba857b08b6132423c86f9055a005c263830d06124fec1d382c928424f02a8ac4c508b54da622d82ad09920382445cb9f111609cc5c64fff9392) (q (ReplayFast.packedGroup 6 0x5c05885c10b8e4f4423d849508120f4c19c88950cee12542d584d3075248144b18f29189a2762167c3f50b060b6ca2a834708f602c420483d30c2a183c15486bf0a2e51245ae847b092a16ac1fa8017088612e42698047240a50541d393f7059e061c467857b0d721f1c27a8981277a235a3e3c7f50fe61f8439f89310f8e292451b9039123d1f1e33d897f2586235235fc3f50b060b6ca2a834708f61254058840907a6185430782a90e8633341ef86770af716ac22184b909a61afc4c088d71482290c51c857b127d1afe90286bf07023ca44e046bf9382481416d8e7d0fea1f8478789308163124c058858308120aa424a847b091a1f8ca2483d30b560ce444a87c70702449c9ee88af14be1afc05f8a6b97fe315c1808bea94bf275c4638869136122be4ac88f5130a2d7c4c347c78fc61dc413a80b301c221c425e83f3166a4bbc0738c4d0f8d2256a4a8919148228cc9108d088f8f275c4e988c724421c8a3b8cc4d12b11a6e61c8bf88163160c3f1861b068e11ec33083f505b651544158409091a0d441e980b10166514443883f325de039c893830b05621a6c1f0c3e114811a6e34d874983fa4eea34dc4ef0fea1fdc2eb8113115e236a27ec98112d623d444a8984816318543f1861b068e160c23d866107ea0b6ca2a91730baa20ac1548409289212341a8860f048616ac19c877101624ec47b884bd20225172058c3f505b6515413a80b087c324644fa93b31e3a4632058c30b28a610241f08d0d091a0b6c1fa801715c23a6c27e8a5f09b204040d281c5016207c42058b6914d6505c4c393c712f2433c8da894f117a25ac952869b01da1f1c21b8afb079e3c7c92b8cd70f4e01a43a4930095c334347688db90952049c53593c71e1e25e47358f2a8ee3186c3f183f3003600745708c1f06160b641ac82751a1a1dc44bc4c1fa8964ec42714963a3963bb24aed421183d255e4af895d129a258c7bf8956aa1b505410e544da89a341aa2ec6150c1e20ac76893769ee350c426c4add95ba0e9a635cf7106bd15562aa824082f327d448c81791465237663589d28d7f22c446d86bf11b93dc69b38f70a8233fb4a4644ad8a3612b2887c3b5282127c64f88a2e913f1b9444f46bf86821afa06ed08101b92ba60558ae8a0d709fc8354ad1862e2b42506ca0d221d3f560828fd48cb717d432d4a6989d629a284dc10721350a8e2d082a2a7bb22249ee539187664e42116c2ef04593d9e100945c87b307d47b343bd877a0f626cad4bb1b2912b628a84aca8231bc4a085365842a4d929b3c21926cd20de1de8836aa17125467f4d719ae23102a6fc2f32901532e8f786da919f233c9f04d719ae209c46814cff891a33fa27ec30b008e13f2467c3e1284d22be3f0878f115e40e48c688cea98f310c5808bfea477382c5808d1e9d7f092c91d4cff8092110c67f94cb009211eca63843d09a24a74a09830b068e082c16d83f5049a092c1578409076e396475f83f3026a138c16c836f1e1e09d449554cb861a33fa80bcaaf006a405aa63c4d3009130a69638c28a903376c5808cfc99ff123467f4935871e0e0c49a511fa23e07a48055463846e499a776d4811dda518aa57c2431ace0abaa53d1ef0dbd28361c1839114190b4e16a94df05a54cee2ce8f109e1f087c9e38f0f19fa2bec6ed4f0f835a29ac1ca8f0e99ff0124221843d294e0fd426884d3189a33fa776d4af290133fe2d582af049a090c125828d1cb23bb49e3933b19fe376a99dd33b0176518a8bfd17f1305529e157804907ea16ac21e84d31cb2481417994a72a1636eaa53d50913aa1f4c4e64049892a012266eccdd12f148ee12684089bbb39641574d918ea21da258fcb1f1bb933fe57d8bf9171632fc7d18cfe915b16747778f948093123402446db90061b7a15dd4cb1acd0126a96824b2a5a093402490652a1a54b41a388790ba60abc14e82a18812087635786a9115a47b2024cd0d2a1a0c2ca96834705b621e42e982af04860a341db8409298e1b4c15082bb043a03841058b69008e09d46c88979009252a4a1d9169294d087634a81a51f6e1b6c16c81bf024e2da413a821c85770aec91d80230be5531e6b38ac108f6531aa96c30d2a194bfe6e58dd11b8a36ec97f8c30aa57229c6d955298b3a3e548d994f71ddd435e03390d6984309443b1c237055d09d613a8c210ec5517e4e3945f12b130e657d8c38aa4f02ec4ae48b5817e22d25fbcc2b15f62fdaa86cc4d12b254841fa80e1278e541c4e542a3854646ca150c2a1055d4c666b6950d263154961a592a28f8f1f1c3fb84f51301548e11b916aaa4313542e94c2184f609bc610427597fe335c13a8cfc9ddb23cc4b389651dda257a8c1c245048e460a92bcbff1a3200f492b551f8cca38faa75ccc30056343a9bdc9b126f6274a6bec6cb1af931ae0fe88c685e753ac63582f305ee33f2a75cc6b29d633ca8dbc1fd236d53c6a788cecaa3b199467f53c3a7860df264cc2f505e20bdc64c551b9e6a27529fad3f51c0d54660ac8f5b8cba3d6aa8bc24722d554562bc823d04a1543e204908704a1541609a82d0a98f3afc78482a483db07b436e8768a92f3134a4b419387be17d422840b1832602c2a4bccfd176a37c4a498d3ea1731da422985f507e13efe7df87689a13191c0a890b908d5087e10f8039007e2ffa10fcc650076) (ReplayFast.packedGroup 6 0x1bcc78386b6809f2ff4447804f1e3d07ee04289d3120e26c40fd848a934735a45fe8b751346223a52dcc63162e320c65b89a38a86013c0388c391dd525d64ba84f51fd63eca4ced07f130125d64a9899d13463dfc4ba4929935629742d98a5a924b02141568929010a0ab449249b3a7c626cc9c54a3f930628164bd881d12f926ce9cc91ef273e09a249dc937172e285a49ac97b12760e245024923819a3aec0af921487db11e41f64385926a0e14a2f4921a2aa28fa0dac2ad124206d40f989e1136600844ef4921810a0ab44918f3312413cf69c193e49e572d74a7c86de9e3b41e44c34f0f9826151462c4f058a8a08d2781c59f268115b6890856c9dff09fc6ab4e939d8e477c93b4e7b90f22b049ba4bb9855a042c4c688b9177234026f9d0bd07e1379e793902d07e5378e64589c89b5f4964683466b809a2eb2257ceff0cd5079e05684af03cd367e8358e2297732ee46f9926d1bcd362e20182509a1342b49b8851d1ac132e6156930f054e42b23bbc7771b5e349c1758cb899a7258c1748cd299b30854031802c99a73c0ca2f4c2f9c362f5468e926d1c5d2c166c382731a3d28d667e8ded176a49b46f14861862e4f0a099cd9f1a9638342a28132895f12bc2144379815604d41b793a2840b02ac1b78b0529b904e609a8cd2810b021424b84950272081406680d3055a0de48038fe686f304e410280b3045204640be8558840b218409c8047040a11fc15684950922125c996931306f2093495084d31fce3bdc7c08a83281633640aa84d5146a0e6416c940e946b0ab437d930f280a4cb42af810b29ee0e8c6848a35015e0dac8078525226230bc2ba951b292216dc4ec4c2f985e272a684c959280225da51acc191d262f6a430c205146a05f424a8139097a081423f92f3024a29fc07c84d309aa2ef42128fd11d4e283a1bcc24d254504e64308139023e0de2645d16f126d06860d084d898e714bc2de8e7b1ce51a9e574897686f30de463986a7061931ce1a88378909f09445a28bbc86f304e40598229092e125423f86a7062e0814156837928063e0477b91e919b20a9c639884f17b653dc1bd89f71b162722639d1e9016608a415682a7262a213ca7b837b14ae517a574c38f126d0de610281390d4e11fc24a817d06f226a662689c886f302cc1148ff1049a046415392b124961ce44b183792a0a26a4a2f4379833231341bc8ae9132f515c4ac43798d0e0de487a8fd90a2a3c72353c0851916265c6398f0502aa3bdc09c82ad0d4e500c2e9887928f9265e09c811f055a322c24a84971e0a055c09c8f0f09220814a058ef708fe3364153884f200e500c0aa82db07020c24a3e8d09132e263473cd4451a39265e156913322ce450c4cb8273130e25e44958e7913053c3e09c811f18e7322c09c82051f023c1477b8157092a125c1d083b3055a0a9c42794f718e642b428a930f00b60942569c03715a5322e09c81190272047c645813901460284059835118e6026455c4c8b88fe0d441d083b30272125455c83a1034247cc1268f2b002203547878c8b217251bc1f84f0f87da3c3a795c3a909a2038a669d4f723ba257252bccd314ad3b269fd83a88273021409c4e93911e306c1fc8bfc994b0be431a41398272410a172c2e52686534209cc08502710e164b9838512550bb61768ca4973f2d141528d6724191c2629a870894ff2ccc75c93ca8d9f0a9c997413986a204e418b8219042e2ccc639413986a204e2274c69d173d04e61a58e9302fa125423f8205049a0a9c59981391fa21ad475c82ad10f213a4a9482751d9104e602382ad02721b3c1d986d507421adc4b18a7f131a2c8209cc4e903de3b247d08c3b1e7e3e7409c4f1f98362dd4993888e9e3b0fac787d19b1ddb2ef44e44935926a517a764c97712d6253c4bd91af12f93a4e126817d092a11fc764820502d246c474983ed177a13444b183a9292d3a4e1028047003a49da729c47f16c11a9e10b8219062e1a9c6394d6996ea223c1fd8bfc909f145c2878587109d336666c8d2b968a0942684c3632742468a61cc52d0a52149c6934b9ba33627225bacb7525d62e6c5ba4c1fa7e250c494a4b938bc23cca4cccd1b1c5e09cc6c1499597ae2e441808b7c93272f7c5bf8301172526264ca899b1312266440e8992981f07bc09a8ae8980f1cdc3f08f5f211240e252fca5f03f2235a600c1e902721d425c2c92f204627425afc55707e52b8613b8cd694bf1d2448c49f3a6e63cfa4bfc4f50fe21f9c4bf89871d2624aa48bcf3d1301103e27a87f50fe61f8439f8931218227cc51e840f122d28ee1398d6891ab2e145dc48cf83f2394a457cc1b079e2bec3d68c0124a6301a44acc71086a2f8a2c1c0e1037e4aea058c24b092602c42c186b52a15160e0588583092a1afc67f47c79ab2330c1808c6e8d7f47fc2e946b9981e09c469545838b060d4405883530d6a33fa2c1c48d01620d4c1a88cff01624a741a98347282611ec33086fb0702174c1a885ab087a12e426993b1240a0e9c1d993ed0a7610241e982af1cb20fcc271836d0dbe176480e90670b061b948418e4f1459160e2bd867b147515ee4a08a47269e28fa058c0b10b8a16fc2c184090c2a183c1fa8017092615ec7bc83b50cba47b22bdc2db068e515435a950c8163124c24680b0859f0e8c8a740b1859e185430785831ef2)))) (q (q (ReplayFast.packedGroup 6 0x25dc15fca17004226da0afc2090de6046409a413380520c0c099815f01ae072210cd29d210a21820afc133055a057c1fa8085057e4814216802906060d4c1a382db067211ec75f83d32902199c94384f50fea1f844988219117e0e5451b8c071491086690288f512fa301c4c2415f857e0a9c121813300520c0c1a9834705b6057c0d0821911721ce427e828584f6465210cc5ab010a4814216810b24963434867821904a61ae41428afb06db34f49248bb08433533c1b6886d0e522e2a0afc085094210b4181821905b6046409080cf01aa057c60783ed117211dea2b84fc87db492ca4042bf898a04ca0e4c2010391061e5248395128504ce014830306a60a9c1218133030e08040e481190432080409a9477057e01842ac42bf81a608040428923081212820c3c02906060a9c15685d306a6090c09981870341067e997819e83430d4c61d8a2e830f00a4153834706a6090c0998119024247a415685d306060b6c042810b030e0fd423d8d0d25564ac460781a1057e251446a887d009a492445942bf86a628ba0c3c029054e0d1c1a982430266046409082bf01660c0c04284a108e24ac4607818707da22e449d43ed86a6515c51742bf855a174c18182db177a10245dc41c996660712099c4c9060604cc15f81c885db0bb462942bfa30e2b9407d82be839312348c382ad0ba60b6c5dc847918760ab451f898482670464099848d05b60c0c23b83d323d20ce404282ad11720fb40e48fd928ae23d44c189850dd215945db847912f911de20482ad0ba62ef45dc4133855a174c18182db02650afe24683ec84570fbc24083f28267042c67e8d3f176a37bc9259230809f1ac435585c3277d00a601484d1009d00a602784d3068e0d4c18582a7009e00a412184c51a1a0e0416d8085240a12e415f83f51d7e11ec1e984770af613c40998253265e11142d582850eea1f847ba89f920722422099c381010a48142bd83f5074e2ccc21682db02160dfca4f86770456102c21e81331e3e223c0268f648457021490282ad088a21dc2d5867f1e5229044dd8919127e28e451689ff2432191c11544f187020214902857b09e2094c99784450b560a143ba87790fc21fe49d98e7d146d13c61c08085240a15ec1fa83a706b23434599842d05b6042c1bf949f0cee13c422288770b5619fc7948a328af725ac4be8f750fbe1fc426fc9811cfa261a23bc3a706b22da4216810b1602088c2bd87550f0648ec8508e0486db137c1b642bf86160e9c1ac8085240a34345b4842d07020b6c085944708ce19044bb82bf0d7211dc129932f0d1a0a1223bc10b05b610b45b48d0d06160e9c1ac84670c820afc4bb847709e3102c21e813318363c7c44787870dfe013465d4477808e2ccc91f830b27f20e9c1bf86d108ee3a4c0ee842d088a16ac27846b98ef21fe450d91a1142d0afe58082230eaa1e0c3eb8c811b3615ec82682bf1c1d15ee6999249174d13c6185838112ee0e9c6868b33247e0b6c085837f293e1b4433b876908ee0f4ca6384df055a15ec2788d1a8c833434694873914ea088c3aa87830fae32046cd82bf1b31137e58086b920da49245ce4133810a4814156810b02660db45fd8b6b22962fc21b6cb010d7249245b742ed9a36367c7174179a7c6309436f413393024a1c4bf4029809e10fc01440e58aa60392014c34706a60a9c121804f1a1a0c2c06b83a701aa033c0908119016610b41c082db06720214156810b088612e4262853d0df604cc1fa8ebf08f60f4c4d98029256205e45fe8afb229a2e520bcc2ad0702061c17686410cfe3f54455943e80530f4c1fa8085240a0ab408581e1185e4fdc1bf802929c619dc1b6867f0c822ff479484df229605e233fc085138119062d9892086db26044bd82ed250e45542ef90de826734341d38359024204640598381010a0ab408584a108ce0db4958938b030e0bb40998a19143a16cc5fe8afb0f0d04ce813873914ea380c13981331c210db60af8471177a2232176c981250e245a027cd0d054e0c2c16d8085009e1a5435a839f073606c49da86ad0a7a19041b68b69098e12ec33f92ed1f6a3cf41fa88af12f2168c98e8afb05da20b4706892d188919fe1a982ad12ea3cfc9b98a25144e24e450f8a231372280c33f83b10f990db635681b1276a0e6c1cf86b30d6a0d4c1a38085241247a482c84c709760db4976889910ed0db61a98ebd0b524efc1b684a0913311bc666851d1d450db65af8ebe809f0a9c1858353068e0b6c15685d306da011c0278add0402307c79f8898809f011c1048c1f0992461c1048b33247e0ab42e9810b131a11e42468a7f009e262260fcb33247e085c9fc9276931b3a9c9b98c1e86db0ab42e980850216070c8f4861f074e2b7427b8479091a059c958836d1be62632631cd1f1c6609fc62b4bcf979e10cc5ff8b7124623042617c06102cd2ff66a58d0b24922f12523c5b5148d2f3e6a88d1724622f3a4c6cbbd131a30ba51ec023058e1f524bac085240a0ab44c28979243225d2517c34709f907ee15689d513ce07ea278c085240a0ab427892190aca285c4db8a110bc24782278ca2f137e29044fc891d147a250c07b83b10dda13c24cec2ad1133253c4bc89830bc2261c2d8899c8f4722644c043ff8aca42ec3d183fe94bb0c8452e4b179e4e059452ec20503dd13f604284fc8de7) (ReplayFast.packedGroup 6 0x476a4bfd399149525f6365832312b91d1e50e8a150e8e24da4bac8711a4203824b8c5991bb125a6011801304c2499a4abc43523f524ee7aa8b4482830bd40a047e59d9e05c43f2493185f22a52496c03b05ee217c2838f50924714dc01a8ac48fcb396c03a4469a6aa0cc2048c7e503ae024423449219cfe110c35a8fd0922f046c90b49098a4e15ac7c48e8091df02b49f948d592aa256c4b4896511763e4447948b38de218621c9c3170dde15dc2be8392915f044c1dc8a5e915731d409c457b809a15ea454c53320dd226646989b91452289c37f891090fb11bca35487ba51a0d5a436c03b20fa17ca42fc53705ee41dc11147cda0f634aa3e3c9db017e23223bcc24d0ef11e8e1e0921c8577091415d47878dea4ddc30c4779848e051a3bac08102051d06373874110bd1dc63fb81d31e851d060e98ffa8e5319d430c864f0ca21d0a37fc0ed0bc215c21eac0ef1d0a0f5438f46f39d7200a2071cafb1bc214dc07146b98d7233ba370c27f19e51ae6a128c2a8d6f3fcca53469197ca2fbc1398be08d1b5214512468b8a6e417a012ce41004919fe8b592a88ccf413c695464188a2115c0f493188c3f1b7c19191f68be700ec66f457b806a424a27ed1b30ed113c61779100890711c46174477993a469c702444991521d048c64073806601ca207c06d11e90f8640d897086db454c2db8a4686cb10c46a541fb9a823e8c6ef41c988e212820dacbbb1bc20ff46fa41798aca26120bbc69d1059052e50489350fa61e4a08bcba91b4e0ff46cc40fb97ce4b5c5fc4029849a00a205bc6c320b900be37788ef1caa4d8a010c9cb00422562014c02f016e0724153802901f6045c2d58085240a31340fd411798761dc207dc4c701f502de05b84d101f502de014802f04860a9c07d84c7016e0fd40a58b69010a042c3e38995026629ac0268545259e045c38b830f101a0d5c3318e3f16da347a0a5c6b5247e05e44e58085240a0fd4156810b26f62f3c9978f3f12b102de07d86b5016d04ce6578e310602346a05bc133005200bc15380fb098e2ccc91f8085055a02dc9798bc9073a1acc35693ab233637f41a691ac816f0e041218b6906720214156919b0f8e26547ce820f009a3cfc4bc88f51256260c09d8beb0f4632c46328177165e02dc0a5887b211504ce07d86b5005200bc15380fb098e48fc099817984024bcc1ce84c321c23cfc4ab4133854e06d207dc0fb005200bc0bc8c4d085a07244b18243021604cc1fa8d0d01c60d945808cbf009a2e2a0fdc2ad26f504ce0e48963026505e6017802901f6313415685d31876256207dc02f054e090c01483a909a60db491f927501fa03ec5b482ad0ba607ec0bc82ad0ba60e8c8cd899d06c63cfa0bcc66301fa03ec0ee923f02161bdc24c866f1fee05e47818bbd1346519a0fdc1fb09323fdc77641fb83f625621b6c3a909a60e8c91f808506ae4f6479b927501fa03ec0ee82ad0ba6011c93b82cb0892379c9b98409177a466c4ed41178f8e26540268116857f355c5ea92491a3900be01784d5005e080401482a702320afc1b6834d07c20ba4207819520b20fb424989c8881f080408c83e105d234241bd83ed1ef227221f6d24b28ae51fa1f0d5051ac206543458d0906f90db618b8119019a034c04283571c76156215fc1c3005d04ce92589c8805f00bc0998029054e134415f4365a496038c88c8b0117150afe2638c4d036b021490282ad0343272c4ac89d30043275401089b08273324467d40e386da33ea017c13300520ce4156838103420d3437783a1054e0464090802f06ca04d409c92b112ba038c06780d51fb6138c21f921a81c717640a480b3010a47a49558483090e11c45de8a0f12ee06d449b402f823213441d086872706475496080a10d2219bc37782ad23d2038ca5a802f057e47f490d8f7923d211f46f942bf8dde198c085849308fa37cc85c8a5b1ed106860998029010a090c153811902420e841ab94d3010a0d5c79384c70942134479383a1070202cc8f480e3002610240d086912336275c5c289d281c744d4071415f81463f62071c0e301464b02099c2bf005204cc626815e857f00a40998c4d12c60ab42e9895913aa279c6f742a18886174a0d0d4652159057e216896307d904ce1d480298266135409984d1005204cc0af81a103620d4c1a382ad10f20a8416d834706a600a418181330362057c12181a1098e0ab45608879247e087425d921525da2ef45b184fd09e2283c9e3827b2875068618184c70341057e09984d1026606c40148347055a0f840af82bf054e40148f4861f10f22b042f98b3510ee15ea15fc085081e4814014813307c2057c0d8830306a60d1c15691e90c3e21e45608f0705b20a9c802837d169235b443b83ef09fa2ef415f8a0e82bf0c0c1a9834702be187c23b82a7023204841fa808505b611ec2048c2f181e13f4a178e7915f62b8223bc303068e057c042920506a60ab425082a70232048423b8a0f09fa0afe15f8a1888ef0c0c1a98347177a11c4607847687c304cc0d8802906060d1c16d82ad07c247a430f887915823c1c16c82a7200a0df45a48d6d10ee13c42bdd3d7081113c608583ef1469103e263813287c304cc014830305620d1c0af861f1e0e1adc3708085240a02cc1a98347055a12ec92582a7124213c423d8ebf07a6103c1f044f1941e)) (q (ReplayFast.packedGroup 6 0x16748328269115a008c239897f0412419435a808509a200844d984a105aa5294337830c88e741942ce82690156008c35a88ad09a226cc16a94a5061a11cc48b80288f0f13543c348918b3a3c44923478789a6174a31ac59d20ca4bea30fcb71174209c45c843ed87460fb227ecb051c65114601a803f16f9103e20788bc87c7286c3758a1683db07f47c288ae8327064c2fa84510aae07b428a850b07c647b42e743e387c617d4228854f0a361454285824b2821064e1f185f508a20f9c43b819309fa125c91444fd87c6125c0c9850b0bea21dc228876903ba092c2228ea70ab6153c28a81e90a3644441f1806701ce155c0f685171c3e123c99a878709fa4d6497a84d889fb13f48088ff489fb0b5452b89e287c7092c72c84fd0bea1da408088770a2a142c44883e3088a134c7fc459584e631e21f1c5f51cb221dc157850b0a2a17d472c8769020213f444885c90c2a110c28585150a3617d472c845103da064c2a783e707c61da4080861f09fa156c0f4911103c62244250808109a612e40168c01299a0b1c31a859491233a1c44888a78ba202642ea48919d4e4faa41ccac519e51f461808e128e1f1be490f461f8bea11442ab854f03da142c30f86f90c3213149bb463592c60ea493d8d711b660bcc31a461f8bea21dc6ee4601892248a22cac963075254aa27ec5f50a2a4cbc27e4505808a047c96e44e5868e0c22256c04d006e14c484783fd0a8a1e9c99f9119038e3b84720860103f22adc54e447787f22cc422dc70f108511262e9887915162ab40704429808a4b6a1f5c53b2402161c5f482b4837706a404c8613055a005c154824b08521f8c1f58bbd228a11249258921038206ec82d83a3298a011c9ed84e50ea211f423f8c0105960d5a224c739070231344ac945704f640148ca43eb8132184c1f5442989a60fae9ca83c992c6492a0d4c0990c260fac216844309a6090c12581a905b617f445c842915f6330c77383c91a3510a616d9481074e0c0c1ac8d0d16d210a41118d0688531d543ab87830f820fa42b593090a0a34cc87f8c6c87d3367470984f1194106a61f584c506a20ab4269820b240a12e42e0843d088610b41a983470c260b6c04c860f0c2a092c5de8739094211c4237883914ea011c6868d2916522cac111882b0eaa1d7472487830e6210a41f48ed3095a0d640f780e71e2216542788d990606515c925896b130a23d40d487d08853171c15680170e864f041d3941487d70d4c1a3861306a202642d582a90c1e092c3f18429096613242248bbd08f20fc422d83ea88930ab445c88df1436243c91a874688530ab430f82db085212f41568add055a465464b8c7c88530ab430f86150c1e0b6c26c81a508521ce45de9195094211bc6868477150e29d4218882b26ee484c7688ad50732112230fce7f200a038426484498852515c45e898511ea25ac18582b1089110a64bb8a0f143626dc4688869142d026635a8099061a183c35a809915a2135426386a9085217142df86f10b92184c156801706a2092c25093bf165208a454388de813312ec35a842914fe17142df85c90d2a184c156809911220aa4565861f1dbe0bcc34dc27512b1187e7cf82f325fe275c4539159292202fc8cc409989aa1aa435a842914fe17142df86f10b92184c15680170552183c12593d11a1a2c7c7ca869b0c3e257404c812711be1ce49258ae715611a6e34d8cd324951a6e46f89f71b6e1a6a58fc3b31dde4004a27836f27092b8639c8d2928ae492c17e895895bb237c9e34acb8b8a0ab400b85bf0cba0ed42e486130c1e20ac887941b0d0a15740a39111167e437488581e9222d224615680171fda2242562c26d1b7510a653f82ad01620aa43078ac5028e2b2c04486b5055a02c424985c50b7e1bc42e48695055a005c35484d509764f446e48db315ba257401182f308524bfa56ec2dd1dde517a565c2ad01624902562c60f05520ab40588613048a506ca874a7f8b920ab48914a5b89661282523ce7526ce45aa51bcb451ace46045cf49e193c223244ee8fc513bd28d68ce8b45066128be1fe8bd0944705841974a0d8dea3c32485c90b11e9189e3d387b10f52390438b86269413093c3bc89ea940750cc4f549ff8986133c51c435f847a0d7a0a2c041028a3b5474149c78a764a744f385868dbb1b7436686d70c1a501a4aac95b12be22ec4aa896723762582229ca0d13b21a54a3f838b138d0a8e22882a308a527e614c825093cf19c433694068bf70a742fd493583c207949c5466b8cd634da475cb1f1b611e4e6d98ded0cca37c20b9cd6329e1038e6618ce51a1e2e4468f8acb02e50086010824701c5008615684d5098e021435a8793240a038c26884bb010e11ec92082f313a625644758c9f004123ae35a8ad5166a09d23c9c0e3044e015c043802881c7134404382ad13ce038c2ce94050811038e4f3808708121ad40718ee509a2078c15685ab0a764424126830d09aa131c0429205055a1166179937a81c723ac4f382ad13661ad418b8fbb09a23a7c22c855f09aa131c2d58085049a48143c9808702160fd417980e319f923ae4f388ea8f271e4c504876f1269279e4ed80871b15276e04389c1805201dc75c49b3a826134443c499d933a09fc13e8c0c93470c5c7eb8b2c933b350413d8c12932b40fc4f2498d92d2098416086d70da6) (q (ReplayFast.packedGroup 6 0x160e02b858295d7015c9e94ae780ae532a56ec0572631087602b821c8db7015c36d455980ae1562401c05710052b6602b8ccc95af015ca6e4ad180ae52d209ac05702692b3602b94c49597015c9f6462d80ae18b2561c0572985167e02b859e9573015ca5b4ab780ae4e1a558c057190d2aae02b93be954f015c9c54a9b80ae4b1254ac05725012a4602b946c951f015c9da4a8780ae4f6a53fc05726a529ee02b92c894f3015c9ff4a7780ae4e1232bc0570cad29ce02b938294b3015c9bb4a5380ae4ac2271c05709c520ae02b882a9413015c8fb4a0380ae429a4f8c05722e527ae02b8e5e93d3015c55c496780ae43824b0c0571b71139e02b84e692bf015c807494580ae3fc247fc0571f5d016e02b805a914b015c722481380ae3b5a406c05716b9014e02b80528dbf015c36f41ef80ae07ba402c9010aca23fa3ffc9d712b6259c4af881d12c11dd60fc8f8e8e130214157434f848e0d3a36cc1dd23611a9e4a28f1d125513a65e684e9114918d6368902e816f2d9c2b280b68bff14b48b445e99452234c73289ee8b7b015c0ff92b48b170b0c3ba456da9923efa2a0c1ff1af1129e17f84350d3a2ac21cbc2fb007e0e5a207c02901c10f661fa918e8547402499782a2876f09cc4f443b587f229621d9ca47210d0ade35389c8845301ec0c24221810e48fa0f5cfbb248907961d8880483bf103c4bb41c593e2244a0d0c1a1246a23b203bc07b010200b202bc3d900ae092c11481e5038a01dc5948a7914ee077c1d78a8e83bf07ac0ef83b70c6a29ec5488271150e293202bcb0d00ae1514594852b038a07ac0ef83b7056e021411483b30c6a27ac2fe8acd15d608843ab87c10ad219945ac43b380ee0adc0428a02856f01dc0e28b2903d6077c1db82b70452129c31a8acd007a0b6c02b85450a560ecc1da86d90ff61d5c3e08aeb012609c43c88663266a15a41d385fd034a3bf44f544a7959a2ca415b82db0452332c53a43c18a563f7215bc077076a52ec6e441e5845201dc15b8057009a2ca401b8067044e0ed45a883fd03ca042c042854100e2198c38b87b104a20d5c16d8e9115563c8456c41e5965201dc15b8b5113d6015c1fe8545006e17f456283db0ad602fc406875f21de2b320e2c4a70b5608a41e081df03ca02cc0e28b1b193624aa1e0c0b307822b322a0c04d006e14ac2a283fd0ad9129e2538229016615041e08ad68a830a0413f8ac2894f08a458d8b5507660edc25385890b1e099c57544a7965200f41ec84a710261d7c5778acc894f2ca41ec852b086a0ecc2de85bb0d2a17f4a0f89eb021602cc1d983b7159a11145c18a7315d50f6603b8b50878b20441e243c184f62a6c59043af84fe14e40218cdf0eba1ebc42c4077849e01dc75c8a0886c3481473b427784ee483a116c24d0496492c1a9822c86371344507422d87b227220ebc3c1025e129a0a2c535154d012e297862300661c2479091e70d321a5c3d3804b0f51023e02083bb0c4604b421a8a7f10b22a540a286990d2e1e9c3d681f3034e1e0c40b90f909e241140a78f970c921e6c3cf87990f1e075c40a831b011e162c116429180821c22078cda707fa2ea2025ca531e2607cc3c184f1031243e4311812d042601041dd80f106c2163c3ff804b156e15046f5404b8096025c37e40f18c920ebc0a7812d042601041dd879b0f3e1e643c7883503ae205477d917101e215042ff858b052217a2426c1892082213471b884b2602012c0eb4ac587fa4cfa55bd32b107645c20d6cc43035a376a558ca7f0a0e31ca384c70911392ab68e092b10b052a763118a3b8a5628ea53fc52f0c7a3c5442c4a5f95aa4bdc7714a3b8c7a3c5442b427784ee09f451d427799a209dc67d4a55a86e3472518ccb1182e3192228c45118ca00cc5c849e3869a51ec9c149358cc6140242dc81710b5109e0548751084d209e829800900dd1f76711842f1c0d106e180852f0c4239b43ee87d70ebe209c20d882e924b10b44928085055a404a2fdc1e3126916862d085fa878b14c41e246d59f3254621b9c6d506e5200e36488029367021ca58497d8dae25f23bcc24f0ef125fe3a48a5e80530ab401448bf89d6481404291b6915b14c467448918766513a316c2011d750dce316837290071b4c401488d917e23d241ecd8f20e11f9e1c18f6a87b312ec50a84d5126e062c2688a0f0fce2864156809911a20aa405e89b701da0f641c0947319151f9e2638a1709aa24dc37687e71122228424b89ed20a2243a3f3c4d5126e134450784c7142e1f9c79989768fcf131c50b86ed09aa24dc7a987f7103e157c45683b70afa22342bb8eb50fe21f9c25d8a150dde1b042ec85df107a11f436f8a110816193c51848ad9d4a26da448ca17069a0d541a989ed121e41444e447878ee23e2a379c9870c662612239c57f1e990cae37486e514a906860f981f5116100a6153859d005246cc7ca929d0ba6432c802878704a60684572889103e21bcc128935b110a089c17989d5136227644e985e105261b947a484f48343167413480ab085a3e548328087122e092c8a2935b272a258c1798bcb290100a62ce86b508e60ed413488ad01560cac0148787010a1ad4802859d236611cc13488ad01560cac57292051f2a2d0c26882f303410cae1da8085049e021c48b824b02ca0cac99a88af898e1282239c6b5010a) (ReplayFast.packedGroup 6 0x92c4e043d582a207e403683d4916740441cc945a913b1de404c88b2909b0f4c72b4609a3d61822366c6cd0dae27c4a0248219cee289a40ac01b29f515567d68a730aaa0942209c3ef23e2058c20948018a6e01ba3f3c309073225823ecc2ad002e0e8c31a90e48f87258c8068452823b442c02292292272047402947bf8322280a06fc04501bd1d3e25c81a28cff19fc250474b917625944a6874583fa44fc99b474381463fe2394c2af24ce0204128470b88de2b62381ce2d1a3a373c6588e0902822f52363c29b04c91b162de8ef28d7b28043f38a148ceb4ee439c82fb249507b607681ec8c9f4bb45db4627851a1d944a541e5853a478a04ec09d03c9012e04e804a8c370274426408f813a023a048c09d0121160e04e88ce8a0b027476044e1813a3ee226ec09d1ca1136e04e8fbc89b302743a54461813a1d3a213c09d0e15106e04e881487db027440043c9809a1514313437ba54605640228582865b2b0429d92bd12e227aa0e0d1770751017e02f859b055a005c255832d080a528c0e0808901060ea41d3929b27620dfc163949b084e11ec59f41c18c1e017c20281c1097a0dea196c05f0b36183c25492cb157a101422b405f855a02c42cd85d528ea1f8c30d85ab0812051c031805f07920cb4415867709523b4456a8367091a0e0426c849507320fb4a72927112b10fb64bf95091e520b844ec432d828e11bc9d38661089e0cb45668ec887930aa4506405f855a166ca3a84090162051c30d80e1166a2a140de8a8b036e113c0f7805f095220aa1bdc64116c50b3ea4d907a821329c45d98a1d11a243b430b87f303a23f4a02ec60f0c261bd415682a9200a042402e8443101a038454582cf06a60d344ae42cf8cea4d6432a94c105a9042615486f5055a090c786872910e1017615490050c26183c37a82ad08361b449ac80b104960d4c16783c9021221c42e485c700ba27241748011055a005c1d19139037a138c578405d977a0fb402e86c7032a1182084c3c9059e184c20d9359069a0d541a9824b055a02c436882a9200a183c37a84db177a0fbc285851709ba172406883ed27d20424230837a89bb2ef453f939b132d136e30986f5055a136c545847d02ce25d226dc60f055a005c2e485c701b203440c8810913920ba4230c2ad002e0e8c0de8a9515e10f26309841b26b20d4c12582ad01c210b42e483a912c60f241749480859f0ab43078461059e53ca230c011020a4b743b442cf8c26106c9ac835304960ab4058860f002e0b3c06c93e1024e06945cd8d0d0e724ee49cd8e6a859f106c368860f0dea0b3c2858a58859f0ab4307861326b20d341a9824b01621b4415490050dea005c4b8850f0b8a4fa4167892106f50b3e16783ed1391106e30982ad1056193c32887430cde094474384930141104e2ac9080881f2644462806d1205037e06f80a1813e02845a143d1817e24aa04ecb2b16b602745ab8acf1696010c26e83d108362aca06ec11f01b90756332892c813b075404e8b5b15422d045958535081d075604e8b5b15422cac2098b53159e00f40ea875b0f5a3cec42b8b0f04962a220eac7d903a9104e2cd843d0c265012207c4310e8a104a0e6c535113a1c0c74c409d96b613840e6809d08823a7c5958b53159e010c08f8a8907fa4b645a5409d9682103c576809d0f7e1f645ad81d588c22d2a0e6c4e1081e02cc2d58505165607540e694f283ab174c2168aed1682027472687a722f62b3a0e6c6c509ba07340ea86bd09b6133c2618a671d62239a282c4e1166a11042e984c301c113865678b2b081e2bb41568b5b008613844718b41013a1f0c3af88210a09238e1568b35088212dc07044e1881e2bb415684db09c2230413785059cfe2c72270c0b3055207540e681130e3e1dec595861316a6185415685fd09b61384587824b01622a241fe8a1689c3010c5ad8b530a521b1426d833905ee19942d78a7d0a8a2cdc56f885300c63c344e1440fa00a0aa45ad85ab016600a420784e1014616745958f11156a14142208a89156650145678b53060244a2270c6c509c207340ea86bd09b623947588a62881f401401480b30b561b1427084dd039a075435e8be7081e110472c8be511c63ac45304be785524012207c40f099e174a5f2c029096e53ca549c03d0a622a4a477c0a911dd0dce368837306650f261d483c88c5b03f431692f2865b0cb4192814693c7278c6a34bcfa66a174a5e6c093012a36025e4cb4d15ad2eee32e882a97731f747174bb7a0120aba2d7c6650b5e3cea5d8c61307d516f60428017010201ec2de43899272132451241af83f202ec0c48389022205c40d74b0989c62c225d3c5b321052e7e2998f4b19bd2e7614f82ae97171e445c2d4ff244d2dbe348827904fe31725b5ccb518ce09fc5f64b5f8c26123c53c4b5d930a23d44c1881b12d52d6649581f511792d560c9907b26bd278e60884351aad015e02b89e2955b015c5564b5180ae49924f3c05713cd2d0e02b93f2967f015ca3049c780ae271a1f5c05707d523be02b88ee92eb015c4ba4a4b80ae292a43ec05710f9245e02b89168d6f015c35b404f80ae013a320c0570c8100be02b802e965b015c6f94a5d80ae2972594c05729a52c5e02b8b169643015c73d437980ae0de2102c05704092c7e02b8f3c9637015c7954b0d80ae5412582c057290d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c4c08a071486054c1a4849700ce290491084d3144a02fc2db90410e4204420a9c491070e0e7c5218399140e260423f8a330702021446b89f502a61934184818d856212f42698a39144a3a7405f85b70f361e7c0c6878f0f76094c12a831d081a26ec1138d6714590e1e248849f0e7a0e1c36289d2870f15d416d8d05032e127c0ff8f1b0922069426a84d307120e1c24b94950e9a378456e84351bed15d616d84910aea125c5204575892207fc78d89d30cc61354a4a83871881142656b80bf0b6e1b8c34a83a9092207fc9ef8509108e212c41a87250222019ca92857513ea19243344ad789222602562c331058a52f2548c5451f0d074607381d11cde0a924b2cb4d161912b621a84ac914f049c70f816920a521f619a879083db238c9be92272a0207b215eccc31a36339415e8d1e8dab199468f46c987ea2a42171c2e30da910ce21989648d8b0d4436243b78a660eda31ac6c90c691b660f486d88453507478e415782ae08a240ac0371589167e368887c83cf167c0f346cd8026229a11fc51b047d184600888148c1b183436645fb83b217ea2d0c6110b410de60f18378840b078c1024ad1880a394a567cb210ba52ab636b8b1e946b0b0451a40a981522cfa43ec6cb10f9013e2e5804e86f307641bc420583b20812550c2c1065d1a9635282f2950b0ea41d38367061129c684f8ece94ab41ec5a281469197549c46548bb916a0d7c06188ba93a324a44cd49ad9e6240aa4d0c39503ee16cc5d386c1269d267e49094569323409c1388738931f28945148911143e540c4dc48c5a0423032453c0230146499a383cd6b14a91c1629b85331c651bf690189d28ca3323417d8db48bdb0be417b8c6884cf167487a82668057351c0158df88ae71bdc9b7423f8a16145411f8c3487c323144818991135a0f844d744a5918e27544e889d9094a274a0b3c6510ae617b2082c105089e064c1f84015802a00441a8834702cd12ae22084870a76142c54283f5177a4b848a2844d158603848f482ad07b2174c2378ab6890f166c45340ada06e02b40f743f389562b4455e939903dd0f2e1f7848707e5031e1dd80390e0a1c1c37e87190e5e1e9c063813f00da0f2a4aac10b179a031a298c3fd006e14c43b38e410f5e201c1e685b52611012e177804a92971c443d392cf017e0f32493c0fd21a601fc12293231efa107485c490193060ab445e48ff8ce21a3c336942891871ba44c148bf93422404461898f07aa267a450c79313ad217e2a18fa68e9735fc3b546d58f063904188902500123c12317c74b13ad171682390c88b7f0bdc332917c8b2f153c550458b8cca07322a0d2fd10ad1486230877d05290f9e29085130ba1007e008801f003a47a493b43d18086365a1bdc62f1b210d7e05e83d0869f02641f381eb062e1ad4357834f1ae6249a1a7c459055e0f9c0f584d529e60c5c35a86af0d2a0d3c3319245266a49041798fff043e0d7c4fc8e1f0ca625746d68e8d1b46188c42f435f855e28dc13a864f12a90d3e0f586b5124d0c5e35a83170d520d3c2e285bf17750d3e920834f08b21ad41af8cff03d6135426885ab11124894916837b00ce0bcc4eb89d5125e15943028ea91c410dee1a784590d6a0d7c67f84d107d630821afc4d10d5e1aa445086cd1f590d3e35a831706be29c41bd834f11410dee2a084d108b22bcc1bd86d50b2e0abc3b182a50b162b1a1bdc4d10a8223fc35a84590d5e2bcc2e891cf055e1d8c2f1894b1ace07741bd82f304ea1ffa2a0c8ff09a22ec40ac86b508b207ac18b850f0b8a1d8c1578f611e02094436b9355010201ec556830d05e615044eb82d7005a0b2ca2f92c7179622fa16bc02312d20b5a53fc53b0b0d23fe1af84d108b21ad418b88ff009229c6307910e91ff16144504459854e021415684d50d6a16ac2639205061a11620f5c4d101321ad40f58493004201220f5c1eb0d6a0c3417989c8917f012446f48b5927222d44954813917e29c449f43e789a21abc35488130a76161c4f5860d239d07ae35786a907ea07ac1f3853b14fd0f9e26883e68caf0fd48d5910324990f9e1f38ac107ea1ad434a91ab249a41ec23382f31ba236ec6e58cf327de0f1c41643e787ea1ad418b86af0d5217142df88ff0bde2aac8d5924d0cae0f9c83d48ff87ea20ac6be88ff235507ae1fa8acf09a21aa435a831713d607ac3068878959f4cd49268653235519e686389588c874ae47e74631a3360c244eb43ed8c8619e431886e307da43da559d16513c92a862019144952b010c9bf4a9185b627923f7c7ef28f21094667934b03dd2a2e28a850d0b0d2a264f58a7f9026161a44cc899141d1a465b7869118d209c463d40cd819a38ec5614a678ce61bea168c2d122be0b52531c9c101c105de6588c4d19663194649817719592986186830b026a0c8416c4a5984e62c52523c8e30f2248bc8348b9326f9061e0c389849447174c35a80488b0f1de42c34a0d8ef20aba501c03517a91a3e34789ea938703b408a8f311f6126fe7c18d2e936b2fac64e8435196125d62228ea712712596299827f10d91b1e08f80de86bf021400b850b0a2a0d7a352c36329c905761b190c3014640a428e86c705ae2eac56b801502ba294c352494d84ea00a461d494ba2d608f4523492d83f223d2473c23b14452396548815d28ed238e4da89be919f) (ReplayFast.packedGroup 6 0x10ac3319289216a0bd43aa83d11c822cc470b874b1b5910ae94490b505ea1d544eb8e41084638642b289d488472cc46aa83f71a8d0c96162939c84b709245de825b2512060c8d58e8d05ea0b1414680a929422e8c3aa8e49107e125c4c183f5064a22f44bd8f450f961fc47928981090a03bc2ef83f5140a1f3a192d11d046e548c36b87ff05861ca212dc0a907ea225c8d5825b064a548c1248a3f117d092674682c504910c96746889723560b14192425b86724a2412d8655248a447a12dce8d081a198c1fa80a9177a387c146803f048a096c37b83391d1a198c14682c5174634341e882230eaa39247208b311c32312c874827104ae08c41ac8311248a25846d1425b977a0914746840d058a02a44bf8ba31a1a0f4411187550eae392472087c11662386462590e904e2211404985691302096c2ed9082884351047f243d19aaa351c53e8d4e87233b6470242c5a5120fd40548bbd0142011406d80df085a069412591ab1d1a343401f82c5216a1d7439887af1b5a44ac1bace711c090b160548bbd07ea0b1417a8bcb2356060c08e4335a1d216ba162c2fb1d190a7e98f87a1207a3282054cbbd023e092c16283750152111414f84b908550bb6442830c853f042c5de811f072202a61ba8bbd04960b14054943d023e0a7c33191ab1d1a496c10f82ed268e4dcc79f8ba319be36b43aa875d05ee1ebc19a83d10f46150c6fc43359c0a216462842ed977a092c162811f02160bb472e838a85db2ef408f824b01520dd4746943d053e198c8d5810b081a0bb44bc827f0669103617b8dac866b0cd462140a9977a092c162848f01510dd65de811f021600a41ba8391885a0e2e7468d0d17462e0c9ce4375977a092c19bc4591fa10cd653e8c4a858b0fd490d833525da1b5c5de811f235602141fa82a31e7e0b1449392450f210b165de811f05463cfc03c807f25da17c42fa82450dae486c091811b2356021492288730f2246a419b833108420b1429e9030866b021421e834f1fa102a65de811f053e02a426384c51fa10c963c88249974651341388a0a831b4c8495440a9977a047c14f84c7098a02a4156818d287902a626284790412021415680a912220a9c4dc8a27143e092451040a9898a11e45de83f5268e3a9c27b8a5b1572108c2128dad0a2a143405486650fde0c94941429f810a0ab48d5829f066a16ac153937d20d214444714335853e02148d58bbd07ea0a9c12287911e7e0a8c9b9932f088a19fa14fc08507ea12849908bbc8163008405842218b4a0dd20f8c2651eee421a0ecc4351829052e1a5834d094100861c5844303b2021c1c58409092612344ed83f500520214156810b0b56088459980210aae4a741ef855b0aa6134c55b8335240a3b94206814b1b622eb43358dd5157d0086010808703b2102423d8f0b04022ccc249848d13b600a40f88a85074e0ab437d929b2722094414f908683e30764043840908f63c2c04382a7040207c459981d9081211ec4ed83f500520944a878f09096205cc1c58493091a276c0148085055a16ac1868f572a12455c8d48c930bb20e4488944b18d4e51644b1440d810a0ab40e2937d0fa641a21c8cca51ae10e2e15680210ba50df61be8c9510c1076612681d887133594679826f2931076601081d9055a0e2435f41d9855a021c29d85d3071608640ec81e3248d0e2e1c482ad08a6174c21683f529bd0e2601086dd055a4a74043853b0b0a174c1c580d5061a504c9f3840307220e2423d81e3287e3f043304391855a14ec2c2939715950e2e15689e7061a021c59986dd0a760e261569293253a174c01484d3091a0e9c94d86fb08f64e421c3c54d14fd0d2615689bc867b02146e4431d810a0ab452392a885a315b46c942b3849a545a141c8b51176232a0e7cd1d24c238220c6c9ab13a105567dd89ea82a702140a981550112134c06f41558922260426a815504a612440ff952513ea125c52081530166021400b8a43031a281c8618ee3039e0e2c2d289d306a23bcc77b8e3909622894a7a8a38831b12440c689d306a20aca0c6c49108fe28cc521815302aa125c52081ff2a4a27d432480b3067a45045218391148218cc19e8253106220cc3c587731fc60a0c1758cb282ab11fc248818d1f6e290c0aa8f8106a2274c0ff95250672125c52089f50c924504418878b130220cc4148a331fc60ac4871867720c506362488981092205547c08497148207fca9289f506a2274c50381cf14860ce41c1818d08fe28ca0c6ca0713a61bf43c687991fd227fa0aac491092e07fca9289f502a6021446b815506a23bcc4c082b3140e070c0a48a410c921354521830b07160632159c39906190556042849111ae0c7451281ff2a4a125c52089d305663edc0ca8ceb148605544c083910a120b441bb42b3892207fca9289f513a6281c1598b0d092a285c08b824d14ad0c7624881ff2a4a054c04280171c721b14561896505d2274a145c0170f7d054e248838705160e74503839f13a612f451c815306720e041a589f508fe3fa4519879b0f1e1bf2145c153070e0a2c1a883a28517124452183870702021446b84970732290426985091449054e248815309aa12f42698a431472289433d84911486274c1c38381010a235c4c080bf0b6e125c52094950d4232cc61b884905ea0a2a0a9c3870702021424888d70732)) (q (ReplayFast.packedGroup 6 0x3c846834065849602345be88cf049609340468243055e0a340a5821300ca1dac3ae87af0d6a050c5df408d919e092c121824d055e0a340a582130a6e019401a82230eaa1d7472087af011a32bc35a8511028711942e9408d8296233c1258243049a0abc14682130a6e00d411187550f0639040328aaf02c634d40ef829d26760234637938d21f20c3c27786ab14ed02360ef849f119e092c121824d055e0a340a582130a6e00d411187551c822abc0b18d350c462b6c3ad88170eba1cc43c18065070216ac1a8897f18de13c409683591dc61f546a8808d028618f431d8e6b077e35bc371861a83bf052c467824b04860934157828d042614dc01a82230eaa390455794af1a5a0a141a881df04e2104c6084285893e233c12182af051a2abc69694af049a092c14241638296127c467824b04860934157828d042614dc01a82230eaa390455780650606058ca578d2d050b0a141388958850b16ac4f083fd0a21084e6ac8d1f1c62405c5eb414b919e019415782db2336058c146824d0486092c0a582850602084c5be42859ab238c45eb8d87009a2abc27f876718ae1ebc142416386c6058c3ea802312f90a162248e0b085a423a109c14b04860c046378213049a04ca109c8cf055e0a3455787670f5e052c18088571939058e14e8ab71f55052e46782af051a0934121824b1986346c5c88aaf0ece1ebc42b8d06822f08341098ce480cb233c125824d022e0d441a98347029601941428b5d117901960a58117068e0d4c16d88cf055e090c12580652902283c26984d111710196023830b085a21e42e9897704ea0a7499d8a3d1006392c567821d02c601920a5c1170296104e1268d0d093e233c125845106a614241f180b306a20b6c157828d049a090c2d584a108ce104c2a98afb079e2e4468d8aa91a1d154e74a8d468a23381c6a38aaf177d14261a98351093e233c126824b177a1284209c4431582104a08bc49f119e052c1268d0d049616ac28480b3189a11444f0873904461d543c18ae1049a233c12593b91a522ef424f859d256e3c44051835909e2045c288834b14ba06fc1054509849a092c2848285135114264ac867512ed052e467849f04860abca57829d26763fd472c8509068e0d341a5814b06460dc452e86df0416433437d414b9e4e052a284c8cf055e52bc72c85090aa6297c220824d04960c2c4e48959050b492c14287388aa7233ca5782431fea0abc13090090a23200c1bc933b093e27a45568ae70d5e299a284d33b119e0abc14e82db05d208144018a7689df53549c68a76893f131424f44df8a8a0f0226cc4fb03dd127e26385d2885711e451b442580b22cb21bbcb491ada0dda1c2c3850d0e258a00cc6830d0200649ac442383fe055c54180811af1009e3778393004d1036325854908d5078645c8a1712ee042449b4197884610340ff860f03c2065c25e8640832f103421181970c1e07fc23f8a87113a1f8a0f0c60f0c2a0aa40cb8351069602144f4919f12ba06ec5cd4197884610340ff8351069607840f18195032e2b744b292ef0552466c9b4442389a6103604c877906a217f40b482430752258c20684511bda37c45da8d3f0a522c92206c35112c60ea43bc924a87ef2bac1d443eb82fe292c03b43d1823e1d0a1c5c4d104910d0e4388600865b14ec8e7832c866b049c734424994460faa0eec2fb1b6506ce1228bbc831b12444884003818a40241e881b3066a07740548bbd018a40241e885ef08ae4a24001824b23560634746840d04924d7c0d983350b362af40738067113a175429290b51b5a1d6c40b83430cc6140445e89810dce3fea124c0c5054609221a1c3f5235a4df425e91c3244e238c91787450c2e292219ac0c520120f4421e935e8007031480483d126be06cc21e800283672ef412591ab048a031480483d10bde115c0c681e905460b1479f8afd25ca21f2001c18d0152031480483d103ba25fc48885ef113a2ef422b8e8d049646ac206928901ce4d7c5368525216a414c3ae875b025204ac398879500060d0c0d284d9111a1cfc0d9903b018622f20eec5ef08ae077496984b30c8106365de818323563a3420680c520120f442f780a9002e0204a1383f52512343445340c584620aa411882c501522ef41fa824b23560314997825b2216400c8f79373088a4b9430c818d16c9096e00b817b02fe020403d89671fae37ec53d40c5818a02a41928c9704b608c406280a9177a09245ac82c5043e2e8c12591ab1d1a10342fe806712f20e2c58a8951287a175c2e487f709bd096e11880c501522ef412482c5043e2e8c192824b23563a3420682450bfa096c58a943d12f2123c24885c70b82005c8d48b8b0cba2b1212dc0a929060c92062cbbd1d1a0fd4054824b235608c412285fd058a069406284cd096e1244885842504920c94686821f04b621b4a5483351b5903160d28bbd0152092c8d58e8d081a0b140338249064a2e8c6868093018a0fdc033873d093e16f44bf89510bae1fdc277898087ef06944c0895912f641d4a6c8986846308c41e8c0a9055d096e7118e1507ee37fa118cbbd048a3a3412d828d058a02a45de83f504960a6c8d5840d07a2343410f82230eaa1d7472087af084638646fc8d4f21d208c418783111b460de45a1842b295644ac6d6442ba6b61f521e8cbbd049646ac746828d1a1a) (q (ReplayFast.packedGroup 6 0x376c1b1948a8127382c683824d1b760bdc01286630d1600346ba94e9004a382c34e8ddb012338944f5402b8ef2260c7048e0b1a0e09346dd82f7004a198c621821f00561a7434c86971bb6412c7058d07049a36ec17b8e8b0eaa39342af800d1aea2c9c311861d1b3213741b185df1dc62a646ff402b9c12382c683824d1b760bdc6218e8b0eb6205c49a8025849e024c705802b0a2a153c2a88025012100ae3bc824d048e00aa048c24d1b7500ae5df8d071c1636ec49187551c9a39040068d7500561434788850f012638242af8d47009a15fc01283d30b2e024414682a7046608bc2a3830f062236641bc81ef01f6310c0df90b321864d6c16a40fb84fe260c4bb87910c120ffc10389a6812300346ba932f04d242b46ff801b1592310a012cd47177e341c491875910221d547208e09001a35d46fc802505462cc4146932f234642b46ff8c3b1bb64dcc2c68eca8057341c5df803501263824705800d041a2c9c2c3824707ea351c126804d1b76484481a892303f205b43aa84030f6639046fc802b0a9241548388b3106263d6407b877f0122462a049c00d1aea1674309853b0eda13442e8400d9a0e003470480571b76024c6ed81ab0c26382c29b82f704b2095c53f8247049e0fd46a38bbf01f640ca12bc1ab049e095a12cc54d0a962adc94e4257977e003470480571b76341c0d58e0b12461d6c40b866305ee14dc30989e70d2a474c7024229a16a32720d5ce0b001a382402b93f51c0a003470480571b76341c17b8d0d0e963272065c75b102e0e42049c00d1c12015c6dd8d0704de0bc470580930d2a032c70393f5208e4c7a065c093001a382402b8dbb1a0e0bc4065814d8d2a382c02b8dbb1a0e093c5df90471245032e0068e090c26024c02b866308b20e2a049c00d1c12024c62180cb0c260a82079c0212a15032e0068e090126310c02b8dbb1a0e0bc41c093f5019610b42e9805d061a275a065cd07001a382402b826f27ea024c62184430ba601744cd40939a0e382c29b800d1c12015c6dd82f104de2c9c01d84550eaa1d743ad87571c921c6c40b87950f82024c4a38edb04ae140c28385910b26032c70393f50c6e15a437284e10c0e208c40c87c90ef610dc571885306260d12065cd0704de382c22a87551c92024c76d8dff01e600349458e0881270d640798d071c1611543ae871b012600ec137800d1c12174c2168229019503ce6838e0b08aa1d5c3e0803b0a6e0034704805704de17f430986151c0e4fd417785690ade14fc1fa8a551ae62612006c0f30b1e341c1398533193a00fc0a6800d1b760bd407d82250eaa392412e800b265100360a68bbf01e6163c68382730a662c9c19c824d1c0e43bc3aa87590eae392440887c104ba0964006828d0486351c14785450f1206ac2fe89c1055d0d6e34e8e0a835716e41f68568829b092c68382730a660532079cd0704e614cc079814d829a38120d3c405005505366838e0b193a20bc3ad88171b760bdc2f140f3993a382c0798d0704e63814683882f0eb6205c1808b3b1bb60c0c4ac40f39a0e366464e803f04e614cc17582250eb220440798c4306b6376c1ac81c3029a36ec1d3869520ae10b41258a62829b0ce418483a081e7382c64e8d070a6609cc2c7803b01260c044228375034e06ac683882f0eb6205c3aa87d70ebe1d74180820d164e46d4702862110a204bc7368ed90ea6003c928867b0dc619142f2814d01e614122f1c8511db203ec12793f486eb341c1398301105e00ec3ae873106e916de22183368823188c171841085df37e4703800310bd023e177808e8b37015c1258575972209fc5ea44ed8b62261a04ec6ed0d2e13b43f887f912f625ac4a7877b013a0c4c797456d930a25dc05b89808aa7021449289108a130b6418443bf877e1c0227fc78519f113be13f8c8f093f0bd416f8c8888cb0a7436d44498b4e178a1a0c92f11da0d044a144138bc242da142c707215a30ea138d4990427373c67994e704fe028c61841e1929e1784747898083bf247c47a89a111d906ee29994708353227c9b5419799da29d46d841758e221c4c720875700562a8ca754143a7fa2f5207dcbbf02e23272058cb911a1e2c0c6324025977e341c6a38d99006a0c4416f8025005502360fe913b0ee205d2032d12f0c4d015e032808d0c1e050c1a980570cc6092c4908b6901621de42fe81bb01f5050e046824b00ca02c40cb8143094206a4264939482870194046824b0d6a02c40cb82430c1e18540d4835707462c1479340fb9a1a42644e4408d811a019405881a8811b023426980fa811b023412580650162065c1218779055a17f40ef835700ba2da40f0929f189a256c3e3814283c3019412580b1032e077c1ab805d011a1f8c07d8779055a0ce40018739249634a40f0845305fa515c78d820311a9077e04680650fc6092c3bc81df00061ce49258d2905fa265c0f0c0b100ca0aa476f909c83bf0c3c0328779011a34340588243049617f494f8bb51bda451c69f40fb80ca026407d41638882038207dc16303be092c03282ad29e62da405882430ef217f492584c511be03ec0a141df849601940588779055a058c92581e082c702c403281a912c5052e180902082872fe44628c3c811b0264032c0b1119e092c121824d055e0a340a5821300ca330c68d8b91155e1d9c3d78c650e72) (ReplayFast.packedGroup 6 0xd6e1fe800c837709f434e81ba868b100c7ef433f807a428a178cea7141e0bbe178824f13823a9c76282ef010a3a9c178833f0d1a0ab42af82a7048e25e461d8f3f27c619fc4f58a250bb2208219fc24f166608248c38b09049e0cee8b2922b062744cc188ca7500190bc6753800d00060bc44bc82e785ce0242178c9b30236048c23882a712f24fac5538c3a85df042c6798c311b9e371413f80c885cf0ff4a2042dfa7521a7a151c54f25f211f42c342a187020e149b1428fa3520cec9e4896a84f70ab4276898284bb098435b4259806e0f3a0a2c2e70289095e4c0848b129d08a62da87e884430ab41b6409d855a02744c14219930e16c44bc420792ee16cc50e413b922204ec49c41e5918626120d6c4590ba506ae3ee8e28834f34bc4df8f6e82db100c240870e829b040c0c881ee811b01b404640fb8e0e443461d40cb97a619945d740918aea2dc2029d4410a8650ac70d403f8b362dc2015c62117a100960818b28801b341c0028e09007e310c13f800d088a3a9c4bc400d804a00147048d07007e310c59787551c8200346ba932f1dc600ac1b18d9900a6092c6dd4025800a3824683803f18862cbc3ae871b0eaa3904048827f130600946868e07001a35d46ed8c9d035a10cc6ff932f247a3b8c1468d4706b236941cb80070b624c32029c0051c12341c01f8c43165e1d5472080251c0e00346ba932f247a0a346a385450c5100ae012800d005635d201fc00d1aea341c01f82db00a6376c0ae8da080a731d4683403f801a35d401f8d07004a381c5df92850eaa390402985a70196070c28e850d0a2a03ec268816d029a0ea20b6c00d110a35d207dc1c3001a35d40128e07042e341c89391e90216538c9368df927ae0fba065c0051c1237fc2c68ddb01f6032c2d88d07007e2efc01a8e0b1a0e20b470240cb9a0e0014704803f004a381c5df92850eb2204496f8e0a80a700940068d75215a1e94065403f801a35d405180051c12009470382171a0e047c0228743034a327401f91d10eaa39040dc81bf00a600b409393d502d20914914824b1a8e0fd46dd9243067e069a07dc00d1aea02440028e091a0e260c13e8ddb01f6047c02293ae81f7341c0028e090122260c13e8ddb001a35d40128e07177e06ac6dd89f920b20d641b180fb1b324a143aa878302da32720d5cd07000a3824048898304fa376c0068d75193a05340ae8d9905d627520a6c243177e02440128e071a0e0b6c94289c10eaa0abc72080cb851a1442048c0251c0e00346ba8d0701962efc0488359029a0d8c6cc8c9d05d64a143aa878302db13c4705414d800a00346ba85fd1a0e032c5df82a9265e38246ff858d006a376c13e835b115102462fe800d1aea3b8c44d809081970ab42fe800d1aea0aa4997809101461d0c2699104812300147048dff0b1a341c6218ea726150016012805727ea0012015c28d05321442002c16d005600140128d0700ae36ec0068d75019603ec4eb80911bb60534621827b05de06ac4fc825104ce0b0484341ab9a0e02446ed814d188609ec02b8dbb019603ec00289d7004a381c0b6800d1aea4cec01482451a8e0f0c921896f07ea0c446cc8379147a06ac5a190028357085c14e896900ee1e420a6c0571b76032c07d814d0eaa39040128e071a0e05b40068d75267600a410b80a3200a42ac14689f91a8e01143a192431b4a4c441fa92ae82db341c01f8c9c829b009468380571b763434114409180ae36ec0128d071a1a08a40068d7501960d8c6cc80251c0e34343aa87570f8205342fe80910a7e15a20a6c0571b7600346ba8029004a381c1578e0b05320b8c6a340fb801a35d468382f105be376c1b18d98819700140128e071a0e015c6dd800d1aea4cec2ce92b71dc607943ea8855043e1da46a380cb05ee382a065c0230036015c4eb924307ea000c1f790dd0a2e1422015c00500ae36ec012800d1aea341c70593f505ee275c04992b7000a00947038d0700ae36ec9fa800d1aea382c17b89d701263434015850f0a16167410f87fb0eae1f0435480910ba61a4c260838d074e376a049c37106d60c1a048c59d0bfa2c8c154856f00363b7c1fa83ef000500ae015821f01221aa49494091842e17f415485af1f2a14fc31a402b8442167405192b71c4a2c8c3438218800b009402b802b26b20012015c057248900160128e071a0e015c6dd800d1aea4cec0148005110e4014801932f0dbe087c00d8769269237e400185bf1c150016705800d1aea0a646a3828d0cc6015c6dd933b0b3a00a40128e071a0e0bdc00292b70faa502410f8f3b24861d541fa8e4116861442002c057004a36ec68382f71c0e00346ba82990cc634344b4802b000a087c0658f3a800b015c6dd8d0705ee00346ba82991a8e0a3433180251c0e4cec02e929d0ba6110455a80051e76490c3aa83f5000639048818510800b00346ba82991a8e0a340128d0d1c0e341c01a8005177e0fd488180028057015c6dd8d0705ee351c33180251c0e00346ba80291a1a1a5499a84111b320d8c6ed84d529e6310c10f827b24860bbc12883f50ca500960068d751a0e382c0128663049a36ec17b8779005614ec0a69084805700346ba80251c1200ac683827f188609f46ed94e9012100ae7048d07049a36ec0068d75004a382c17b802b0126188c6cc90c90eb6205c49a86950d3a)))) (q (q (ReplayFast.packedGroup 6 0x26da028c10101be02640288159055a0ce40768977021f0f8c50b81fd09ea1fdc2eb81150226019c7798bb282030ab446840df892201463bc805d055a02641878339055226dc0808a0f11a2243c0fc80df25a628444bb85e701da1de402e82ad0bfa02fc7cd871f0ef61f2c42982951ef6089c0288549046a094c720880704a20d0c6028b0b16e9037e06f84a08203037c25080df1426243c0a882ad11a207e43bc805d06720aa496984cd136e284449b83b101da179c4bb8101212211843bf85d710a6435c0874101899a24dc0c584b51429037e04c83392a4626dc1568a1b0202037c23c8a1682030ab44688a1b01320ce4a9189b70ef201749698a170202283c4348976820311fc02e877925a6285c2f78099244a4694500890f067239d41588a6f143a112c269893681bf23448b5822714223cbc3bf87f9266d026606f89b7032e2bd404288d1020228740ab8099126e05cc50b8a1b12ee22e45d985b309661d1a0b9c9a112ed055e08080df136e286c4f6864915ea021446880170672054c0ff817303fa055c07381d301de49bc50886431425040626a8100832f0aa450c410181be26dc1548a1915ea02144688101142e066450784bf032e284422e81e3976625da0cccaf5010a23440808a171e4a1fdc2eb80990b023f2450884bb032f2bd404288d106722f6c06f89b712ee2ecc50a8937020e17e479287f30e7e538476689f700ce3bdc268876915aa456a0b9caf5010a234450e817303fa066206fcaf5010a2344076819702a6135406f81fd143a130450781999ffa02fc4bb419795ea021446880ed12ee2ecc08083e30e46285a06fca1515ea021446880ed0672054c26a8a1d0cf6037c211838112ee47340b9c4d3141d037e57a808511a207f40598ffc8163466462b824f048e2dc45ff9493182102660fa893680bf026468d405d80ba087c3bc8d0d001a02c402f85fd00ae0f3c81f87a915f61f0493140998b16347a02ec0990ef202c4156805700ba110c88280df1242028c044903f061a0aa44eb879300ae0dfc1c4410189222bd2058c05f0ef2000a04cc0990ef2017c5de40998c26017c0068a951a1a49ac02b87170ebe026481f8aa2813302c4679405f80be015c080805f00ae2e3c04c861304a1026604c805f22062d842ab927d055a015c86e819708fe387c30a81731055065e02f809900ae1de40808b8f21ba183c30a8d9504a2440c5b0807d0fc611fc0f68dc909a6065a080c4050201065e1c28db28203051c5c7847b1e11017e02f824500be10142f780990c2a01f42cc8101060e2d5421e85d482cf387c0cc8a7a8203059c3bc865b00ae45ac30a85ef00be01f42cc8405055a040497788ef09524d12080c5ef00be01f436882ad0132005c02b844f02021d4403b804508fa05cc4ae8dc914ae44540cb9469139505ce18687e71509059e02f82ad080a11fc70f407d880a1b7c237842480bf015c3bc825100be2d14237855b228a1de404c8057055218541c5882b1dbe421c4f8850f0b8e523403e8a85279e12f4349407d968a11bc2ad91450bde0ab492f82f313ae05cc977837303ce059c77981bf00f905ce17989d70db205cc94f924d28ae46a20b9d24b06f9059e07084b1050630a203ec07d253e493413a91a880fb492c912817280bf185402b81470552421c0b3805f092a0ab400b85ef00ae01f416d83f705e501f636880570806523403e82ad01c20fd404c805703c62fdc9fd828283c7026402b93fb06fd017e156801702ce015c36881470552421c02f92ef0202078c4d280471242497a0f1c057055a026403e814708060aa4843816707be005c368948d12e2017c97781e91de6078c0d2852507ea015c1bb800d06fe33d4646437f93ae01f41568889245a46a46ad848d10d2274a1bbc3f506532bec00641e385b60bcc9e783a280bf17bc04c807d02ce1b4402b8403291a051c15490871dbe0fd402f925f05e61664368809913ae078c2298e9b1d461a6a0f1c05706f9059e02b81470552421c20185ef1dbe02647e686df0aaa0ca40b392ef03c60dfc18490e505e6114c87288a082cf026403e840307ea015c02f837702ce0b7422989d706fb0df457d88ea86fb340ca8e8cec860f015c2858a5484cf2d840a341ed8b92015c2698a8480fb015c1be807d0ab60e420b3c057060d01f62e484d30c26102415680170b8e17041be8517048a52f432e816704ce01f4154848d071a2e2c0f6438d80ae10b4364437d84ce01f430a860f0b82171c156801700ae148c406830884cf0aa430a860f0c2617042e382ad002e015c04481470812543c2ad8c6a80fb17042e382ad002e184c30a860f00ae0e340a38267101a01f432e8405297901f62e385c90b82184c3078615055a005c133838d23fe015c0a3808300fa28244ae8fd700462c8c202837c84cf015c1c68147010601f42e085c7055a005c24986150c1e17242168c351b92099c29191ff1346065a133c3970b82171c15680170c26124c1c68057186a372430a860f0b920aa4216855d0da20ecc1338891032d0ece2e491fe872f0e3402b8391880a051a0cbc3a308a60bcc0cb438d8b82171c15680170c26185430785c905520fd42168057048a1024a87838b0ab61974a24936727821f6422982dd29010e2e2ad80570c1e185415483b286eb015c12843718a6e1d2a1b5d32f1b05) (ReplayFast.packedGroup 6 0x4164856805d15fa53a497282ad0146036c2f586f9001200cc128935b00ce275c317827d24aa1e4a04ac00f01464164997809501b6051c1258e87085a04aa0a3c009006617f422891d120421d746a88b990f5e0aac00640dba236313204ac0090486025406d412b8012036e006903f16010256007805d048641648568515265e002401982ad085a0384438934d037e06e41209127116637a464c827d12b1003e0f68009801a157c004815717220aa4000803300ba30e42fe901507fa210c40a81cb0f4e1ea46618cd71c9a1f041218b0b0ad615bc91e8cf31a1e140c29f8663088a345c0f38063012a10540b684470912263a004cc650012092c1218b91001a01041dd80db0166017461c85fd1986083c02683db228e45249848b25102a053c1468583101636bc997812b001e026c66b4009801a002406d85fd0082052c21681468297011406d803300ba0ab42fe8429224e44346d78cd501f622b2004c00d0abe2e442fe80db08a2017461c8cf302e22c946619291055a00242168daf01c2449c0528e97247a06fc67e900d0de21bd4485805105525494a8740099722036c02e8c3902e2071c00489311a3d051e122817281b7157c39c814707ea0ab402280590552022c050817f02f6036c14585bd08fe04120a3c0b30abe0c92019c05d1a3a0034019814b0672078c156801700ba07cc0a3804500b210140509229005a036c0b481271962069417a93d483e701740f983fd048a2f520f9c0330086157c02e85fd1c664edc7d2403380ba373c68e8199048600ca0ccc3fd04962f52019c05d1aae092c5ea80331961052e02e8e1b0a8634740f180b30abe0c9461c85fd033100ce02e80330bfa052c71941ed801a078e00083af0ef2055c02e8e2f19622f541fe8afb05b60bd46e781e304862a446ab41e780ba2e3c973805083c7055c154805d0bfa000479f94410aea09fc99782431aae313c40a41578ef2055a0d7cfc7001905ce99f8cc282af092c006805d0002055c06f92831071055e1548157000601741fa91b90c321be497282ad02e63cfc99782451d4e111433f825b08fe2d520b9c17300ba000401e82a90bfa06bc68e83ab19ae4cbc5a341af84da05ce02e925d055a000480a8435136a38b417a9175234d055e02e85fd0002055c0b9800d24ba405498d82b90eae1f04984824513c505ce0ab82a900ba000479f944101be4cbc12281890a8a06bc911415780ba0aa42fe800102e6055ca208245031215145ee800c835f01742fe852d04fe06665388cb083133bfc661415780ba17f40ab8d1b1c5e4c2c2c6932f1c45055e0c4852d00762bbc3ac875710221f04984856b0a0616ec0ab41899a3a149c0cc880f0f824c240c441999a3a3a249978d1682e701742fe80011e7e066401d8d1b02e6335a0ccc19919ae36146c1852d15de2cf4985419982e6346ca768e2e82e705cc68e8909032f15140c4c245198505ce29685f30eb21d5c40887c11d024c240abc2451aad037e3708dce80df20240dd875b0a0e216a000c00102ae30c2000cc5718862ffc29c818905ee037c000810b049e2dc4123806f009a304206fc33901bd00060008a0c81bf30c45ff8c5326f205ca000c28d18862ffc29c818900022dc406f8057049a090c62a8c53232a30442bd81418a622aba06fc28d00022dc46218bff18622fac0a08c508003310c5ff85390312092c12782451862314c6088beb05ea42d42a287550eba39043988001046502c608780b101bd063e29a83f915a62c0a0c4c18f02ae4de4127818882af092c0ab418f8312093c0c4824b18a630c45ff81739886315c29a804305ee3cec3ad881702e506265b88157186205c45f5417398ae3b646284157849a2ffc6218b7118a629ac894411580ba174a07bc10f00a21c240878099067226dc4bb81590bc2286c08a8a1d09aa055c089830f121e24dc0f98a0104aa062407b82b106ba1e6c3ce87e10efa0a4c7ac8227107a45ac81c8a1281ef095473a88e71426054407b8a1102e603b446881b125da2d141f88557066105ce1d8852081ef0ec407b91850efa11820abc09906720b04184411582b2043c4bb8a1b0dd226dc2f083b1022a026419c86950d7616cc500919d0582476450988b90c8e063c50a867b1dea106a08ac10f01320ce436886770da626dc08a919d05821a1c51a8333066228740f4822702ae286a0acc0511431055e3718a130c8e1e0422b8a10822b26dc1d889770cee014404c83390226286c50c85e10dd2280412a86bb143a1a1450a8f6b0f3a1e643be841b1d6e191c113916b1425044e4fb84d52831043e14680b1142e02648c9809909ca0b0426484c7074d037e9128491142d02c63b28051136e02c4912808512ee037c15b88d114323ce449b40df81620264275922512ee447432c823706723c040ac81ff1792039c042810f11a102c604c8339046e014415380b10e92037c26a81011fea286410387d3142104061cc83c281bf02641538339046e014406f83c30736287449b81731431037e4bb84eb07c61d2427a89370fe61fdc468890f14021cfc2eb81ae8163026411b833902b2447455086d702022b1c058826b15160942058c099046e447436b833902b20b0c06f8a1b02d20a9c16d86cd03c602c2080c339013208dc0ac82c3223a1b5c04083eb28c5037e77985bd01fe01da028c0510552)) (q (ReplayFast.packedGroup 6 0xbd45be4159810e036c4e440138026021c08f824b129a0bcc4ad4013976a2e440068bd705fa2bea007c013055a260c007811f054e05640afd49d1e7d05661568983001e047c4a6808700f201fc127815927ce4a74a1f8917228a000c50c4159919e1162009c05b091e05641569521002505661568983001e047c04382a700b628640ac86ef0ba6067c79f4159801e093c02d88cf26b2021c03c8d7300a72cb40014013855a260c007811f010e0a9c79f932f05e1003e02d8493055a260c007805300262664069835b055a2862029c013001e0ab44c1802100a6248400089911431014e0108013001e0ab44c194571431004e1568983001e004c06982ad1306233ca738085146205c448d401380b60ab4467845913cd003e00782ad054e4164467903f26b62752007c2ad13060a9c9978029119e016c08580011876024406f800f27c6318c00989eb10ee0944a208c3922f2014c031855b0795014ea208c391a1e014c2d74013a65e085c92291e323de15f42d083630026008c1bd40d3a85a2f52066c2a112c5016e467800d010a0ab402d906922ae034c4c182a7019a057c0ac8161042a091c122823d047606cc173914507b205dc4728b8f1276048408c8a53128a3d6c8df919d29c604d420f81a282c30a9c156916b02e6401c128858702da41242a681e9247e05847b381ba82e7093c08f80a91e7e4cbc4d9415f855a260c069800d1d8a021402d9069061e455c16d82a707ea021c0af825102e605d45c8827316022e849978eae82eb0fd4006810b006e48e4661804d00e2100c0ba417382160afa0afc08707ea016c069810b048e057c68e8e2f17aa1f94658415f855a260c15380d3010a016c8ab906902ee021c123840902e62e4404882730232057c5d04177929a1c1c090811920b20c9c1824173855a260c04382470812021402d906904760854a8a83f5001a0a9c1a4915701a603340b980011e7e48fc21a81cb265e46fca7184450456263a0b9c087055a260c123840907ea003476282a70232057c4cc8a31055a260c042810b0fca05c466b8ec304aa24941cd890c82bf028c0f8815f2305016e06982ad13060a9c0858dcf03222ebc0bb83f5001a09c406f94e702e633cc8f78001265e145413e8877024204649a68db3287217ec5538d3900b605948c14177855a260c06981770323047ca114177801a034c1568983054e2ebc01b80df0426539c00091ef265e32e443b934d1b9a49341288b8f262e3702069c2ad1306015c01480d31aca33cc938826f124236ca069c2ad0042260c066808520d205648ab90fd01a6253453c80010052015c4c881770152091403f80790a362b0486e82c327c1034e014802100ae0ab408f9007133e091c5d88fcb2091033628580cd01a6015c0108029001a05dc08f81911ba233cc92693251919064602b811f04a200a401085130a160ab44c1808522ae41a40ac823b28ae0b1425588e507e2437443b919d279905de1568983010a0004938906902b202a44c8932320f5034e29e80cd855a260c15385130a1a142c042824f0a7615fc123824d02da05cc0ac915720d205dc8b58f3f024204640c880cd23d20fc430140cd81a603320ddc085115e3b220c8c2c301ae033c7e581ef065e2a84953944282ef4cbc65c844505dd05ce109826929cd05b6545828482af03dc912412b823e04aa0a7c1711261052e8fc8c18828f05ec2de412986f244b4185403b99ce309c13f8daa8063188468c400f807600c45c840098012017400787791c5e266468d800d02660aa453a932f0fb9032e68f8b9118ca012c67240519a3a50d471940339c5e346c13e8dec801f1de415480cb00ba00247178d1b0a662d3c2fe80510496090c5e98d55006a013458987550eb220440198e23265e360c2c7800f10ea24044a792d103fa03b473e8ffd0fe24c042138129195d032e0048dcd1a3601747178533055a17f471882f721921d6440880331c464cbc6c1858f076e4b342168ded224e4d1a028c00900ba17f43bc82a9049638bc68d8bd3006a22a42c6858f06d6388a007c00900ba0ab42fe82a9141a38bc68d8533001e37341258bd316261d6440880331c464cbc6c183b700a24b4c4c040518012388c4c0842d00ba002437c86191d664d1a007c2ad141a01744c086f925a61864007849b093a1214028920d0189003e1568a0d00ba4b4c19c80091a3638bc299800f12f646a445e82db21921d644088033129e24b44e190d7052d00ce02e80091c5e17f42058bb91d11003e02e83392a250026154800903da00cc007800900ba032c51884fd264a0032065c03300120ab40659127291e0032065c033001231340d74095801a481c5268e268067003c065855f058a0fd40198147204e163c04a4147801200340218033055a005c2fe804523720164125824524522a8c0b4875d0e6204ac0d28191028e3a1c016842d024e296409e8c76828f07fc04f92d5114a099a095c0a11ff1032e2af80090196036e125903e819734a418093b8812b002400680430066157c15685fd1a52409c0dd8a592726492a007c0090abe017400780a3215a145404a83f501b60914121800d058a2954694924d00860ff40f880cb05ee2f441b8817681b7157c007905900ba036c04a932f001200cc095824b08a247443ae87af001a4ee469483fd1d5a39ca095c55f001e) (q (ReplayFast.packedGroup 6 0x1a545cf8a3104fa41646498da90736272a03fc42d035901d639c8f932771018e007822104310086006810b0042343403a807f0d2a00f4010825112660a9c686808502160fd40548739013a156c03183f1171e24ec21680870c5a00044468b8324964574813407f810a247c01e802104a20a9c686800d021601fc043809d00eb004c5698074813b02a400f9086810f048408c800d085a033c06a808707ea02a42ad893b19b204dc9b2408782163b0c009407f810a00f403f80870996461c488833713e5021e01e802104a2021c04284d5054e003c902890509162462043c001001a021421a89110b563db491e844480ff021447a40619b5200aa010c00f007a0214123806100fe021c0ef80210192461c04e88f48193021448c4021855a00844e3409d810a3b1479f809d281a244204ec03d0216168c9b98ea113c63cfc868408780fe0a9c2af800f010a131c04e85e1120901fe0158da900c200ac26a80fd007a080409280f9034a2da41568001054e003404380c9008e0e64132927700fe049c395813d0f621cb439788590e321d6c3818aa3251650ec4aa40fd810a228c43240c9810a241a043c085129a021a030d03f00c202141868906810f0c344794061924200ac03f800d001e00f4042806117222f547c985b511e9018681f855f010a021c03088f4810f34740438e3280c3003c04280610b6a16cc48882a7001e0214482891f0bc2132c04ec361123101fe1238da900fd021e0858537104d01fe01e810b16fa31946378cb3009a200203ccc65146209f48569059192614541b4936480c3135406b8552809f042c6328cb1026232aa01ac03d028500ae01e8cf3009e00ac926803d175e33cc027802b001a0fd46e88035001e0ab481f82230eb6205c53a842d00b6373c2d892511b95016e1f3832c809f14e4006402ba07e00f45d78cf3005634e41238dcd22520032015ccf3007a2ebc085903f2491007e01e82ad07ea00ac027805b04120a9c5d8932d15160acc03c90ad0232007c8999167228609cc03f401f807a413c271801111ce018400f913523262f2203fc02b07ea013c02d800f007a2ec48b38979098e13b203cc2ad07ea00f410482a717622a2c763812502be4d444c4405b87ea00ac027808505661282027c65521a600ac8eb866307ea00f415682b3209e0cb48998e1d009e003c8b39165245616d42d885c4809f00f41fa802b0caa434c159904f067500ae1fa80a900564d8401e825080570fd405490dd007a49340428d29009e12848b583e5042a18b4153873905ee0c4417b8085240a00f402d802b001a095c49583c70b6207844168a2e80570bdc01e85b5001a2a8c3ad881700f20ff401584a280f300f41568e2b17a638bc8528d10809f0fd405490dd01fa00f41048ae5009e1b2c368865f0b3e2cb40dc801e809f00f41fa80a90c2211e4333403d8496021c1278067055a00f4009804f0152194c99a929d24f1013e08f82a701925274127808700ce004c03c804f21ba000a027c079049e0324216811f000205d479f804f09a20a9c0bc8981130e347404e8d1e80f3093c01e9359248a021c08f81590246046c0338013019201e403f800327c2194c99a811282f300f4027811f1e7e093c064842d000205d44c0924502b209141538123023601e403f810b0e0a17cc5c187551b0636146c38d2d05c607546af809d026a4f820bac10b1b9e33cc6e68d650a4e2e0a0acc2171e7e21ca089c13514ae0c248728bf312b10326064824f00ce02a400940c9855a093c01e80870ca62f3c08f80c9010e093c01e82f10ca6198c1539283268e4cbc1228ec5266a168c4f18545263a0bdc10f85af1e761d6c40b8f3f09da3b6471640c9810e0bc436793ea809f123c01ec06701920cdc0098087023e00f415381130192057c0ac9283009d057e79f932f05dd056604291a90f22131c9fd4113899200f2064c4c50079013e1568983049e047c08582a702f233dc6198dbd0a722e0c0648d65265e371a01ec087010a013c250824522d6047c089803c809f09140ac808509aa021c08f82a702ea1e44433833d063a25340d88191009e057a0c8c085094105d604380851af50566043808502b205ce99184a082b3021c08f824f00ce021403f8079002602a408988670f222534a1f81c9122d044e127800f022605e46e6401382b2004c01e817300190566009803d010a0a9c0ac89c1175e3ffc19e85852a1d0566009803d001a003c16d815900ae2f540ba8b9082b3004c01e800f055a056421685b5035a2f520acc013007a0b6c0ac800c82eb16d4580411382ea000201ec191010e047c000824b049e003412282a7022600f40bac0df005249c201ec03d010a3ffc57a82db02ea198c58081779986137c68d4113810e25da009c013022605dc0c8c087023e25344bb4177801a021c08f8001007a0d1c12782db02ee10b458082451986279468d84df0cc603da0bbc087023e00041538a0f02eb003c4bb80c3136e24dc1cc839f14021aec50e41139722003400981131ee505b65ea827d1721044e0b682db02b22ed400782ad085a16d45ea80210052174c733811282db003c156816d085a16d45ea80570042174c5d78ab10caa03da0b6c2db02b32c045c84013801a004c0ac816d02e73dcc5c8416d82da00a4490861e82db003c5ea85b513822ebc5c88b0102c3) (ReplayFast.packedGroup 6 0x460c044805d00b6012407984d3074d022602e805b2826015c0498023033a25a407f8261131a1b4c0898251255a02240aa409380ba016c94e94130df6015c049866113e21db412880f329360e640e0409380b6015c08093fa803f017402d929d28261bec0248057020e17e480481f30ed214ec20e801f024e359c1288093059e0b0c56c401f8092041c2fc805b00ba504c0f9850d2012038c02b801f01e61a4c1cc8a8483170c3400e413d83162e5a02fc00d13ca49cc580805e81c712e402440d580ba038c06a801c81c7017421e85d2803f08dc00f407580ae01744e3800504a20074071807500424022071c05d138e045407189d700ae099408bc42d0621035672c80f8803b007435a80d481c7015c81f40d5803a47fc08a401d8092017400e849301e50076268813d001a14ec02e9413253a10b402b82f301c6077416a801d07de000c08b80d483bb04f429d805705e6437400180d50ae64a7c450413d80ba504c07191910b9e4a4c84282d303ba017402b80f3295a195488f813c83bb0174a0980e325264214169805705e643744e38003139106ee64c81dd1919045e02b8491091e055c6798c8d297e36ca071c1bb0922038c0f3821700ae045c285853b043a195c4e4411781c6003410b81170376017402b821d1ba236340f58c8d08f2131431190732466092415a85cd253237342c488371b81087602b8dc9244a43740018a7f070e15441984217891e06ea0f3c05714ad06ee0dd80e303ce001402b82510a760a8a0f3c0e30092001402b800d14ae03542168a75226506ee0718057171e295c06a82470005035602e85ab143203544ef8c7f13b9038e071847b2305038e1fa80e3080e06ec21680488377003402b8a5713ca2c0415e40e387ea017402b800d06ea100c52b81bb0ba610b45598b0101c506ee1ba805d0b0a1ad4079417780ae001453f825082ab039454d400580b6017494e80f9009210f4122824f000a39648814005809210b402b80c5000a40fc9398b0104ca05da03ac05d01f1016e26880498092016c363805d000204541278057158201d40dd800320f611fc1a7407589aa045202dc05d0926085a024c05d10f22b04024853b03ce0554124404980b6124c02b805d00b6045403a8049158221e407c8251046e4e92024c05d00ae2f3c55b804880eb183402e8057040e094202dc11500b61354070405b80ba000402d8115043a099c002805700ea493210ec05704a2001421882670006484c5c78b450d521abc18b844d09ce35cc10e426789aa06ea055c0ab03d1031680480c484cb346c36a8cf284b7177c85d40cb819634720b3ca4d1c65003e007912482c7003c0b1414d801e059a00bc017029903ee00780fa80ef005c03b4257801e0d0a12ac00f09f1092600782488033005c00c4155802e0552120c00f094908f600b88fe8477003c1f04235801e204a115c00f1131089e00782828443005c3474219801e2eda10bc00f14450476007811c842b003c2074109801e0422107c00f16b1082e0078b848413003c5c54207801e2e72050c00f0141080600785e883e7005c16841a1801e06820f8c01708e507b6007876283d3003c5a141e7802e25c20f1c00f12fd078600788dc83bf005c61a4049801e01220eac00f1c3d072e00b8d7c838f003c2c041bb801e237a0d9c00f216506c60078bb2835b003c64b41a3801e541a0cfc0171c71066e00788708323003c47440f5801e03d20bcc017155505d600b943e82c3003c9d7415f802e49ba0acc00f2219050e0078314827b003c4434137802e1a22098c0170335049e0078ff4824b003c91a4123801e48b2090c00f244d047e00791388237003c8934119801e442a089c0171f75042e0078e6081fb005c71d40e1801e038207cc00f055d0396007820a81af003c46340d5801e2322045c00f011500b600b802c819f003c46040c9801e22f2054c0170a45029600788d0813b003c4704087801e2362042c00f119901fe00788b680f3003c4584063801e236a030c00f11a5005e0078016809f0c041b84043991e127c27f403d8012286201ac787227900ae07381d3167100a60fe81f9142e1244487402189264d8200fc6fb15b1004e1808e32801f233c03082ad001e0084006802b007a004c551875d0f5e007c0b88bd71ce610b40d68ea0803f00340098539001e0a9c000810b003e2e0c63b8029265e013a00fc03d055a003c00f93b907ea10b402d89b4803f004c03082ad001e0004010800d0056482c580807f0069004e010802b007a3c8a007c02b007a018c5c88161001e018c01e83111721003e006803d00c62e4402180130b6e2f5476280210056003c21685b50b62007c66f8a810eb6205c5be82f50a022f5a031c5b7054e0084006802b001e0ab40858171006e319429c803500c64cbc052843f14624cc466f83b50eb6329c40b80e5195a01e42d8808524a232ca042c08505b60a3c13d40798b6e00ac0108171054e018c9978a31087e25e2031c02b004205c463285b7240e018c06b8079010e0b6c1d48c98810f00ac01081710622319203cc06301aa033c015802102e232ac2db80350b1a481c0068c65006e048408c82a7007a0ab434a8b9f146209f403c8217215a53a46168c9304a214346d486b311fe48e44af4063805600840b88cab0b6e00d42c6920718ca003401b82a700c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2744dc87d3143e395c6b391f50179039e4bc80bd09aa0db206bc4930055033623d802a817b25e40308939016f038405d8000811b1254015c061141e02dc015806d092e2442015c009144e289403080b7005e28ac37381fd000a25e41b68bd51cfa42343fe8a1f011a00aa05bc0bd00c228945078a29266e1fdc40f81fd0012289c04e8b67016e159412d89b90bb20ce43028a1f020e25e4327836d07a6033400081cb01c2066c0af8a20819b02ec26a8938817b01845128a0f14524cdc3fb85d70fea1f8437581fd122201b401a8775211a0ce44fe80e701da287c4dc95230bf22a7c999402b88fa28840308a2503fa289c27987f7103e1fd43f08727122202744dc80bd0bf2124c5078775005e00ac51589790d86431a05ec66300c228940fe8a2709e61fc43e586ed143e177c84690c507ae39dc770800c813b0a3407c408d80ce018478c80e701da29ec4dc900900b2020409882ba8073027401c84d113b100e6046892f01ae00244ea803901de177c7f08958813b035c046892f03ea00e400489d5139602f404e84c7030a276204ec08d125e035c4e580bd007200244ea80ef0112274a046c08d091e274c26a89d901ae052448381f9007200244ea85df013a13ca046c149120e00e400489d50bbe035c07789d7019a123404640cd8012275401c85df09aa27640a4890713a644f404ec7f7103e19e2046c571139100e604e8493001227540178039029212740d14039891e035c4e4890700da00244ea802f13b21b9444089d3011a38f478c8111007203ac07481a503ae12f40aa409d939a00244ea80d713ae027419c80cd139215940fb81ad120e37240369523139e4ae410bd0390f7210020d6c149001212440d641f793ae00244ea80d71362178437f8907029224bc0fa8b670922274a066c09d067200244e680cd1b9203e4057c5f9020e08dc8058e5925e2049c22480af1ec6526c0ef857f13f1077e05482cd03bd03360a4892f03e6123400480cd13a907ce00480f8813b02741fa89d70012275444080d703e6241c0fc81f713a644f401a81e70fea1fdc03485630ac21f8440f895908f6273c7e19019207218843da83bd0bb6431a0fbc48d013907ce24a809c83cf2de427986c3095d03360669008813b275c00489d501ae27240f0809d120d07862b286e903c2209441d92bf21750786393873b0eea074c671409d93ae2724248800913aa02744e94149892205220c2c0ef0c1505260a48495139105e60738f18829307fc0f089d302f2021427a81e70fea019c3f08185254605240ad89c5139e193423583f90019079e26980d71396274c01789d903ce2562066c1a507a624bc0f089d3000a035c4ac80bb03e627341ee89cf0396275c0668f3883e726b486241cb8c8e3f3c0e98088835b00bc0d6892e834724bc4e980d7034627620d6c9d913aa274c06b81a3a1e225620bcc6e7005e2762088c92f13aa3d4c3fb85d701ae044405d8958828b0384000413d81c20d7c00040f1817604f2017c02f09aa13440078979035a0002017c4d509a2003c00081a3127202ec030402789261344013824b004e0d4c02b8a8d072613549b186830d0e0d3401786ef217e0d5434a84c701ca051423e83f3001a07cc1748cdd01e234a45dc8a9d1d5d009e013800502f212740e541f39bc637a45074145892608b2025c145009507962fe81e483cf1b9c76e41dd830209520e5c057069d051602081448383017453c41b980ba4b4a0cec05d253905e624c800482ef133c002415583c209020a7c0371295044e0ed8a6082132d74064408f8a5e023a07fc70b0dbd03ce265800481c714dc6f240d5809238b2067c06d0e81031614084a6813b078405b4093a68e00341fe8ea0810b135424b849100120d440be8093010a0274566800501f20a6c79f86f312b10276042873d06a20d2c0ff8f1b161a0d54004849105d227644eb8005049a27542b2933c810b0fd40e1808502a5024e0c1824d1a51021619c800906aa4a1c1a58085037227a2042c0e70e7a02cc3918087014a018c0428565170d016e0cf8558803f1654633401d94ba0c7c152400580b6001402e801d138d001602d80490972033c002801f08fa031400e805d14320cac04980c5003a16ac5288a4f12924a5c04e4005800a01242168057249a03541ad800d1c5632bc694812f029d035600f800500ae493423380d501c62f049dc8d29025e188423187db25d1038e00f800501aa119c024852b17a210f4221921300022df46948f2d203d035600f800508ce01242168bc317b22dfc84b8bde819f007c23d801f08fa007c23f80cf12ee16ac02e801d018a24ac07180d4819f01744c1801f00ae262c47e89a7019e206c37f896d2a46254a071c1f703ea033a06ac98314d213cc8418f350fe61b042b28829135e061c35140c589a6012200ec0c500ae0074355830c818b031402b86b1061a0072062c0490b86007c2e581cb00ba03e40bc85f7040e016c23e817680b711ec00f401d8092007c268801d00ba01d41ee8218803f007c02d80d4813301744e34089a6da0ee200fc05d01f2007c02d808900ba279a044c08900ae00141288b4500b6012406284d3142e25dc049c8b9021224da044c493003f007c02d805d05b601242168057000a02245a29009253a07b453f823101322aca044c05b00ba4a740bb401f803e) (ReplayFast.packedGroup 6 0x11ec275800500f200040cd9305001a3b146588f250fee207c06a87030c0a066458c40e9922a058c2da8079085a03ac07487df21cd03ae275800503fa0004804819b260a0f4c8278b4517aa00340e58e2f1aae34741fe8fa881d301e40b183f50b6a3f140fe86ed1e4a08a476e8723075a1fcc0e980e901d6391c36185dd0bb61dcc3e28105087610e4295813508162134236416380f207f44318163120616c473e8f5d0fea1fcc47887e10f8a10ec21c840b02ce0fd40b984471cae0f4c1ee88fb1ffa0b7c9ae81d301d203ac29a86c30bba176c2368ecd1c8e04d20b9c07903fa058c4818e7d0fee207c2d886ed256623e20b3c42d02c6240c2d8807903fa39f43f987c50872102c21d87f10f963d7447884eb000a23dc0008e5903364c1447c8ead218a0fec3b7416389aa058603c813d885a04f20acc07502e504d622f87bd082d04161068211050d03ce03a8bae81af2abc02690b0813f1504663408d80c605541c08f391309020e52b82db0d4a2c1a03ac09f00ea020c0468444810701d406b824b013e10b41fa8083011a00347a08b01193218fa06ecc1905ea1a42041c0d700ea0fd404f824b085a00340008f41160201bc06f8f3f15fe0b8203ac0d70106092c04f842d07ea110c0068f41160201d40b08c990ca209f46d940d78496027c2168405080e0fd406b800d005a343c10f854304ca0f0206bc4071a3502f63e88ca0816f373c7198e2d276e0be476c409f813e101403781f3201202f405b802a817b0034000849303ee25e40f280c90a3225ea04fc0e1038601140ac8e87013e09140f982a50da600b412592e301c2003410083f50e0e3d046f484d5061a1f0a03ac00d29ce01d401640b7885a02dc79f811b0e0d02de21694a31d4e028c743407598462c02037c005091a017e02b804103e601bc0bb80751cb2058c000805f01e60bcc113407580ae062a037c07500bf015c1868041800a12340028b5f0d6a017c0f98115033a01d421682db008209146b3800d2206000c5808977005a035a020c07505b60454216805f03e6015c006806f16020104679406f80ae0104926405f800a123c0f98299267607040378057271a07a43ea836314ae003402f80bd2a2101be02b89f880bf07049c6800500ae07a453d87d502ae04741b18003000211a426482088083001424784790922070451b800302ad00b60068d1f049e346c294802d18ca49cc02083f521aa159402c930502d2060c81f8af91a3101066328d1f049e346c016806f00be010468e8daf0b6230746268f1680df093c12582648083093c0208d1a80bf49cc02b903f039901060cb8f8c805b003468f824f1a3614a4632802d1e421eb43d488170f82017c020805719e501066328d1f1e421ea43e0824f1a3614a468e80410d3a0bfc9ab8290805b093c02283f5000601640509305005a060c24b847f02fe09943188b61020a04d2020c0410a5601bc79087ad102e1ea43e0805f03ee092c05b8db301be070c000406f80de32c463281f704fe00046328a7505b631348cd81f702ba28c2037ccb3196210b490389b524e6319406e81c3189a01bc649405f85f2128c33285668083093c657804100ae00146e68479091a00f40018d1b16c241ec7c9850b032610b42434041849e38c429a8caf0082346c099805f012b4d1c210405f800601641fa9305014205a453280768083093c65780411c6214d479087b10ebe025468d8133044a017ca20842d25c50256762927302ce036c04a416780be10b4753811b008a03ea02fc24b01b6093c02f4095839e36bc04a9207085e059a0e7c3cd24c2073c3d583c51a2d08de5018d1c84630a640f940519aae01443868e2e845b03f4561418f831e046c115c30d043b0bcc01c418f87ea10b40c78994843334ec6df84771b85063e21683f51b5200345808c651722343c0c78d1e80bb017406b421786063eaa109ca1d0b6600f2103c28d03e5080608a817701c103362ef84128013002406640af801202ba0fbc009130507d6004915683db002411d41eb801224a2084c00902110786004820683af002440241b9801207b20d6c009265906a6004917e8347002483441278012049a0c6c0090df5021e0048086830b00244a04155801229120a8c0091235043654987ab10221ec438e87a71c9210d4297833f154a4184981810d1fdd052664285ed1a4d04466a283651aa5039e1c080e682030c8c58d40f9a9de2e3207bcc0b05d62f8a076c4e30059039e013896281af0014247807500ae03dc938405d8132001402e8003085603e2066c1a10416048483481a9038902f621681eb022902de679827f042643cc000409d86023232046c48d000901ae26483a880c310d4000402b8056131c015808d0ef206e450f806b144201840c683d5091a283a046c08d145228ac371806b144200ac2758061144e027449c8153031a02dc507822b103a159403681e1143e080410b8339111208dc1e98101251d02de246802a813b01840d280b712f10236247802a80d711e4015c009011a00ac06b8a28805724440668a2102a22894030802b144e1bb40fe84f50fee175c3f887cb0fea1e3c3f08737013a0fd43319039017a27bc4fe918920360c64441804d081a42dc035812d20560efc7a240bd813a26e411b80e700c2289448880cd1442289c37681fd09ea1fd43f0903907a6)) (q (ReplayFast.packedGroup 6 0x2a24547825d29aa00641844013809e0024009804901520d4c128811d03aa046403280ab06c609ac28a851d05b245ac3e680028157002486d80a9809e01240548251023a01940a1804f1f5613547ce40a98026092c05540a18026012403380a101520944055c01b0012013c0f9829d0156535453940ab8012013c0f9829d0d5a29ca054c0a1014f09340b040a1801201bc16d83530142539c017800d146205c40748151123e29d48a840a180120d4c024806704a207cc14e85770afa0284027836313d6006600c85a5026e4e02050d0db0011027694c800280ef04740508076811b0124128404f809e018e125822a80ab029c055404f845607cc004801300de0934339866f06a60d34054846505d200e2004c04f001208aa00bc06f0e0d0026027806300aa00240f9806f00923e0412881ad002e0a9436b903f1e7e3d8401c81c3036651f200bc04f0012018c024814304a206b454581f3053a0d8c861826b05ae0e7c00b404f8026013c02a8009049a02141a8808b00360d440f9829b271e27a2045c0830071018e02780550012004c031824d010a0d4401c83a90107324c67e83010369018e0318055001207cc009806f009208ac1d483a7278a022c1b18d67054a00345188f3f29ce038407a842d21b2020a045c3090751020e7c9913280c701bc26981eb0106373c6588ec51c6619f406a404f80aa0024009838102aa022c027818700c63bcc0a98a83033e020c1ad8f34811702141a8808a809f135402a80091de2013c01c8ef726b6456a045c04f0071020e004806f03d62f52039c06f02d90156004805500e601bc007809080e70154004806f17aa018e0aa85b3149101661cc803880ab004c031806d1239006e037899906b6034a008c04922d628dc333801b15ee239a004c00900e6016402a811d0022092c0f9806f0092005c000900906c6037c234820a801301cc02c8055023a00441258009002e0d8c1cd813c801307cc039805900aa0474008824f049601bc02483a706c6098c004823f0a7a077a004c24b00de0024a11407380b2015408e806580de3cfa02ac0110256004402c81f300de3cfc14d801706d229ea00bc001074e131c0c8808d1285004612780130022015400b807b049607cc03780491e7e049c001829b02be2d8200bc1ff010201ec0b481a5049607cc0378049005a049c92d800322062d8481f851502b6430c00b83351461015602c839901b600e2008c24f0026000c02c801300aa0044039839900720e7408c81d5049607cc037808b21b20194041814a81170e6401c839d00de01246b383630086134c0f54073823a0464127824b00de01240018073183209ac28a812707dd01ce02484d5024e01961e990dd03464dac09081630389015602c81d503e6022c08180551599016e03780391b92003444984ef19e1016600f804500b204ac0f9806f0e0e03ec14d805a80b3007c9828059049e000c009405180f6020453d813124fe059a027c38f1285007e0378c3a8027286c247806f0092007c26a8213009e09341258013172a331c69190a900b9004e50d801f09aa013c1a9824b049a00e4109821b00a2286c02783530072007c26a821300de004a028c06f00922e0465a805d18e1013e00f84d5042606940378051049e01940398c8d1bae013c6e94073803e1354109806f1c66007c0d284d504260144127806f004e01942af807317024c945e240738a6e07cc146806f0092248c3aa8e4100e631c40b8924f0c4901ce01e804d249208cc2a38b79142d0196037802700922e546638cf918d201340b8807280a3286c00f804904a201441868a1b092e019400f8a1b09aa0124128805107320b6c109806f023a087c04e90950ff6490c787875d034e458c3d7811121d6352a04ec2db00de2dd47718e1103562c02032c01f09aa084c0378d2318d201bc67c8049198e38cca8f880b0f5e3c84685405189aa084c0378039253e010c02884971f56047406e8d1c80a334046da82f51925007e00f824b049e0144095821f005e04ac03780490426019416d830d110a2dd40d384df2486342a032c0270071014621681c70289007e00f824d0456007c50d805103e609340a1802f074e0b24032822080a3007c126806f0072295c7ce8da929cd009e0a48cf9013a375a00fca1b00de0124128835506a607cc01c80e7051a009c1d483a102e6007c0288992803f00e401e85b5003e134409d401fa37a007a0b9ca1b01ce07cc1468027075200f40b985b5063505ce0378c39007205cc02e8b951c660c045c04173807201bc0248cc71aba0c04638405d83e60a342a290ae804f01bc02480271bda2ed41098d011a822db43b08aae809305dc2468177098e05cc118804900b905ce118817282ef08c4002817380923cfa0b3c30505ba00e2054cba504ee0ff466d8ded1b1209bc68a4049848608ac0e180e103e60a6411c81e1048e090c024844329fa050c1b380a905924ce2054c5a90a7a02a20a1c30902790126024843d009210fc91e8f3e8093090c02481430455012691e80491e7d058e37285b31c9d04ae03a812a82c340fc01c413d94ae00e209ac30d007103a60748150820b1b941ca8eab1046212c7a740e980f204f407484c9123103ae000811b1bdd03a603c80e9017e23d2074c1f302c603a42da80791f8a244a074c1630b6a05840d2842d01d2) (q (ReplayFast.packedGroup 6 0x1d412881f307ea046c2168b0110860b6c1d4803300460f244cc402384e60124696401f80ea00741fa8bb5003e008c08d842d00522c02019c11b01b203440db94e91c4a0a6c1168a76805301d400e8bb505b601bc0698b7d02ba0bac5d4402384fe000200fc0751721007600e806f24b6012403a838103e60a3400680730066114400f827d00f9007e6ab8d1d19622abc17d916c803b007403a8403049a063c000401d870201bc0598c3a802b009c00a401b801207ca00bc11b18990056580800c802700540f98009092a004a00ac0170176006c49f8017017e02ec05c80b5002a04940f9800900ea01bc249847b030a21ac4378943127a00d40f390190ac21cd47e180690ac604bc0718e63018e16b4685401783e6002400a801700ea01fc060804904a202cc0f9800907ea0a340379441007e441c0c4401b83e612340044017816607cc00483f5051a01bc024824d080603cc94186b91d8a08649058cc112ad00560b480b303e6002403a83f5051a012419c82510b0a082400a8123238e07c403f80c3002e49a4015401780de01240d3888f02de306a00ac1f300120ce402482510b0a08242bc857f016601bc89b80bb068225d48e38ef8802701e405d88ec802301bc02481fa8013004c0048017049a0c32004c013002200243318015049a2a2c31c801300220074095801501c210b407a82db0052426c7748312802b004400e812b0052005414d801a802b004400e812b01ea00a40378049002a359c44590d905490056008801d0216028c712801302560124128835101c206cc07a80090cc600a400a801f0942131c9d681ef09f6014a00fc47901ca07bc1b4874e802b00f400a401d83860042009c011014e005c08d93390022029c0e18016802301940088039002600243318a8b035a093410e8a57053a01241b182d704d5004600f80650012198c0098a8b035a093c126802902864d6c135802305b2004403791330002459c1d7800c8027007402a802906b600e4014800900aa15940328013002e198c0378ea1007e016c92684eb098e07d40a983a8803b00a400480550aca0194009806f1a521994926835102a20074048405580ca004c014806f00a9016e014800305b6019414e80170012198c02d94d507520e8c0c683690dbe167c23781ff0941016e268802a803b15940368086802f007400b405585ce536a01ec471000500ce037803280530024331805b007a01bc03b8063014a00a40f380551c5d018e038803d00c6084c2da8a0f098e00f40528a11142e03bc04484d70361018e004866300b601c403b803d00de01ac27584c7143a02945088029113e373c05980631e7d022e1a8803880ef0024126855f007a01bc03b40718012198c02d803d00de01c42af824d00ef029401481e71b9e015602a8a1680e339640248d67003a0e04004866300b600f4052802900e213ac0f3806b042616d48668a0f126e10640788a1480e301246b380090cc6016c0378a1700c6131c1098dce80d7157c146804900d6092c0388d67003a018c1c08253007a029479287f10fe61e5c3b98289036201dc3f68a1c80ef094c1cf839d09861af401c4071807a00242b086e90cc601bc024823717aa355c06b8aaf009a05a43b384a10f6e1c54233905500e2393c508406b8012198c02d806f1b9d018e0318a17003a0d44263806b09920e9a035c4c707020e640d08a1d042600f400480a5126e06c43a3889f020a284420c802a80c7007450b84c700d5016e14680b0803b00740b4801305360a34004805b13d20d440be8181040a00e41728063010a022c2b281a880c701242288063176a324c06b8d3105d632fa031cae907062d34500405b8026023202ac4c70425007600e801e808701bc024899d197d0076009808d00b60d1c01c801d06460ba200ec29b00260234021805b068e015401c829d0012198c031801d05d1018e263834703b613ec43d8e9b0201015614d80090cc6012402a405b80860a6c009808d051a0024331806f00920d5c16d806300ee003402d8afb1a362e4468e807d8282330a02dc0090cc6016c0e481ef037e039203bc36f0615018e00486630536004c046835705b6010c13180a3053a131ca44830b02520b1c164807700c6016c24184d901fd01de16384c7040612dc2668b4d09ee066c9c48b1a80c7084c03780e11172210202dc06f01f1010e05180b3053a01bc771826b0a2a010c2638479013a1314109941901d5010e00486630536004c046804306ae028c135851d0616044c2ac80e516a1010e14d8013011a00243318049068e010c263805589422c5c0b2855901c9010e01c806f08a6317c6f68bb502720ff4109401380c6015414d80130142010c135851d028e092c004866303aa056416c81428087028400980551fe6092c14e829b0012198c0378399032a0d8c0a6839d007229ec03b818d02b201f4021805b0425028626480138496004c01c8f9d14ad004e02a824b05360024331804900261b2c050912d04d629ec1cd8363029a063419884fb08f22a6a050c2630d660e9a009c3d100aa3fcc125829d0012198c037807d0002037c001810e8013004c24b8008809f01bc5b5401980de0242009c0090142004c1278019009e08f4127806f01a5013e0f9806f053a034a00cc013049e028412680090afa15dc0f9804f00de223c338866d053a) (ReplayFast.packedGroup 6 0xfe16580ec807b33843bb885d086a390a01dd1e50047092c009800900461ce44bb4031898e00d2011c023002634740068013004e2e440098cfd1a3e1a740188a3a804f004c68d40018026003467e800118ca0314a59402380720c0c1c083f50026032c006401f82d20422009c013004e050a009c0090046004c00f805717020034719803b007d008e01e824d05b6003457d8023085a00f4013830b0236003402b82db07fa0252011c0230079004e0068013007700f4013830b007a0b6c01d403f803e3a848b04013803e093401f801317860ebc5b94013849a00f416d80570012004c9a38fe4802700f412680410012090c16d801f08a247443aa87830a66015c0138c471a920fa46ce804d06b204b428f8e0103e63b8c1468012808332841d78bec807f010c00f80571d4200f401f82db003e11448e8875d0f5e0102021c03f0486093401e82db003e11448e8875d0f5e1d5472081f3051a2abc02183fd211e4c940ec40439c82007c288403f848600f416d801f08a247443ae87af0eaa390402b81f3051a2df45578c6d112a423a01ec039004e32a200ac0490029009e01f8027007a093410e4009801207ca01fc03d049a009c186403d83e6002401f8039004e00f2004c007001100fe0f98027007e0d441a38353003e0b6c194805706720fd40048035098e07b42748339001200d4215829b06f2010c238846f03de13ec23240438c5613dc232403f804e08aa01ec03d1ee622aa01ec01f246e020a013c027007e046c2168043008a00f40038f40808b006c4bb4043804e00fc181824d0072046c21680571d8a007c22883f50036337c3ae87af003e04cc9dc8041952e003201fc16105b6009c006803b94ea10b408d4027804e0fd401d803e804f009c00d8f73007d009e013801b007e0c0c01c824d00ae01041fe81328083007c750826c807f009c01f803d87ea0c0c01c803d000e090c0208a91049a02f201fc0270036093401f40419a9a0c04636403f804e0c0c01c80bd003e114401e824300820c0401f8d4c80830c0c01c8243017a00f4636801f08a200fe02682070bfd00f600f8b7b06022f1a013c00d004e0fd401dc0071ee5009e01d8c8500be009a01dc03b007a00142638098807b003400f84511d8a088c3ae87af007a01848bd403d803e1c0a01dc041003e02340d7800d003e0234049826c806b078c019401f80ea092c00f8039037600d408e8045023e29ec12781f30036041c568800312ed00d6125801f00be00e46428027804e32340068301075e30da00fc24b003d00ce2b681f6803f01d400f402580361e4200fc0250922093c012801f091e131c08a925b05b6095c10f82230eaa390400d802b00661e44941403383e60a34015824504ae131c08a830f13c6535c9a34029803625e2012c01f0d8e093c16d801b053e1d6c40b8001001a001492d826d075e02dc4da402385b60c4200fc2db022d004e7088013188d0076685809f1a45006606488f512ee261c0678980802b06e43c84013908a35da005c1f70f22260406480af1e4a465c4bd4007800e003c005401189a20382005c00709aa004c000400783e60a34037807507ea001c201824d2012063c7628011001600540378049001a000413f818908ee343a00ac075000e100c126818f0031002e0378ec503e60a3402480150015004603789f28017331c5ca8d130b4611dc685400780de001c68e800b000e01bc03a801d03e60a341fa925b00220094011801f1c22316401d8b01017e4922012c075000e01bc1fa8bc51c664c945c0401f80de496c0f9828d00462abc00f876700523122011c06f0092008a00fc1f3051a3e8c006401180de37b45da8011187d002e003804900ea00740f9828d00de0fd492d800b1bda2ed46ef8d41006a2aba005c3f500ea012403781f3051a0074003800b003e008e6a58c71264a357200fc0750092094422883f500de07cc146801d000e002c92d8495003e384465a93251c69007e08d842d03e60a340378545003e2f1458083cd07820b6c3d3866321f60d5a00fc11b085a07cc146806f155e01743b38e410cc61ebc3aa884304460b6c65183a907460d5c16581bd01b20092005d25b1a02348c6638d0b172a046c557842d08b5001e006801d03e60a34024801f0046001c6f68141197d001e011801f00de4974024807504a207cc14683f5000e01340a0800b05360a7401e83a907465354019819514ee300c1879307029d00f61818d2518ce012c673400b83e60a3400f83f5009201d41288023000e0504026806f24ba2dd408d8c67085a210c3d38e41045e0c3c692804b19ce0c0c7bc400780de49740f9828d0092331401e811b18b610b442187a70f62392439980431976001c181803e800f163c0598abb006e0ea41d181a506b2097c003800b0136025c993813f03f205ac26d404398b6085c01fccbd0096332201ec06f00922fc40d38013152606943d88733007a0c0c6648c5b0fd632f201ec27900922aec19c8fab197a316c0478cc88047007c024801d03e60a341fa827f04e6008c01e803f0282302402182db1f5603da021c1f3051a0504037804907ea278c580403f95f600ee0378b7505b63eac01d82eb009d00f66f681410085008e00f8049003a07cc14683f5004637b40a08c93264a350a01ac76700531ebc12c4023803e00dc037925d0092)))) (q (q (ReplayFast.packedGroup 4 0xe41358ee30a2a027201ec1f700a600f40648179130100e643f81f2805b471401c400b801607ca009c0130059014e1768038809f07440f9404d946e07ca025d52303e501266b381f2808f2b1c0f94043a39207ca020c013226500fe1608038807b0a940f9403b802633da019c29b03e500c60098b888047004c661401d802633e200cc0131a1d005e0098b908023004c67940018022000400e84d5002e006c19c848f0031007600b800100360ce401a84c90021005e008808500020112008c013002e004401182db01ce33f2008c0110002006c19c80310026008c0208017805e00ea008c0010672125c2488235003600ca007c0130b450006125800109a6008c00b800109a6001c00985a312f10006000802305b6003c0088042801f0b6c00783a88003004c01182db07ea090c01e80071ef20c3c2d18001003900f6009800700460b6c12183f5007a0ac47ce8047092a01242d18409027607742228f7909a20c841d294b9015a00fa024c01316d22ddc62d8c6918ce2f846308c5d021a12b201ec02305b6011c24a803d07524e3c0f9848d07420a6c14e826101ca1a1c0f780fd14ed00f65b4800707ea004c16d8bf519c21ddc42e803d15261a543d383a51c922c4201ec013007a2fd2021c01312c633f2020d1cb19f90076009801d1729) (ReplayFast.packedGroup 3 0xfd4013800703ee2604128855f0016008c0668e76803b124c00dc02d098e008400d81f7004e00940188215003e2a2c3b6801d0b621314015401f8036094401d81b912ee007c0eb40258042009c0ab8015004a09445458041009611d4333804d007e3d1a016c021003600d4012804b09410086247801b03c600844bb80c9130207dc37682470abe13cc73b87f10d8217643cb8221026a0e0447a8973009e27ea010c027008a09440108bbc804f01d400d8977049e009c00d81f70aca2614247824f005e006c01681f7023207541228067026a050c01e805900720b6406489810a3a1bb4846826b009225ea01cc02d0086)) (q (ReplayFast.packedGroup 2 0x22c10781f7130239dc2ec8053008d000e0038495000e124402280070116000c23f884e8007011400280130006003c003808b001613440144003800e11fc001400b800e05ec03d8081006629ec2de817500a1000e0268002800f002c81f80070017015c000c24d0001001e00d848d0022007400a81e30036) (q (ReplayFast.packedGroup 1 0x5a400483f50806005c0118019001a0d14598803721610026005802f0011002e001824f000e022c779859700820112004c0090006091c127855f000e) (ReplayFast.packedGroup 0 0x1c2488005000240fc00384910006091c1278207000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32558 : (runProg 6 (evenMask 217) (s32558,get4 s32558 0) p32558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h40 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z5653 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6911 u82 82) u105 105),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2870,(R Z7745 u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4377 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1096,(R Z5990 u98 98),Z1096,Z1096⟩,⟨(R u108 Z2273 108),(R (R Z7097 u74 74) u98 98),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z341 79),(R Z4950 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1308,Z6438,Z1308,Z1308⟩,⟨(R u49 Z2511 49),(R Z7246 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3319⟩,⟨⟨(R u108 Z610 108),(R (R (R Z5369 u32 32) u86 86) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1500,(R Z6746 u74 74),Z1500,Z1500⟩,⟨(R u84 Z2691 84),(R (R Z7461 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R (R Z5719 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1912,(R (R Z6939 u40 40) u104 104),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z7795 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4540 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1165 88),(R (R Z6075 u40 40) u104 104),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2293 108),(R (R Z7134 u74 74) u98 98),(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u88 Z393 88),Z5017,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1370,Z6526,Z1370,Z1370⟩,⟨(R u113 Z2536 113),(R (R Z7281 u82 82) u105 105),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩,⟨⟨(R u79 Z660 79),(R Z5406 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6786 u40 40) u104 104),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2739 113),(R (R Z7596 u98 98) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5748 u32 32) u96 96),Z969,Z969⟩,⟨Z1960,(R Z6991 u122 122),Z1960,Z1960⟩,Z3018⟩,⟨⟨Z264,(R Z4795 u86 86),Z264,Z264⟩,⟨Z1262,(R Z6186 u82 82),Z1262,Z1262⟩,⟨(R u110 Z2383 110),(R Z7179 u82 82),(R u110 Z2383 110),(R u110 Z2383 110)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z482 u42 42),(R (R Z5145 u32 32) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,(R (R Z6603 u40 40) u104 104),Z1410,Z1410⟩,⟨(R u49 Z2595 49),Z7351,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3454⟩,⟨⟨(R u110 Z713 110),(R (R Z5463 u32 32) u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6842 u98 98) u105 105),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2782,(R (R Z7653 u40 40) u104 104),Z2782,Z2782⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4008 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z5829,Z1063,Z1063⟩,⟨(R Z2104 u42 42),(R (R (R Z7043 u74 74) u82 82) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3068⟩,⟨⟨(R Z297 u86 86),Z4864,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1291,Z6298,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7217 u82 82) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264⟩,⟨⟨(R u79 Z555 79),(R Z5334 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z6670 u105 105) u122 122),Z1471,Z1471⟩,⟨Z2652,(R Z7422 u122 122),Z2652,Z2652⟩,Z3498⟩,⟨⟨(R u79 Z747 79),Z5548,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,(R (R Z6884 u74 74) u82 82),Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R (R Z7696 u98 98) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R (R Z5660 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6917,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7752 u40 40) u98 98) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4470 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1100 u24 24),(R (R Z6003 u40 40) u104 104),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2277 108),(R Z7105 u74 74),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u127 Z3162 127)⟩,⟨⟨Z349,(R (R Z4980 u32 32) u96 96),Z349,Z349⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R Z6454 u98 98),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2524 49),(R (R Z7254 u82 82) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩,⟨⟨(R u15 Z621 15),(R Z5373 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z6752 u82 82),Z1508,Z1508⟩,⟨Z2700,Z7486,Z2700,Z2700⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R (R Z5723 u32 32) u96 96),Z934,Z934⟩,⟨Z1922,Z6971,Z1922,Z1922⟩,⟨(R u49 Z2932 49),Z7815,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4548 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6098 u122 122),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u110 Z2329 110),(R (R Z7144 u74 74) u122 122),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u1 Z408 1),Z5055,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R (R Z6542 u40 40) u98 98) u104 104),Z1382,Z1382⟩,⟨(R u49 Z2543 49),Z7296,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩,⟨⟨Z677,(R Z5414 u86 86),Z677,Z677⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z6811 u40 40) u104 104),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2750,(R (R (R Z7617 u40 40) u104 104) u122 122),Z2750,Z2750⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R u84 Z1004 84),(R (R Z5752 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2001 u40 40),(R Z6999 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3025 63)⟩,⟨⟨Z270,Z4816,Z270,Z270⟩,⟨Z1268,(R Z6202 u82 82),Z1268,Z1268⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z7187 u82 82) u122 122),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,(R u127 Z3248 127)⟩,⟨⟨Z512,Z5153,Z512,Z512⟩,⟨Z1423,(R (R (R Z6630 u40 40) u104 104) u105 105),Z1423,Z1423⟩,⟨(R u49 Z2610 49),(R Z7359 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3460⟩,⟨⟨(R u15 Z728 15),(R (R Z5532 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u42 42),(R (R Z6849 u40 40) u104 104),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2793,Z7665,Z2793,Z2793⟩,Z3677⟩⟩,⟨⟨⟨Z146,(R (R Z4080 u32 32) u96 96),Z146,Z146⟩,⟨(R Z1072 u86 86),Z5870,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),(R (R Z7051 u74 74) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z302 15),Z4899,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1295,Z6314,Z1295,Z1295⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7225 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z565,(R Z5339 u86 86),Z565,Z565⟩,⟨Z1481,(R Z6713 u74 74),Z1481,Z1481⟩,⟨(R Z2669 u20 20),(R Z7434 u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3506⟩,⟨⟨(R u79 Z751 79),(R (R Z5587 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1811,(R (R Z6891 u74 74) u98 98),Z1811,Z1811⟩,⟨Z2829,(R (R Z7705 u40 40) u104 104),Z2829,Z2829⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5709 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1879,(R (R Z6925 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u88 Z2892 88),(R Z7766 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4518 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1148,(R Z6026 u122 122),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z7118 u74 74) u98 98),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5003 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R Z6470 u105 105),Z1343,Z1343⟩,⟨(R u113 Z2528 113),(R Z7262 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3351⟩,⟨⟨(R u79 Z645 79),(R Z5381 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1518,Z1518⟩,⟨(R u49 Z2713 49),(R (R Z7581 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R (R Z5731 u32 32) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1931,(R (R Z6975 u40 40) u104 104),Z1931,Z1931⟩,⟨Z2966,(R (R (R Z7831 u40 40) u104 104) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z244,(R (R Z4740 u32 32) u96 96),Z244,Z244⟩,⟨Z1235,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1235,Z1235⟩,⟨(R Z2347 u105 105),(R (R (R Z7156 u40 40) u74 74) u104 104),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3218⟩,⟨⟨(R u1 Z424 1),(R (R Z5116 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R Z6562 u98 98),Z1389,Z1389⟩,⟨(R u49 Z2547 49),Z7321,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3418⟩,⟨⟨(R Z694 u46 46),(R (R Z5420 u32 32) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6829 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,(R Z7633 u98 98),Z2767,Z2767⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5785,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2024 u104 104),(R (R (R Z7016 u40 40) u104 104) u105 105),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3049 127)⟩,⟨⟨Z282,(R (R Z4849 u32 32) u96 96),Z282,Z282⟩,⟨Z1282,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1282,Z1282⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z7192 u82 82) u98 98),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),(R Z5319 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1434 84),(R (R Z6642 u40 40) u104 104),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2624 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3465⟩,⟨⟨(R u15 Z732 15),(R (R Z5537 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),(R (R (R Z6863 u40 40) u104 104) u105 105),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2802 u86 86),(R (R (R Z7672 u40 40) u104 104) u122 122),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3684⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4148 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z5943,Z1082,Z1082⟩,⟨(R u108 Z2224 108),(R Z7066 u74 74),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u15 Z315 15),(R Z4937 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1299,Z6342,Z1299,Z1299⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z7229 u82 82),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u127 Z3292 127)⟩,⟨⟨Z579,(R Z5351 u86 86),Z579,Z579⟩,⟨Z1491,(R (R Z6724 u40 40) u104 104),Z1491,Z1491⟩,⟨(R Z2673 u20 20),(R Z7443 u122 122),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3525⟩,⟨⟨Z758,(R (R Z5600 u32 32) u96 96),Z758,Z758⟩,⟨Z1815,(R Z6901 u82 82),Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R (R (R Z7717 u40 40) u104 104) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5714 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,Z6934,Z1899,Z1899⟩,⟨(R Z2906 u104 104),(R (R Z7779 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4532 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),Z6050,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2285 108),(R (R Z7127 u74 74) u122 122),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3188⟩,⟨⟨(R u88 Z382 88),(R (R Z5008 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,(R Z6494 u98 98),Z1364,Z1364⟩,⟨(R u113 Z2532 113),(R (R (R (R Z7272 u40 40) u82 82) u104 104) u105 105),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩,⟨⟨(R u79 Z656 79),(R Z5387 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1532,(R (R Z6772 u40 40) u104 104),Z1532,Z1532⟩,⟨(R u113 Z2731 113),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R (R Z5743 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6982 u98 98),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R Z2988 u42 42)⟩,⟨⟨Z259,Z4758,Z259,Z259⟩,⟨Z1248,(R (R Z6166 u74 74) u122 122),Z1248,Z1248⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z7172 u74 74) u122 122),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R (R Z5139 u32 32) u96 96),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1394,(R Z6578 u105 105),Z1394,Z1394⟩,⟨(R u49 Z2551 49),(R (R Z7336 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3437⟩,⟨⟨(R u110 Z706 110),(R (R Z5455 u32 32) u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1659,Z6837,Z1659,Z1659⟩,⟨Z2775,(R Z7644 u98 98),Z2775,Z2775⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1045,Z5813,Z1045,Z1045⟩,⟨Z2029,Z7034,Z2029,Z2029⟩,(R u127 Z3057 127)⟩,⟨⟨Z291,(R (R Z4856 u32 32) u96 96),Z291,Z291⟩,⟨Z1287,(R (R Z6230 u82 82) u122 122),Z1287,Z1287⟩,⟨(R u110 Z2398 110),(R (R Z7196 u82 82) u105 105),(R u110 Z2398 110),(R u110 Z2398 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5329 u32 32) u86 86) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R (R (R Z6650 u40 40) u104 104) u122 122),Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R (R Z5541 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z6871 u105 105),Z1788,Z1788⟩,⟨Z2806,(R Z7688 u98 98),Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4278 u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1086,(R Z5962 u82 82),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7079 u74 74),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z328 79),(R Z4944 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R Z6410 u98 98),Z1304,Z1304⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z7236 u82 82),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5364 u32 32) u86 86) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1495,(R Z6735 u74 74),Z1495,Z1495⟩,⟨(R u84 Z2683 84),(R Z7451 u98 98),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3533⟩,⟨⟨(R u15 Z763 15),(R (R Z5606 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R Z6906 u82 82),Z1822,Z1822⟩,⟨(R u127 Z2852 127),(R (R (R Z7734 u40 40) u98 98) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z5654 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1852 108),(R Z6914 u82 82),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2880 u40 40),(R Z7746 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4378 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1097 u24 24),Z5994,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 Z2274 108),(R Z7098 u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z343 79),(R Z4951 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1315,Z6442,Z1315,Z1315⟩,⟨(R u49 Z2514 49),(R (R Z7247 u82 82) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨(R u108 Z611 108),(R (R (R Z5370 u32 32) u86 86) u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1505,(R (R Z6747 u74 74) u122 122),Z1505,Z1505⟩,⟨(R u84 Z2692 84),(R (R Z7471 u40 40) u104 104),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R (R Z5720 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1918,Z6943,Z1918,Z1918⟩,⟨(R u49 Z2921 49),(R (R Z7800 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4542 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R Z6078 u105 105),Z1171,Z1171⟩,⟨Z2295,(R (R Z7135 u74 74) u98 98),Z2295,Z2295⟩,(R Z3201 u46 46)⟩,⟨⟨(R u88 Z396 88),Z5018,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1371,(R Z6530 u122 122),Z1371,Z1371⟩,⟨(R u113 Z2540 113),(R Z7290 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3395⟩,⟨⟨Z669,(R Z5408 u86 86),Z669,Z669⟩,⟨(R (R Z1548 u86 86) u96 96),Z6790,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),(R (R Z7598 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5749 u32 32) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u110 Z1970 110),(R (R (R Z6994 u40 40) u98 98) u104 104),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u63 Z3019 63)⟩,⟨⟨Z267,(R Z4797 u86 86),Z267,Z267⟩,⟨Z1264,(R Z6190 u82 82),Z1264,Z1264⟩,⟨(R u110 Z2384 110),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z483 u42 42),(R (R Z5146 u32 32) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6618,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u49 Z2597 49),(R Z7352 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3455⟩,⟨⟨(R u110 Z717 110),Z5504,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6845 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2787,Z7658,Z2787,Z2787⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4057 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,Z5832,Z1064,Z1064⟩,⟨(R Z2107 u42 42),(R (R Z7044 u74 74) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3071⟩,⟨⟨(R Z298 u86 86),Z4878,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1292,Z6302,Z1292,Z1292⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7218 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),(R Z5335 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,Z6702,Z1478,Z1478⟩,⟨Z2658,Z7423,Z2658,Z2658⟩,Z3500⟩,⟨⟨(R u79 Z748 79),Z5555,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z6885 u74 74),Z1808,Z1808⟩,⟨(R u63 Z2820 63),(R (R Z7698 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u96 96),(R (R Z5661 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1871,Z6919,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z189,(R (R Z4472 u32 32) u96 96),Z189,Z189⟩,⟨(R Z1102 u24 24),(R Z6006 u105 105),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2278 108),(R (R Z7106 u74 74) u122 122),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z353,(R (R Z4991 u32 32) u96 96),Z353,Z353⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z6458,(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u113 Z2525 113),(R (R Z7255 u82 82) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3325⟩,⟨⟨(R u15 Z622 15),(R Z5378 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z6753 u82 82),Z1509,Z1509⟩,⟨(R u49 Z2701 49),Z7567,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R Z5724 u32 32) u96 96),Z935,Z935⟩,⟨Z1923,(R Z6972 u98 98),Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R (R (R Z7820 u40 40) u104 104) u105 105),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4550 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R (R Z6102 u74 74) u82 82),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u110 Z2330 110),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3212⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1383,(R (R (R Z6543 u40 40) u98 98) u104 104),Z1383,Z1383⟩,⟨(R u49 Z2544 49),(R Z7297 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3413⟩,⟨⟨Z682,(R Z5415 u86 86),Z682,Z682⟩,⟨Z1553,(R Z6817 u122 122),Z1553,Z1553⟩,⟨Z2753,Z7630,Z2753,Z2753⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5758,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2002 u40 40),(R (R Z7002 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3035 63)⟩,⟨⟨Z272,Z4817,Z272,Z272⟩,⟨Z1273,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1273,Z1273⟩,⟨(R u110 Z2388 110),(R Z7189 u82 82),(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z513 15),Z5188,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z1428 84),(R (R (R Z6631 u40 40) u104 104) u105 105),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2621 113),(R Z7360 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3462⟩,⟨⟨(R u15 Z729 15),(R (R Z5533 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1734 u42 42),Z6854,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2796,(R (R (R Z7667 u40 40) u104 104) u105 105),Z2796,Z2796⟩,Z3680⟩⟩,⟨⟨⟨Z152,(R (R Z4145 u32 32) u96 96),Z152,Z152⟩,⟨(R Z1074 u86 86),Z5872,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),(R (R (R Z7052 u74 74) u82 82) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z305 15),Z4908,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1296,(R (R Z6322 u40 40) u104 104),Z1296,Z1296⟩,⟨Z2454,(R (R Z7226 u82 82) u122 122),Z2454,Z2454⟩,(R u63 Z3270 63)⟩,⟨⟨Z567,(R (R (R Z5341 u32 32) u86 86) u96 96),Z567,Z567⟩,⟨Z1482,(R Z6714 u82 82),Z1482,Z1482⟩,⟨(R Z2670 u20 20),(R (R Z7437 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),Z5589,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,(R (R (R Z6894 u40 40) u74 74) u104 104),Z1812,Z1812⟩,⟨(R u127 Z2834 127),(R Z7711 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5711 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z6930,Z1893,Z1893⟩,⟨(R u88 Z2898 88),(R (R Z7767 u98 98) u122 122),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4520 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),(R Z6030 u74 74),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R (R Z7121 u40 40) u74 74) u104 104),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3175⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5004 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1350,Z6482,Z1350,Z1350⟩,⟨(R u113 Z2529 113),(R Z7263 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),(R Z5382 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R Z6761 u82 82),Z1519,Z1519⟩,⟨(R u49 Z2718 49),Z7585,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5739 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1934,Z6979,Z1934,Z1934⟩,⟨Z2978,(R (R (R Z7832 u40 40) u104 104) u122 122),Z2978,Z2978⟩⟩,⟨⟨Z247,Z4745,Z247,Z247⟩,⟨Z1236,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1236,Z1236⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,(R u110 Z3219 110)⟩,⟨⟨(R u1 Z426 1),Z5121,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z6566 u98 98) u122 122),Z1390,Z1390⟩,⟨(R u49 Z2548 49),(R Z7322 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3420⟩,⟨⟨(R Z695 u46 46),Z5421,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6830,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R (R Z7636 u40 40) u104 104),Z2768,Z2768⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z5787,Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R (R Z7019 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3050 127)⟩,⟨⟨Z284,(R (R Z4850 u32 32) u96 96),Z284,Z284⟩,⟨Z1283,(R (R Z6210 u82 82) u105 105),Z1283,Z1283⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z7193 u82 82),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z531 15),(R Z5323 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1435 84),(R (R Z6643 u40 40) u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2632 113),Z7375,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3467⟩,⟨⟨(R u15 Z735 15),(R (R Z5538 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z6866 u40 40) u104 104),Z1765,Z1765⟩,⟨(R Z2803 u86 86),(R Z7676 u105 105),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3686⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4270 u32 32) u86 86) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1083,(R Z5951 u122 122),Z1083,Z1083⟩,⟨(R u108 Z2225 108),(R Z7069 u74 74),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u15 Z317 15),(R Z4938 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1301,(R Z6346 u122 122),Z1301,Z1301⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u127 Z3293 127)⟩,⟨⟨Z582,(R (R (R Z5352 u32 32) u86 86) u96 96),Z582,Z582⟩,⟨Z1492,Z6728,Z1492,Z1492⟩,⟨Z2678,(R Z7444 u98 98),Z2678,Z2678⟩,Z3528⟩,⟨⟨(R u15 Z759 15),(R (R Z5603 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6902 u82 82),Z1817,Z1817⟩,⟨(R u127 Z2847 127),Z7730,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5715 u32 32) u96 96),Z882,Z882⟩,⟨Z1900,Z6935,Z1900,Z1900⟩,⟨Z2912,(R (R Z7780 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4534 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1158 88),Z6058,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2286 108),(R (R Z7129 u74 74) u98 98),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3190⟩,⟨⟨(R u88 Z385 88),(R (R Z5009 u32 32) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1366,(R (R Z6506 u40 40) u104 104),Z1366,Z1366⟩,⟨(R u113 Z2533 113),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨(R u79 Z657 79),(R Z5388 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1533,Z6782,Z1533,Z1533⟩,⟨(R u113 Z2732 113),(R (R Z7591 u98 98) u105 105),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z951 84),(R (R Z5744 u32 32) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6985 u40 40) u104 104),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R Z2989 u42 42)⟩,⟨⟨Z261,(R Z4785 u86 86),Z261,Z261⟩,⟨Z1257,(R Z6169 u82 82),Z1257,Z1257⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z7173 u82 82),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,(R u63 Z3234 63)⟩,⟨⟨Z471,(R (R Z5140 u32 32) u96 96),Z471,Z471⟩,⟨Z1397,Z6590,Z1397,Z1397⟩,⟨(R u113 Z2568 113),Z7341,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3439⟩,⟨⟨(R u110 Z707 110),(R (R Z5460 u32 32) u96 96),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6838 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2776,(R (R (R Z7645 u40 40) u98 98) u104 104),Z2776,Z2776⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z5814,Z1046,Z1046⟩,⟨Z2095,(R (R Z7037 u74 74) u82 82),Z2095,Z2095⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z4857 u32 32) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1288,(R (R Z6265 u40 40) u104 104),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7199 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z545 79),(R Z5330 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1452,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1452,Z1452⟩,⟨(R u113 Z2636 113),(R Z7386 u105 105),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩,⟨⟨(R u79 Z743 79),Z5542,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R Z6872 u105 105),Z1789,Z1789⟩,⟨(R u63 Z2808 63),(R (R (R Z7690 u40 40) u98 98) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4299 u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1093,Z5970,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z7080 u74 74),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z331 79),(R Z4946 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1305,Z6414,Z1305,Z1305⟩,⟨(R u108 Z2499 108),(R (R Z7238 u82 82) u98 98),(R u108 Z2499 108),(R u108 Z2499 108)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u108 Z600 108),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1496,(R (R Z6738 u74 74) u98 98),Z1496,Z1496⟩,⟨(R u84 Z2686 84),(R (R Z7454 u40 40) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3536⟩,⟨⟨(R u15 Z765 15),(R (R Z5607 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,(R (R Z6907 u82 82) u98 98),Z1828,Z1828⟩,⟨Z2855,(R Z7739 u98 98),Z2855,Z2855⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R (R Z5655 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1853 108),(R Z6915 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R (R Z7748 u40 40) u98 98) u104 104) u105 105),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4426 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1098 u24 24),Z5998,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2275 108),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4955 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z6446 u122 122),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u49 Z2515 49),(R (R Z7248 u82 82) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3321⟩,⟨⟨(R Z612 u74 74),(R (R (R Z5371 u32 32) u86 86) u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1506,(R Z6749 u82 82),Z1506,Z1506⟩,⟨(R u84 Z2693 84),(R (R Z7472 u40 40) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z889,(R (R Z5721 u32 32) u96 96),Z889,Z889⟩,⟨Z1919,Z6960,Z1919,Z1919⟩,⟨(R u49 Z2927 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4544 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z6090,Z1181,Z1181⟩,⟨(R Z2318 u46 46),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3202 u46 46)⟩,⟨⟨(R Z401 u104 104),Z5026,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1377,(R Z6534 u98 98),Z1377,Z1377⟩,⟨Z2541,(R (R Z7291 u82 82) u122 122),Z2541,Z2541⟩,Z3397⟩,⟨⟨Z671,(R Z5412 u86 86),Z671,Z671⟩,⟨(R Z1549 u96 96),Z6791,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2744 113),(R Z7604 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5750 u32 32) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z6995 u98 98) u105 105),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u63 Z3023 63)⟩,⟨⟨Z268,(R Z4798 u86 86),Z268,Z268⟩,⟨Z1265,(R (R Z6194 u82 82) u98 98),Z1265,Z1265⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z7185 u82 82),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z484 u42 42),(R (R Z5147 u32 32) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6622,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2598 49),(R Z7354 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨(R Z718 u74 74),(R (R Z5510 u32 32) u96 96),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6846 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,(R (R Z7660 u40 40) u104 104),Z2790,Z2790⟩,Z3672⟩⟩,⟨⟨⟨Z139,(R Z4058 u86 86),Z139,Z139⟩,⟨(R Z1070 u86 86),Z5853,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2108 u42 42),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3086⟩,⟨⟨(R Z299 u86 86),Z4879,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1293,Z6306,Z1293,Z1293⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),(R Z5336 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R Z6706 u122 122),Z1479,Z1479⟩,⟨Z2664,(R (R Z7427 u40 40) u104 104),Z2664,Z2664⟩,Z3503⟩,⟨⟨(R u79 Z749 79),Z5556,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z6886 u74 74),Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z7702,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5662 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,Z6921,Z1873,Z1873⟩,⟨Z2886,(R (R Z7757 u98 98) u105 105),Z2886,Z2886⟩⟩,⟨⟨Z194,(R (R Z4514 u32 32) u96 96),Z194,Z194⟩,⟨Z1129,Z6018,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨Z364,Z4999,Z364,Z364⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R Z6466 u40 40) u104 104),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u113 Z2526 113),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3326⟩,⟨⟨(R u15 Z630 15),(R Z5379 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,(R (R Z6754 u82 82) u98 98),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R (R Z7571 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z937,(R (R Z5728 u32 32) u96 96),Z937,Z937⟩,⟨Z1924,Z6973,Z1924,Z1924⟩,⟨(R u113 Z2956 113),(R (R (R Z7821 u40 40) u104 104) u105 105),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4552 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6118 u74 74),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u110 Z2331 110),(R (R (R (R Z7152 u40 40) u74 74) u104 104) u105 105),(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u110 Z3213 110)⟩,⟨⟨(R u1 Z414 1),(R Z5078 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R (R Z6544 u40 40) u98 98) u104 104),Z1387,Z1387⟩,⟨(R u49 Z2545 49),(R (R Z7300 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3415⟩,⟨⟨Z688,(R Z5416 u86 86),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6818,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2757,(R Z7631 u122 122),Z2757,Z2757⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5760,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2015,Z7007,Z2015,Z2015⟩,(R u63 Z3037 63)⟩,⟨⟨Z275,(R (R Z4827 u32 32) u96 96),Z275,Z275⟩,⟨Z1274,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1274,Z1274⟩,⟨(R u110 Z2389 110),(R Z7190 u82 82),(R u110 Z2389 110),(R u110 Z2389 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z517 15),(R Z5313 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z6632 u40 40) u104 104) u105 105),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2622 113),(R (R Z7361 u98 98) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3463⟩,⟨⟨(R u15 Z730 15),(R (R Z5534 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1735,(R Z6855 u122 122),Z1735,Z1735⟩,⟨Z2800,(R (R Z7670 u40 40) u104 104),Z2800,Z2800⟩,Z3682⟩⟩,⟨⟨⟨Z159,(R (R Z4146 u32 32) u96 96),Z159,Z159⟩,⟨Z1075,Z5879,Z1075,Z1075⟩,⟨Z2215,(R (R Z7058 u74 74) u98 98),Z2215,Z2215⟩,(R u108 Z3105 108)⟩,⟨⟨(R u15 Z308 15),(R (R Z4910 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1297,(R (R Z6323 u40 40) u104 104),Z1297,Z1297⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7227 u82 82),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,(R u63 Z3272 63)⟩,⟨⟨Z573,(R Z5348 u86 86),Z573,Z573⟩,⟨Z1483,Z6716,Z1483,Z1483⟩,⟨(R Z2671 u20 20),Z7441,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3519⟩,⟨⟨(R u79 Z754 79),(R (R Z5598 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z6898 u74 74),Z1813,Z1813⟩,⟨(R u127 Z2837 127),(R (R Z7715 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5712 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,(R Z6931 u122 122),Z1894,Z1894⟩,⟨(R u88 Z2900 88),(R (R Z7769 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4522 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z6042,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7125 u74 74),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3177⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5006 u32 32) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1355,Z6486,Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R (R Z7264 u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨(R u79 Z647 79),(R Z5384 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,(R Z6762 u82 82),Z1520,Z1520⟩,⟨(R u49 Z2719 49),Z7586,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R (R Z5741 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1943,Z6980,Z1943,Z1943⟩,⟨(R Z2986 u42 42),(R Z7852 u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z250,Z4754,Z250,Z250⟩,⟨Z1239,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1239,Z1239⟩,⟨(R u110 Z2376 110),(R Z7170 u74 74),(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u65 Z446 65),(R (R Z5127 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z6570,Z1392,Z1392⟩,⟨(R u49 Z2549 49),(R (R Z7325 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3432⟩,⟨⟨(R Z697 u46 46),(R (R Z5432 u32 32) u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6832 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2769,Z7641,Z2769,Z2769⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5788,Z1025,Z1025⟩,⟨(R Z2027 u104 104),(R (R Z7020 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3051 127)⟩,⟨⟨Z286,(R (R Z4854 u32 32) u96 96),Z286,Z286⟩,⟨Z1285,(R Z6222 u82 82),Z1285,Z1285⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7194 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z539 79),(R Z5327 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1440 84),(R (R Z6646 u40 40) u104 104),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2633 113),(R (R Z7380 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3488⟩,⟨⟨(R u15 Z739 15),(R (R Z5539 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,(R (R Z6867 u40 40) u104 104),Z1770,Z1770⟩,⟨(R Z2804 u86 86),(R Z7686 u122 122),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3688⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4271 u32 32) u86 86) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1084,Z5954,Z1084,Z1084⟩,⟨Z2235,(R (R Z7072 u74 74) u98 98),Z2235,Z2235⟩,(R Z3119 u122 122)⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1302,Z6402,Z1302,Z1302⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7232 u82 82) u105 105),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z587 u44 44),(R Z5359 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1493,Z6729,Z1493,Z1493⟩,⟨(R u84 Z2680 84),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3530⟩,⟨⟨(R u15 Z760 15),(R (R Z5604 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R Z6904 u82 82),Z1818,Z1818⟩,⟨(R u127 Z2849 127),(R Z7731 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R Z5716 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1901,(R Z6936 u98 98),Z1901,Z1901⟩,⟨(R u49 Z2914 49),(R (R (R Z7781 u40 40) u104 104) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4536 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R Z6062 u98 98),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2287 108),(R (R (R (R Z7130 u40 40) u74 74) u98 98) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3195⟩,⟨⟨Z390,(R (R Z5010 u32 32) u96 96),Z390,Z390⟩,⟨Z1367,(R (R Z6507 u40 40) u104 104),Z1367,Z1367⟩,⟨(R u113 Z2534 113),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R u79 Z658 79),(R Z5393 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R Z6783 u98 98),Z1536,Z1536⟩,⟨(R u113 Z2733 113),(R Z7594 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R (R Z5745 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 Z1958 110),Z6989,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R Z2990 u42 42)⟩,⟨⟨Z262,(R (R (R Z4788 u32 32) u86 86) u96 96),Z262,Z262⟩,⟨Z1259,(R Z6174 u82 82),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z7175 u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,(R u63 Z3235 63)⟩,⟨⟨Z480,(R (R Z5142 u32 32) u96 96),Z480,Z480⟩,⟨Z1398,Z6594,Z1398,Z1398⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z7343 u98 98),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,Z3451⟩,⟨⟨Z711,(R (R Z5461 u32 32) u96 96),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6839 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2778,(R Z7649 u98 98),Z2778,Z2778⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3930 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z5816,Z1048,Z1048⟩,⟨Z2096,(R (R Z7038 u74 74) u82 82),Z2096,Z2096⟩,(R u127 Z3062 127)⟩,⟨⟨Z295,(R (R Z4858 u32 32) u96 96),Z295,Z295⟩,⟨Z1289,(R (R Z6266 u40 40) u104 104),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7201 u82 82) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),(R Z5331 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,(R (R (R Z6652 u40 40) u104 104) u122 122),Z1468,Z1468⟩,⟨Z2645,(R Z7397 u122 122),Z2645,Z2645⟩,Z3495⟩,⟨⟨(R u79 Z744 79),Z5543,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,Z6881,Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R Z7694 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4326 u32 32) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1094,Z5978,Z1094,Z1094⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z7081 u74 74) u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z335 79),(R Z4948 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1306,(R (R Z6422 u40 40) u104 104),Z1306,Z1306⟩,⟨(R u49 Z2509 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R u108 Z601 108),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1497,(R (R (R Z6741 u40 40) u74 74) u104 104),Z1497,Z1497⟩,⟨(R u84 Z2688 84),Z7458,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3540⟩,⟨⟨(R u15 Z767 15),Z5623,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,(R Z6908 u82 82),Z1834,Z1834⟩,⟨Z2859,(R (R Z7740 u98 98) u122 122),Z2859,Z2859⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),(R (R Z5659 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 Z1864 108),(R (R Z6916 u82 82) u122 122),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7751 u40 40) u98 98) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4428 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1099 u24 24),(R (R Z6002 u40 40) u104 104),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u108 Z2276 108),(R Z7104 u74 74),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4968 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u122 122),Z6450,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3323⟩,⟨⟨Z618,(R (R (R Z5372 u32 32) u86 86) u96 96),Z618,Z618⟩,⟨Z1507,(R Z6751 u82 82),Z1507,Z1507⟩,⟨Z2694,(R (R (R Z7473 u40 40) u104 104) u122 122),Z2694,Z2694⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5722 u32 32) u96 96),Z917,Z917⟩,⟨Z1920,Z6968,Z1920,Z1920⟩,⟨(R u49 Z2930 49),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4546 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6094,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2319 u46 46),(R (R (R Z7138 u40 40) u74 74) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3203 u46 46)⟩,⟨⟨Z406,Z5028,Z406,Z406⟩,⟨Z1381,(R (R (R Z6541 u40 40) u98 98) u104 104),Z1381,Z1381⟩,⟨(R u49 Z2542 49),(R (R Z7292 u82 82) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3399⟩,⟨⟨Z676,(R Z5413 u86 86),Z676,Z676⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6808 u98 98),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2745 113),(R (R Z7615 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3876,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5751 u32 32) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1977,(R Z6998 u98 98),Z1977,Z1977⟩,(R u63 Z3024 63)⟩,⟨⟨Z269,(R (R Z4815 u32 32) u96 96),Z269,Z269⟩,⟨Z1267,(R Z6198 u82 82),Z1267,Z1267⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z7186 u82 82),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z485 u42 42),Z5148,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u84 Z1422 84),(R Z6626 u122 122),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2607 49),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3458⟩,⟨⟨(R u15 Z727 15),(R (R Z5521 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1725,(R (R Z6847 u98 98) u122 122),Z1725,Z1725⟩,⟨Z2791,Z7664,Z2791,Z2791⟩,Z3675⟩⟩,⟨⟨⟨Z141,(R (R Z4078 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1071 u86 86),Z5863,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,(R (R Z7050 u74 74) u82 82),Z2189,Z2189⟩,(R Z3092 u44 44)⟩,⟨⟨Z300,Z4894,Z300,Z300⟩,⟨Z1294,(R Z6310 u98 98),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7224 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨Z562,(R Z5337 u86 86),Z562,Z562⟩,⟨Z1480,(R Z6710 u122 122),Z1480,Z1480⟩,⟨Z2668,Z7432,Z2668,Z2668⟩,Z3505⟩,⟨⟨(R u79 Z750 79),Z5558,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,(R Z6890 u74 74),Z1810,Z1810⟩,⟨(R u63 Z2826 63),Z7703,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5708 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1874,(R Z6922 u98 98),Z1874,Z1874⟩,⟨(R u88 Z2889 88),(R (R (R Z7758 u98 98) u105 105) u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4516 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z6022,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7116 u74 74),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5002 u32 32) u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R (R Z6467 u40 40) u104 104),Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩,⟨⟨(R u15 Z634 15),(R Z5380 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,(R Z6755 u82 82),Z1517,Z1517⟩,⟨(R u49 Z2707 49),Z7576,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R Z938 u20 20),(R (R Z5730 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1930,Z6974,Z1930,Z1930⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R Z7830 u40 40) u104 104),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),Z4738,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z6130 u74 74) u98 98),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2341,(R (R (R Z7155 u40 40) u74 74) u104 104),Z2341,Z2341⟩,(R u110 Z3217 110)⟩,⟨⟨(R u1 Z415 1),(R (R Z5104 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z6558 u98 98),Z1388,Z1388⟩,⟨(R u49 Z2546 49),Z7305,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3417⟩,⟨⟨Z692,(R Z5417 u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6822 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2761,(R Z7632 u122 122),Z2761,Z2761⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5779,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2016,(R (R Z7009 u40 40) u104 104),Z2016,Z2016⟩,(R u127 Z3045 127)⟩,⟨⟨Z277,Z4832,Z277,Z277⟩,⟨Z1280,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1280,Z1280⟩,⟨(R u110 Z2390 110),(R Z7191 u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R (R Z6641 u40 40) u104 104),Z1430,Z1430⟩,⟨(R u113 Z2623 113),(R (R Z7363 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3464⟩,⟨⟨(R u15 Z731 15),(R (R Z5536 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),(R (R Z6856 u40 40) u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2801 u86 86),(R (R Z7671 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3683⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4147 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1081,(R Z5887 u82 82),Z1081,Z1081⟩,⟨(R u108 Z2223 108),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u15 Z309 15),Z4915,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,Z6338,Z1298,Z1298⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z7228 u82 82) u98 98),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,(R u127 Z3291 127)⟩,⟨⟨Z577,(R Z5350 u86 86),Z577,Z577⟩,⟨Z1490,(R Z6721 u98 98),Z1490,Z1490⟩,⟨(R Z2672 u20 20),Z7442,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3524⟩,⟨⟨(R u79 Z757 79),(R (R Z5599 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z6899 u74 74),Z1814,Z1814⟩,⟨(R u127 Z2840 127),(R (R Z7716 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5713 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6933,Z1897,Z1897⟩,⟨(R u88 Z2903 88),(R (R (R Z7776 u40 40) u104 104) u105 105),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4524 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),Z6043,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7126 u74 74),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3182⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5007 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1356,(R Z6490 u122 122),Z1356,Z1356⟩,⟨(R u113 Z2531 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨(R u79 Z648 79),(R Z5386 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1525,(R (R Z6763 u82 82) u122 122),Z1525,Z1525⟩,⟨(R u113 Z2727 113),(R Z7587 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R Z5742 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6981 u122 122),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z2987⟩,⟨⟨Z256,(R (R Z4757 u32 32) u96 96),Z256,Z256⟩,⟨Z1242,(R Z6158 u74 74),Z1242,Z1242⟩,⟨(R u110 Z2378 110),(R (R Z7171 u74 74) u122 122),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R Z3225 u122 122)⟩,⟨⟨(R u65 Z449 65),(R (R Z5138 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z6575 u40 40) u104 104),Z1393,Z1393⟩,⟨(R u49 Z2550 49),Z7332,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3434⟩,⟨⟨Z705,(R (R Z5454 u32 32) u96 96),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6836,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2773,(R Z7642 u122 122),Z2773,Z2773⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,Z5811,Z1044,Z1044⟩,⟨(R Z2028 u104 104),(R (R (R Z7021 u40 40) u104 104) u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3056 127)⟩,⟨⟨Z288,(R (R Z4855 u32 32) u96 96),Z288,Z288⟩,⟨Z1286,(R Z6226 u82 82),Z1286,Z1286⟩,⟨(R u110 Z2394 110),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z543 79),(R Z5328 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u96 96),(R (R Z6647 u40 40) u104 104),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2634 113),(R (R Z7381 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R (R Z5540 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R (R (R Z6868 u40 40) u104 104) u122 122),Z1782,Z1782⟩,⟨(R Z2805 u86 86),(R Z7687 u122 122),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3697⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4272 u32 32) u86 86) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1085,(R Z5958 u74 74),Z1085,Z1085⟩,⟨(R Z2241 u105 105),(R (R (R Z7075 u40 40) u74 74) u104 104),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3124⟩,⟨⟨(R u15 Z320 15),(R Z4942 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,Z6406,Z1303,Z1303⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z7235 u82 82),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5363 u32 32) u86 86) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1494,(R (R Z6731 u74 74) u82 82),Z1494,Z1494⟩,⟨(R u84 Z2682 84),(R Z7450 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3531⟩,⟨⟨(R u15 Z762 15),(R (R Z5605 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R Z6905 u82 82),Z1821,Z1821⟩,⟨(R u127 Z2850 127),(R Z7732 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z886 u20 20),(R (R Z5717 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1911,Z6937,Z1911,Z1911⟩,⟨(R u49 Z2917 49),Z7794,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4538 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),(R (R Z6074 u40 40) u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2288 108),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u108 Z2288 108),(R u108 Z2288 108)⟩,(R Z3198 u46 46)⟩,⟨⟨(R u88 Z391 88),(R (R Z5011 u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1369,Z6522,Z1369,Z1369⟩,⟨(R u113 Z2535 113),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨(R u79 Z659 79),(R Z5395 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1545,Z6784,Z1545,Z1545⟩,⟨(R u113 Z2738 113),(R Z7595 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R (R Z5747 u32 32) u96 96),Z961,Z961⟩,⟨(R u110 Z1959 110),Z6990,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R Z2991 u42 42)⟩,⟨⟨Z263,(R Z4789 u86 86),Z263,Z263⟩,⟨Z1260,(R Z6182 u82 82),Z1260,Z1260⟩,⟨(R u110 Z2382 110),(R Z7177 u82 82),(R u110 Z2382 110),(R u110 Z2382 110)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z481 u42 42),(R (R Z5144 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1404,(R Z6598 u122 122),Z1404,Z1404⟩,⟨Z2594,(R (R Z7346 u40 40) u104 104),Z2594,Z2594⟩,Z3452⟩,⟨⟨(R u110 Z712 110),(R (R Z5462 u32 32) u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,(R Z7650 u98 98),Z2781,Z2781⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4006 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1049,Z5828,Z1049,Z1049⟩,⟨Z2102,(R (R Z7040 u74 74) u82 82),Z2102,Z2102⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z296 u86 86),Z4859,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1290,(R (R Z6267 u40 40) u104 104),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7216 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),(R Z5332 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z6662 u105 105),Z1470,Z1470⟩,⟨Z2647,(R (R Z7416 u40 40) u104 104),Z2647,Z2647⟩,Z3496⟩,⟨⟨(R u79 Z745 79),Z5547,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,(R Z6882 u122 122),Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R Z7695 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4328 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1095,Z5986,Z1095,Z1095⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7096 u74 74),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z340 79),(R Z4949 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,(R Z6426 u105 105),Z1307,Z1307⟩,⟨(R u49 Z2510 49),(R Z7245 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R u108 Z609 108),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1499,(R Z6745 u74 74),Z1499,Z1499⟩,⟨(R u84 Z2689 84),Z7459,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3542⟩,⟨⟨(R u79 Z785 79),Z5639,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z6910 u40 40) u82 82) u104 104),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2860,(R (R (R Z7741 u40 40) u98 98) u104 104),Z2860,Z2860⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32558 ok32558)
