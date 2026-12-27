import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s29480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8117333085738890510356) (lf 57349)) (node (lf 270363) (lf 1080987068958376032) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 864791188845625398) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803301) (lf 891817740988891178) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 84122371432583) (lf 3228003) (lf 945864778902454308) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 981863889644355600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 9150666037728258162766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1062957277017636932) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 1116999919636250640) (lf 1044942872669356092) (lf 1543675923)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040033) (lf 860268902083624972) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 666607514057605128) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330320810210796666888) (lf 1080971124630487086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1062954525352886292) (lf 876647) (lf 876647)) (node (lf 909407) (lf 9002956938666584981512) (lf 909407) (lf 909407)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1098959680723976212) (lf 1204363)) (node (lf 1237135) (lf 8264825971336519286800) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 1135009369000837178) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 1062954527366152242) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3309941) (lf 882796790993616934) (lf 10403029131)) (node (lf 15906201741) (lf 8855446040869469945872) (lf 15906201741) (lf 15906201741)) (node (lf 925713) (lf 12818571300) (lf 925713) (lf 925713)) (node (lf 68727597867061) (lf 1098987173548294214) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29138736029715) (lf 1008913529116033048) (lf 1099008059235991612) (lf 29138736029715)) (node (lf 134152768102578) (lf 8264979100320919928860) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 1004410478438940684) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 801715503818375176) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269787) (lf 1080971125167358006) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 16912449608) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 107758515421220) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 882782497342259212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 8707809040083765051412) (lf 10000343173)) (node (lf 10805813393) (lf 9664266256) (lf 10805813393) (lf 10805813393)) (node (lf 614469) (lf 8265123235300205346880) (lf 614469) (lf 614469)) (node (lf 16980484325) (lf 1098983324787834936) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940485) (lf 3539325) (lf 9002839868166017318962) (lf 9731940485)) (node (lf 1974447) (lf 136349643374616) (lf 1974447) (lf 1974447)) (node (lf 1728709) (lf 1004384089891045384) (lf 1728709) (lf 1728709)) (node (lf 136905641205941) (lf 990907379560972370) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339658901) (lf 1008895937198424092) (lf 8117477228414757322822) (lf 99516339658901)) (node (lf 135802102669479) (lf 8855364982673246896156) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1062954524816015372) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 828737102253850632) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1116999922857476160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 7084360467899201519662) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 129749620613156) (lf 15906709733) (lf 15906709733)) (node (lf 17248952545) (lf 891789696731414540) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 882806686598234148) (lf 11208302727)) (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 7315628101) (lf 1135024762163740744) (lf 7315628101) (lf 7315628101)) (node (lf 1974385) (lf 134155384815676) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 7453367412465659838520) (lf 13892706443)) (node (lf 133603213631667) (lf 927825091357114392) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269451923604) (lf 1004411577682149384) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130743) (lf 1098999263142862940) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 14362894422) (lf 8560280157574954451026) (lf 5838921751)) (node (lf 66524816023577) (lf 119858847760436) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 81368088805396) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 8707745983091911983112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 9298023803242437673012) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1004411579695415334) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 8560280119092047478796) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 828743699323617300) (lf 155655)) (node (lf 516119) (lf 1135030264486920288) (lf 516119) (lf 516119)) (node (lf 127008023109831) (lf 1116992771199664182) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 1044940128319766570) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79174032212100) (lf 3178857) (lf 1062960569982205988) (lf 79174032212100)) (node (lf 1400875) (lf 1134986279256653840) (lf 1400875) (lf 1400875)) (node (lf 647185) (lf 9150566962934502342742) (lf 647185) (lf 647185)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 13087473688) (lf 945866977925742652) (lf 5570224147)) (node (lf 31339638464533) (lf 136349911810076) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354475983000) (lf 76972189581324) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 6789068426640514777096) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428900450345582600) (lf 107214463893556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 117660629778496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1098959680724262932) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 8707908112678497615880) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8560172037099036901396) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 6641530507245635469328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 9298167921729048674362) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 882810542673657912) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3408249) (lf 8707854085975643488294) (lf 13624270987)) (node (lf 25841409253391) (lf 7084252369413516525592) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096273) (lf 107764958093380) (lf 7584096273) (lf 7584096273)) (node (lf 13724936101522781798452) (lf 945866985240674378) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182728842672787832836) (lf 10940022812) (lf 8560181070686570725444) (lf 10182728842672787832836)) (node (lf 134152768102548) (lf 7600923335263932383260) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675210) (lf 909832137485139980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 909801896485879816) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 107214866546746) (lf 3959644171) (lf 3959644171)) (node (lf 68723839311925) (lf 123159664394326) (lf 68723839311925) (lf 68723839311925)) (node (lf 8929278100447367282850) (lf 122608834625572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 1044912086343516172) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8707908119275567382548) (lf 13221666949)) (node (lf 12953329817) (lf 131951059927056) (lf 12953329817) (lf 12953329817)) (node (lf 6241738821) (lf 9298239982621621616704) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 108864469516348) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3441023) (lf 9002920932959310135346) (lf 1171471)) (node (lf 1974417) (lf 810731500642664472) (lf 1974417) (lf 1974417)) (node (lf 16443482323) (lf 860278797419986952) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 1062964973599031378) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 1134996726765027356) (lf 8560280150977884684358) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1098955282677751820) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558077) (lf 8117396129536604045320) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237069845) (lf 117660831105096) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 134155384815652) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 1098955282677465100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 1098979471933243428) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 8264979093723850162192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 1117015860944044104) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 909834889686761540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 878307490117713936) (lf 9002893914660080746552) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 1134990677303164952) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12617996332616565440534) (lf 945830694914506760) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781943) (lf 1099005865245966440) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 15033983072) (lf 9003056058540317540434) (lf 12282159251)) (node (lf 136901614297269) (lf 102266795671606) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 8117459179931387346952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 1008923975214694486) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 1080962874132201524) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 9003074034455920082956) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 9002839851673342902292) (lf 1138821)) (node (lf 1319063) (lf 5756068777307456864272) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 9150666024534118629430) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 105015306321970) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3244397) (lf 1044956066809085988) (lf 1138699)) (node (lf 10994736874783047434250) (lf 9150512881256066826256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7584096335) (lf 8855446081551400173658) (lf 7584096335) (lf 7584096335)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 1044950569250865212) (lf 10134659219)) (node (lf 64325524299813) (lf 7084360458003596869660) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278171) (lf 860280996711710732) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283625) (lf 7453151213295266594824) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805780629) (lf 1008913530995081268) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 105014769303588) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 6789068428839538032652) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 7748524305053594992660) (lf 2483101701)) (node (lf 6509830173) (lf 7600761199080276983824) (lf 6509830173) (lf 6509830173)) (node (lf 6107521035) (lf 1008911876090298432) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 1004411580903374904) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3506553) (lf 7305793452179133595690) (lf 1155085)) (node (lf 11142328850567594819598) (lf 100065759117336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 129755190755423) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 1044946177043005514) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931263069331460) (lf 878301993364799516) (lf 8560199085085080240196) (lf 10182836931263069331460)) (node (lf 65424767508519) (lf 927827290380369948) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 1004418175020449804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062924286098178056) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 10537361547) (lf 10537361547)) (node (lf 11658900736126696767540) (lf 131956025983066) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7047258181) (lf 115461539381284) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 8117315066942334484492) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 990883183660941348) (lf 1543577607)) (node (lf 15101075617) (lf 7084360451406527102992) (lf 15101075617) (lf 15101075617)) (node (lf 6241738765) (lf 1008919572671742024) (lf 6241738765) (lf 6241738765)) (node (lf 16175194347) (lf 115455096930364) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 107212852977692) (lf 9003074055346641010738) (lf 5301723147)) (node (lf 63225878470707) (lf 7084369463003828371480) (lf 63225878470707) (lf 63225878470707)) (node (lf 1810581) (lf 860288693024784392) (lf 1810581) (lf 1810581)) (node (lf 8121147495) (lf 1098993765584724050) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925125) (lf 13087719478) (lf 9003056051943247773766) (lf 12147925125)) (node (lf 31339772813337) (lf 98967723868206) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 122605478903828) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 891787497708158984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537319477269) (lf 131954482479176) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806492703664705601568) (lf 7084387492795500675124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 1004400584578973734) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 8707745985290935238668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3375457) (lf 129749620326436) (lf 1122313)) (node (lf 56628540203047) (lf 7600923328666862616592) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 1135043453861691464) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347177) (lf 945863680263340100) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956877) (lf 927848735286345744) (lf 8707773031077955321912) (lf 9731956877)) (node (lf 31339638579237) (lf 8265123213309972791320) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650887) (lf 1044940126038065160) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393833) (lf 1099008066416705644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 16912769148) (lf 9003074078436385194076) (lf 14429905047)) (node (lf 136902151184565) (lf 123157516910646) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910172) (lf 7748542312855034740744) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 8855364995867386429492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 1044926379995160614) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 882786895388770324) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 945837291111677972) (lf 1138823)) (node (lf 1269911) (lf 7084234350616960499728) (lf 1269911) (lf 1269911)) (node (lf 4899528773) (lf 8855301948771138011194) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 1004411580500721714) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3482023) (lf 1099005860212703268) (lf 2885804043)) (node (lf 15772115115) (lf 8855401004873196158992) (lf 15772115115) (lf 15772115115)) (node (lf 925769) (lf 105012488036360) (lf 925769) (lf 925769)) (node (lf 9224480056519836713138) (lf 1044943972181205062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 927848735823216664) (lf 1062970465587003452) (lf 12013756563)) (node (lf 134702591025331) (lf 8855247889082935050268) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 105012756185100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 8707529810309797806088) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780617) (lf 927848737836482614) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 14630469704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 105015708942372) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 8707529812508821061644) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8560199058696801173524) (lf 2483200005)) (node (lf 4362346513) (lf 98965710602256) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 8265069192104676802624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177963) (lf 1044940129259290680) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720907) (lf 3391869) (lf 828760191998033970) (lf 86321394720907)) (node (lf 16040452263) (lf 113259898847256) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 1004379691844468744) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028069) (lf 1062960569982378058) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626131) (lf 107212853280796) (lf 9003002007648207601732) (lf 99516339626131)) (node (lf 101717107957927) (lf 1080949679992668188) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 8117333079141820743688) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 107215269199936) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 138553498501216) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 120952655151140) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 8117396131735627300876) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 828760191729549348) (lf 4765048839)) (node (lf 352291) (lf 8264952072126085890064) (lf 352291) (lf 352291)) (node (lf 565261) (lf 981902372551442504) (lf 565261) (lf 565261)) (node (lf 16040911055) (lf 127556167467068) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 1044936275599523896) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 864774696171208728) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 882780300131205128) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 1062970471157170268) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 13087801408) (lf 8560280153176907939914) (lf 3691192343)) (node (lf 66524279136281) (lf 102266661453876) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 1004396185324437524) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 7305793433487435923464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 981897981551394894) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 864790089333997620) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 122606687060006) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8117513225325939146764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 990899676335603748) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 9150449830861283524624) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 8265123242996786741326) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 1004423676336767044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805715085) (lf 1008895936393117712) (lf 891820483057057852) (lf 10805715085)) (node (lf 33538661834773) (lf 100066027552796) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040023) (lf 1062972116733624328) (lf 2040023) (lf 2040023)) (node (lf 70926621024313) (lf 630578718649188360) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 18143619751945) (lf 107214061240366) (lf 18143619751945) (lf 18143619751945)) (node (lf 9150449853405433594008) (lf 105565599039546) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1153045214564941984) (lf 990873288258060308) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 9002920909869565952008) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489084564) (lf 1117012567442522202) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834058006599) (lf 9298167918430513791028) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 1099000915765919782) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490079) (lf 1062930883167944724) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 801722101559345172) (lf 90117)) (node (lf 270359) (lf 1117015863829921888) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 8855301946572114755638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465828) (lf 1004411579963850794) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 84122371432581) (lf 3260771) (lf 990900775847247908) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 1008885487811231760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647241) (lf 9298239990318203011150) (lf 647241) (lf 647241)) (node (lf 7986896979) (lf 1062957271447494724) (lf 7986896979) (lf 7986896979))) (node (node (lf 1812111379) (lf 1134996725959720976) (lf 1062957271447273532) (lf 1812111379)) (node (lf 33538930286629) (lf 119857237147676) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843353) (lf 666609717040283660) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 6124985639985762959368) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598996) (lf 1116999921649516590) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 138550948364346) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1062930883168428052) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 8560280116893024223240) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3506487) (lf 7453367392674450538516) (lf 1335435)) (node (lf 1826967) (lf 8855121781696298680336) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 8043744288718243676218) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1062972119552196658) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3342709) (lf 990883183661121574) (lf 11476770955)) (node (lf 1941645) (lf 9298167898639304491024) (lf 1941645) (lf 1941645)) (node (lf 7584096329) (lf 122606687084582) (lf 7584096329) (lf 7584096329)) (node (lf 112434676557187077582389300) (lf 1098987168514957382) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944596496389) (lf 1080971123154092056) (lf 7453376426261984362564) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 8855274910680699322396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 891817738975625228) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 828737101985251336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 1135014320695902262) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 123159127523406) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 122608700391460) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 909804095509135372) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8560280123490093989908) (lf 13221568645)) (node (lf 12953329821) (lf 113259361976336) (lf 12953329821) (lf 12953329821)) (node (lf 761931) (lf 8855446067257749012544) (lf 761931) (lf 761931)) (node (lf 1135039063399416036) (lf 1099000916973879352) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537279629) (lf 3359103) (lf 1098976173398392882) (lf 10537279629)) (node (lf 16174669969) (lf 138548666662936) (lf 16174669969) (lf 16174669969)) (node (lf 2007251) (lf 105012487553032) (lf 2007251) (lf 2007251)) (node (lf 16712114357) (lf 990907373118521426) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537345173) (lf 1008913529384468508) (lf 8560199086184591867974) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1062926485121916940) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084845) (lf 7231952413996934955016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 9298023799943902789678) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 129757338239012) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 945832893065166860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 891813885987192868) (lf 13355786375)) (node (lf 1315079680977813508) (lf 9150404794865009737744) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6241689613) (lf 1008926169741606984) (lf 6241689613) (lf 6241689613)) (node (lf 62129856946281) (lf 891820491177246788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 8117450199120411656248) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 1008889885857742872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 909832137216704520) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1062977068226936936) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 14631067738) (lf 8707854110164899299410) (lf 10268893331)) (node (lf 11511308769138242404404) (lf 123157382692916) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778331) (lf 105013293056020) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 9002893888271801679880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 1117005970372755534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 927840484519903284) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 909832139229970470) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 8707854071681992327180) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7231952420594004721684) (lf 155659)) (node (lf 778263) (lf 1117024662070427760) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 8265069186607118663734) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549880550) (lf 1062972119015325738) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 83572078723204) (lf 3211625) (lf 990907372917112868) (lf 83572078723204)) (node (lf 58827831894059) (lf 7896134284241535614992) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510207049) (lf 9298140915524447191126) (lf 6510207049) (lf 6510207049)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 878297595049787416) (lf 990902974870536252) (lf 3422773267)) (node (lf 64325255864357) (lf 138548935098396) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 122604942032908) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 666607515668217864) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893333) (lf 927848737702264884) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 119859653066816) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1099000914557960212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 9003056017858387312648) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3506491) (lf 8707745989688981749780) (lf 1089541)) (node (lf 2214830105) (lf 6862891436130552741904) (lf 2214830105) (lf 2214830105)) (node (lf 7047028745) (lf 9298239979323086733370) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 882806688410271800) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3424633) (lf 9002812842170206535722) (lf 11476885643)) (node (lf 61026049810471) (lf 702645109585575960) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473472877395984) (lf 122608834625599) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13724936103172250566708) (lf 990902981514461258) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331474) (lf 13087506460) (lf 8707755023276515573828) (lf 10182836931263069331474)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 1004413776973873164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 945830694041714696) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 963877535123947578) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311901) (lf 131955757547606) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 111063492804644) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 1062926485121433612) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 9003056024455457079316) (lf 882786900221427845)) (node (lf 15100813465) (lf 136349106503696) (lf 15100813465) (lf 15100813465)) (node (lf 7315480645) (lf 9298276011418640646208) (lf 7315480645) (lf 7315480645)) (node (lf 7449960495) (lf 122608834625596) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154255887) (lf 3473791) (lf 8117513246216660074546) (lf 3154255887)) (node (lf 131954281660560) (lf 8855247886883911794712) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832787605) (lf 1004393985495842824) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 1062964968028889170) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 8707854103567829532742) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8855446047466539712540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 1099000914021089292) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 8560117987306438590472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 119859854393416) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862567481) (lf 819754093060210740) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547845) (lf 860280998456541222) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 107756703416356) (lf 13355901063)) (node (lf 10773348927598900822020) (lf 9150422809263519252496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214727) (lf 1135030259721961544) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107241) (lf 909834883244310596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 107212047974416) (lf 8560181064089500958776) (lf 1187857)) (node (lf 8929061901273685835922) (lf 8265069170114444247064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 990866690986729480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 1099005860212703327) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 16107462768) (lf 9003074072938827055186) (lf 14429642899)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827035) (lf 1004410478975811604) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 8560181037701221892104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 1008923977362178134) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1116991671688036404) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 990896932522786854) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 801722100888141844) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 882786895388966932) (lf 1204357)) (node (lf 1319055) (lf 83572547584016) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 864793387868880954) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 882810542271004722) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3342701) (lf 1062970465587003428) (lf 1812045835)) (node (lf 10994736881380117200906) (lf 9298086833846011674640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510206993) (lf 9150593986731289870426) (lf 6510206993) (lf 6510206993)) (node (lf 16577880243) (lf 1004418178912763974) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 1062964968028782652) (lf 10403094675)) (node (lf 64325524299797) (lf 810733699665920028) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626072694859) (lf 860285394758287372) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 7748299118475156291592) (lf 17249018101) (lf 17249018101))) (node (node (lf 101715094446217) (lf 1080971125033140276) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078634) (lf 138551351017536) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 122606955348004) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 666609714691473420) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8117459186528457113620) (lf 4630585349)) (node (lf 2214797329) (lf 7895909104260166680592) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 1080969471201968192) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501029) (lf 945860937456959544) (lf 8389501029) (lf 8389501029))) (node (node (lf 1946263563) (lf 3539321) (lf 8560172049193664806954) (lf 1946263563)) (node (lf 11745452199) (lf 102264782405656) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 134153237332063) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 1044946171204460618) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 837759151358033948) (lf 8707773037675025088580) (lf 86321931657363)) (node (lf 65424633258023) (lf 963856087936204828) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 990868890009985036) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1098953083654012936) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 138553095848026) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047258149) (lf 115455096930340) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 9002812825677532119052) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 828755793682972708) (lf 2617319431)) (node (lf 8265006124671490523280) (lf 810727102596153360) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7315480589) (lf 1080977167783411784) (lf 7315480589) (lf 7315480589)) (node (lf 16175194343) (lf 120952453587004) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239495) (lf 107214597963811) (lf 882806686598266936) (lf 3154239495)) (node (lf 92484965266054652776169490) (lf 819738699897421848) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2007237) (lf 1004403881100640264) (lf 2007237) (lf 2007237)) (node (lf 8121147479) (lf 1044956072647655516) (lf 8121147479) (lf 8121147479))) (node (node (lf 6641530511650192507012) (lf 12483584058) (lf 8117513259410799607882) (lf 6641530511650192507012)) (node (lf 66524279136309) (lf 105564793733166) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766813) (lf 860278798225293332) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 990866690986704904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537319477261) (lf 136352529055816) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705568800) (lf 837768491569725492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 860288695038050342) (lf 7986815079) (lf 7986815079)) (node (lf 3457287) (lf 9002893890470824935436) (lf 3457287) (lf 3457287)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 134148203708452) (lf 40133852209159)) (node (lf 56628003266567) (lf 7896071233846752313360) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532717255) (lf 8043744299713359953998) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177961) (lf 1004418178778546244) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956873) (lf 963877532305375248) (lf 8117513249515194957880) (lf 9731956873)) (node (lf 31339638579221) (lf 8855446045267516456984) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430036119) (lf 1044909887320743944) (lf 14430036119) (lf 14430036119)) (node (lf 66528440295481) (lf 5460866824533992112136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026202252887867526) (lf 16913031292) (lf 9003074085033454960744) (lf 7896026202252887867526)) (node (lf 136901614280857) (lf 131953610063926) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695200) (lf 945860935041040404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054703836) (lf 8117477194329896861704) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 8855401024664405458996) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738633) (lf 1062954526560845862) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522845) (lf 891794094777729044) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 990873288056471572) (lf 1204359)) (node (lf 1269903) (lf 684626313029550096) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 9298023806540972556346) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 945860937054306354) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033287691) (lf 3539313) (lf 1099008059235991588) (lf 5033287691)) (node (lf 8633913991695749628042) (lf 9150548910053085855760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 598033) (lf 105012756471820) (lf 598033) (lf 598033)) (node (lf 2007157) (lf 1062958376529264710) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 963859940656201752) (lf 1098999263142838332) (lf 14161436819)) (node (lf 134702322573461) (lf 9297969746852769595420) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 122604942229516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018089) (lf 9002677715489687502856) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416458905) (lf 963877534855512118) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026805) (lf 15033172040) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 12818284580) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 9002677717688710758412) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707773011286746021908) (lf 4630683653)) (node (lf 6509830161) (lf 100065222246416) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 8855365002464456196160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484331) (lf 1044936275599810616) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 3416479) (lf 7231952437086679138354) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 119856968712216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 666607515869544456) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 1062972121162809418) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 8707908145663846449220) (lf 10537312403)) (node (lf 101717107957911) (lf 1116978477548503068) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 1044940126306500620) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 8560054936911655288840) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 136355548954736) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 127556167467044) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 8560117989505461846028) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 97860561813540) (lf 79187223900077411688054791)) (node (lf 417827) (lf 8855247882485865283600) (lf 417827) (lf 417827)) (node (lf 893021) (lf 1008923970718318664) (lf 893021) (lf 893021)) (node (lf 16040911023) (lf 127550328922172) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 10939924496) (lf 1062950674377441336) (lf 11745239183)) (node (lf 102816619602099) (lf 8265006119719660945432) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832672917) (lf 1004410478170505224) (lf 14832672917) (lf 14832672917)) (node (lf 16712130803) (lf 1062970465587028060) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1597512) (lf 8707854105766852788298) (lf 5838675991)) (node (lf 35737953542169) (lf 105565196386356) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353181) (lf 860285395295158292) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 7453367386077380771848) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 1008919577168183374) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 8265006135112823734324) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 882810541465698342) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 8560235083095773691916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 1044942872669356068) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 8855446074954330406990) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 1044942878508122180) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 1008913528579162128) (lf 909834881834975292) (lf 10805715081)) (node (lf 64325524299827) (lf 102265050841116) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761433) (lf 1098983321566609416) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 7231754255613330292744) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31338296188949) (lf 927848737299611694) (lf 31338296188949) (lf 31338296188949)) (node (lf 1116994424628740248) (lf 12482838586) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 8117513223126915891208) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084556) (lf 1135026965952036954) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687899719) (lf 9150666023434607001652) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757368004680) (lf 122606955495466) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522847) (lf 1098959680723779604) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8117369114535909539860) (lf 155653)) (node (lf 778273) (lf 1117015865977405536) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 9150449851752004452406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 990896932791222314) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 684626317392527492) (lf 3309923) (lf 1044943972181000228) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 1080943082922901520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 794703) (lf 8265123247394833252438) (lf 794703) (lf 794703)) (node (lf 7986896947) (lf 1062972120760156228) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 990900775847247932) (lf 3422724115)) (node (lf 33538930286613) (lf 123155772080156) (lf 33538930286613) (lf 33538930286613)) (node (lf 2039961) (lf 1004384090159480844) (lf 2039961) (lf 2039961)) (node (lf 13872528070710125199416) (lf 6272559592575707807752) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428896601853558792) (lf 1135014320159031342) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624059232307) (lf 12885491776) (lf 67624059232307) (lf 67624059232307)) (node (lf 843843) (lf 1062972117538930708) (lf 843843) (lf 843843)) (node (lf 2105595) (lf 8707854069482969071624) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3277113) (lf 7748515297854340235284) (lf 1597579)) (node (lf 1564815) (lf 9150269686876188377104) (lf 1564815) (lf 1564815)) (node (lf 7047028805) (lf 8265123232001670463546) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 1098983324385181746) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3252619) (lf 8117513239619590307878) (lf 13624254603)) (node (lf 15839084684) (lf 9150666003643397701648) (lf 15839084684) (lf 15839084684)) (node (lf 6510157841) (lf 105014501302310) (lf 6510157841) (lf 6510157841)) (node (lf 13724936103172250681396) (lf 1099000917913403462) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004497941) (lf 1116999920173121560) (lf 7748524331441874059332) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 9297996768450533867548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 891789698409218060) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 882780298319003656) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 131955220676686) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 108864469516324) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 945832893064970252) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8707854076080038838292) (lf 10000375941)) (node (lf 15100813469) (lf 119856431841296) (lf 15100813469) (lf 15100813469)) (node (lf 893003) (lf 9298167925027583557696) (lf 893003) (lf 893003)) (node (lf 1957999) (lf 107764957872188) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3383707) (lf 9002893911361545863218) (lf 10537246853)) (node (lf 1581201) (lf 6715425574329711493144) (lf 1581201) (lf 1581201)) (node (lf 1728661) (lf 74773166325768) (lf 1728661) (lf 1728661)) (node (lf 16980549861) (lf 1044950575089516626) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1080971123422527516) (lf 8560235114981610897478) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1062972117002059788) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084797) (lf 7305739390291907379208) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15944730714125) (lf 1135012667535679552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 1080959575597318190) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 134153237332004) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 1044912086343712780) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 1044936275599491108) (lf 11208351879)) (node (lf 1315106070263537698) (lf 7084387473004291375120) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7315431437) (lf 1135026961187029064) (lf 7315431437) (lf 7315431437)) (node (lf 70926084186217) (lf 891820484734795844) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 8560172056890246201400) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 1080947480969412632) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 1004413776705437704) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1062977062656868447) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 14631329882) (lf 9003002015344788996178) (lf 10268893319)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 122605479100436) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 7453376393276635529224) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736230924) (lf 1135020368882270286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 981883680853655604) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 9003001976861882023948) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8117396136133673811988) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 1135039060579942512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 8043744286519220420662) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355549880548) (lf 1098983323848310826) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 83572548509830) (lf 3309929) (lf 1044950569250865188) (lf 83572548509830)) (node (lf 10994520702000933650442) (lf 8265069165716397735952) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583948873) (lf 8855446079352376918102) (lf 7583948873) (lf 7583948873)) (node (lf 16846332147) (lf 909835989198389318) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 878300893584719896) (lf 1062960569982206012) (lf 5570256915)) (node (lf 64325255864341) (lf 6715425576528734748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 860278797688422412) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 7231790284410349322248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893321) (lf 963877534721294388) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 123158187999296) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 105014500835364) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 9003074032256896827400) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3277117) (lf 9002893894868871446548) (lf 872488965)) (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 6107553867) (lf 927847081589669952) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 1004410481391730744) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3449251) (lf 8117396148228301717546) (lf 13624369291)) (node (lf 61026049777679) (lf 8264843990133075312664) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 115461539487826) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 990902975072010314) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836929063844724740) (lf 878297595318222876) (lf 9002902928456405270596) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 8855301932278463594524) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 945860934504169484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 990866690986508296) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 111057050353700) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 1098955282677268492) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3260743) (lf 9003074038853966594068) (lf 1105927)) (node (lf 12953329809) (lf 138548129792016) (lf 12953329809) (lf 12953329809)) (node (lf 5033730061) (lf 963883575726948424) (lf 5033730061) (lf 5033730061)) (node (lf 7449927727) (lf 111057050353724) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 3506559) (lf 9003001997752602951730) (lf 5301739535)) (node (lf 1466419) (lf 9150395792063801491480) (lf 1466419) (lf 1466419)) (node (lf 1810629) (lf 860280996443275272) (lf 1810629) (lf 1810629)) (node (lf 2023543) (lf 1062972121699680338) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 11678277678) (lf 9003002008747719229510) (lf 10537312389)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 105013292859412) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 8707691939896383438856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569883) (lf 123156241842248) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806208975238779568160) (lf 9150404814656219037748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1099008067021611204) (lf 1004396186532397094) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3219847) (lf 8117450174931155845132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 120952453562404) (lf 13356032135)) (node (lf 1368103) (lf 9297996761853464100880) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1117024657037197384) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 1004413780731969604) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973577) (lf 927820693310300176) (lf 8707755016679445807160) (lf 1140973577)) (node (lf 1482805) (lf 8855364980474223640600) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 990896930509520904) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 1099008064269221996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 16107724912) (lf 8707908158857985982556) (lf 12282159239)) (node (lf 136901614297241) (lf 12214403126) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 8707754990291166740488) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1135006070465953844) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 828743699055018004) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 891794094777925652) (lf 1335429)) (node (lf 1564833) (lf 6641512492847125954576) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 7600923351756606799930) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960491) (lf 1004410480989077554) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3285391) (lf 1098999263142838308) (lf 2885787659)) (node (lf 12550791339) (lf 8043744265628499492880) (lf 12550791339) (lf 12550791339)) (node (lf 7583948817) (lf 9298167939321234718810) (lf 7583948817) (lf 7583948817)) (node (lf 16846315699) (lf 1004423676470984774) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 1098993765584617532) (lf 12013707411)) (node (lf 64324987297813) (lf 8043591149838238384156) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 1004400582834143244) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114409) (lf 8117233999950018412552) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876937) (lf 1135014320561684532) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 13825065032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 7748299120674179547148) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 7748542319452104507412) (lf 1409392645)) (node (lf 4362346521) (lf 9150287701274697891856) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 1116998268757803072) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1004418177973239864) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1946296333) (lf 3187075) (lf 8560181056392919564330) (lf 1946296333)) (node (lf 11745452175) (lf 105563317338136) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 860264503768612872) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664576181) (lf 1044957722653294666) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 878304192388087836) (lf 8560280149878373056580) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 981870486714122268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 990896930777956364) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 7231889363602151653384) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696718364) (lf 131956428636256) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852630117) (lf 122609640030244) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 828739301277106188) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 909820588183601188) (lf 4764803079)) (node (lf 303139) (lf 7600869285471334072336) (lf 303139) (lf 303139)) (node (lf 761925) (lf 1117005965339246664) (lf 761925) (lf 761925)) (node (lf 16175194319) (lf 120959097602108) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 113262784528419) (lf 891813885987225656) (lf 5301985295)) (node (lf 92487031319406406334308386) (lf 8855256894083166552088) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1613973) (lf 105012487749640) (lf 1613973) (lf 1613973)) (node (lf 8121147447) (lf 1044956066809110620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 13087752250) (lf 8560235117180634153034) (lf 1237015)) (node (lf 35737953558553) (lf 138550143057966) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 1004393986301149204) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 1044909887320457224) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 138551552344136) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526433) (lf 8264979113515059462196) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 1004403883113906214) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 8117477196528920117260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 891820483057057828) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 8265105228598277226574) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952557) (lf 990899682979577924) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 981874338628845584) (lf 8707854095871248138296) (lf 88520417976457)) (node (lf 64325255864371) (lf 9150666008041444212760) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1062954524547579912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 630578717038575624) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 878301994572759086) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 136351656640566) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17248821469) (lf 990873288056496148) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609204256988) (lf 8560199052099731406856) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 720662262378037388) (lf 1008926176385433690) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357547602052) (lf 8265123228703135580212) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 1062972118746890278) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 990873288056274964) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 1044916484390223892) (lf 1335431)) (node (lf 1564827) (lf 7600743184681767469072) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 963872580610621498) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 990896933328093234) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3178869) (lf 9002812839971183280166) (lf 5033517067)) (node (lf 1400973) (lf 9298122862643030704144) (lf 1400973) (lf 1400973)) (node (lf 925793) (lf 105013293342740) (lf 925793) (lf 925793)) (node (lf 68727597867123) (lf 1062958370959122502) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 963877532842246168) (lf 1062977062656868412) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7084387479601361141788) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 882810539720867852) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 747672307484622856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393353) (lf 981891933365026870) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 16107044936) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 14965768228) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 828739301008506892) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8117513229723985657876) (lf 4630814725)) (node (lf 6510092321) (lf 102264245534736) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 9298086860234290741312) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177957) (lf 1062954527768805432) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 3441021) (lf 8117396152626348228658) (lf 10537246859)) (node (lf 1581231) (lf 123155503644696) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 860268901815189512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 1098989372571549770) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925139) (lf 963877533110681628) (lf 9003056050843736145988) (lf 12147925139)) (node (lf 135802102669491) (lf 1134992876326420508) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 1044912086343999500) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 8707628889501600137224) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 1008911880586788928) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 127550328922148) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 8707691942095406694412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 1098976173398310948) (lf 9597689991)) (node (lf 1368227) (lf 9150395787665754980368) (lf 1368227) (lf 1368227)) (node (lf 761869) (lf 1080981565829988424) (lf 761869) (lf 761869)) (node (lf 16040714415) (lf 129755190755388) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 13087408144) (lf 1098979471933276216) (lf 13892722831)) (node (lf 100617462112403) (lf 8855301930079440338968) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482261) (lf 891817738707189768) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 1062972122370768988) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 13826023502) (lf 9003002010946742485066) (lf 3691175955)) (node (lf 66524816023605) (lf 12080185396) (lf 66524816023605) (lf 66524816023605)) (node (lf 1135030266232520860) (lf 860288693830090772) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245805) (lf 8117450172732132589576) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 8855301945472603127860) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 8707809035685718540300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 1062957271447273508) (lf 9740205143286557491204)) (node (lf 127005338427527) (lf 927820693310603280) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978770998050958) (lf 9150593980134220103758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 1044942872669577284) (lf 8255348851) (lf 8255348851))) (node (node (lf 720655664502898824) (lf 1080953530431176720) (lf 945863679390810172) (lf 720655664502898824)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950551) (lf 1098953083654496264) (lf 16711950551) (lf 16711950551)) (node (lf 113643749955258445950943288) (lf 7748263089678137262088) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 119859250413626) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876645) (lf 1044940126843371540) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 8560235080896750436360) (lf 1007711) (lf 1007711))) (node (node (lf 990878240020267148) (lf 1080987063388209187) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47833655336967) (lf 9298239976024551850036) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282196226605860028488) (lf 882810541734133802) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178789) (lf 747678906030800916) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 9002812830075578630164) (lf 286725)) (node (lf 221207) (lf 1135030262339436640) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 9298023804341949300790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582820) (lf 1004423674591936554) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 684626317392527492) (lf 3342691) (lf 990902974870536228) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 1116971880478736400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 925775) (lf 8855419057754612645974) (lf 925775) (lf 925775)) (node (lf 8255332403) (lf 1098986074036666436) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 878287699444989976) (lf 1044943972181000252) (lf 5570207763)) (node (lf 64325524332597) (lf 131951865233436) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950489) (lf 105012755988492) (lf 16711950489) (lf 16711950489)) (node (lf 136905775554793) (lf 6567707497755597504520) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598984) (lf 878307492533633076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 113262583201856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843811) (lf 1098983322371915796) (lf 843811) (lf 843811)) (node (lf 2105591) (lf 9003001974662858768392) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8117450179329202356244) (lf 1597587)) (node (lf 1826959) (lf 85771570872336) (lf 1826959) (lf 1826959)) (node (lf 4899512329) (lf 8855446063959214129210) (lf 4899512329) (lf 4899512329)) (node (lf 16846250187) (lf 105015708975160) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3375481) (lf 8707809049979369701414) (lf 11476787339)) (node (lf 1433647) (lf 85772107743256) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 105015709261880) (lf 7583899665) (lf 7583899665)) (node (lf 13724918087124272316468) (lf 945866977925742655) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 83417800140907063963435012) (lf 1135014318682636312) (lf 8117459212916736180292) (lf 83417800140907063963435012)) (node (lf 134152566751380) (lf 864776895194464284) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407790235) (lf 1004411577950584844) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 891787497707962376) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127827) (lf 878307492936286266) (lf 6107127827) (lf 6107127827)) (node (lf 35738221977629) (lf 119861129461846) (lf 35738221977629) (lf 35738221977629)) (node (lf 1597603) (lf 108858027065380) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 990868890009763852) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 9003001981259928535060) (lf 13221601413)) (node (lf 10805780625) (lf 123154966773776) (lf 10805780625) (lf 10805780625)) (node (lf 614413) (lf 9150666030031676768320) (lf 614413) (lf 614413)) (node (lf 7584211023) (lf 107758515421244) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3408255) (lf 9002902918560800620594) (lf 702640716170477700)) (node (lf 1974465) (lf 7084360455804573614104) (lf 1974465) (lf 1974465)) (node (lf 14832787653) (lf 122604673597448) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 1044950569250971730) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876933) (lf 1116999920441557020) (lf 8707809067571555745862) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1098983321835044876) (lf 8389369885) (lf 8389369885)) (node (lf 70926889558125) (lf 7453313342881852227592) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025429) (lf 113262784528456) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 6863008549512073887796) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 134148203995172) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 1062926485121630220) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 1062950674377408548) (lf 13355835527)) (node (lf 1315106069256880132) (lf 7896044212248988041232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315628045) (lf 1080987063388209224) (lf 7315628045) (lf 7315628045)) (node (lf 7584194665) (lf 1004411581708681284) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892968591) (lf 864780748316999696) (lf 8707746009480191049784) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 1116976278525247512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 945860934235734024) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1062977070374420584) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 15033720928) (lf 8707908153360427843666) (lf 12282175639)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 882810540257738772) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 7748524298456525225992) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1008905279020531764) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 945860936248999974) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 8707908114877520871436) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 8707691946493453205524) (lf 1106053)) (node (lf 1319067) (lf 1135043458626453624) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 8265123229802647207990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 860288695843356722) (lf 1925227) (lf 1925227))) (node (node (lf 83572548509828) (lf 3178861) (lf 1062964968028782628) (lf 83572548509828)) (node (lf 10994736881380318601250) (lf 8855364976076177129488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302198289) (lf 9298167937122211463254) (lf 5302198289) (lf 5302198289)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 819744752580083736) (lf 990907372917112892) (lf 5570453523)) (node (lf 33538661720085) (lf 6862999529118679597084) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978131) (lf 1004393985764278284) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130745) (lf 7305577260705321746440) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393367) (lf 981891933230809140) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109979) (lf 131954281152576) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 122606686879780) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 666609713080860684) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7453376399873705295892) (lf 1409359877)) (node (lf 4362346525) (lf 702640711539064848) (lf 4362346525) (lf 4362346525)) (node (lf 7181393995) (lf 963875879145504832) (lf 7181393995) (lf 7181393995)) (node (lf 8389501035) (lf 891817741928415288) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 3473785) (lf 882798990016872490) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 98966247473176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026216531) (lf 127556167467103) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 1004423676739420234) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 878300893853155356) (lf 8117477227315245695044) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 945832893937762316) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1044909887320260616) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 10537361555) (lf 10537361555)) (node (lf 11658630518499585720348) (lf 123159932829786) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852597349) (lf 122609103093796) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 6789149493632830849036) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 828753594659684388) (lf 1006706695)) (node (lf 15100813457) (lf 6715425569931664982032) (lf 15100813457) (lf 15100813457)) (node (lf 7315628107) (lf 981897974504865864) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 115461539381308) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 3539327) (lf 9003056040948131495986) (lf 3154239499)) (node (lf 32439284441139) (lf 9297969744653746339864) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007261) (lf 860285394489851912) (lf 2007261) (lf 2007261)) (node (lf 8121147507) (lf 1098993770618060882) (lf 8121147507) (lf 8121147507))) (node (node (lf 12147990677) (lf 13087653934) (lf 8707908146763358076998) (lf 12147990677)) (node (lf 35737953558581) (lf 9298239962830412316700) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 81370236092436) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 882780298319200264) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143888187405) (lf 123158389325896) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 9297978767246163886132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 8560172032700990390284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 127550328635428) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 864770298124697616) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028197556295) (lf 1135039055815114824) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 945863686705791044) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140957193) (lf 927831143100301328) (lf 8117477220718175928376) (lf 1140957193)) (node (lf 33538930286643) (lf 8043744270026546003992) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134471) (lf 990866691188293640) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 1099008059235991647) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 16644595832) (lf 9003056064037875679324) (lf 14429642887)) (node (lf 106115288703129) (lf 113261912113206) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827023) (lf 909832138022010900) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 9002902895471056437256) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1117010368419266646) (lf 121506840682645) (lf 121506840682645)) (node (lf 6778593349) (lf 8265069185507607035956) (lf 6778593349) (lf 6778593349)) (node (lf 1908841) (lf 1044940128051331110) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 81367887282196) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 909808493555843092) (lf 1597573)) (node (lf 1826977) (lf 6715299469142098378768) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 891817741525762098) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033271307) (lf 3457393) (lf 1062977062656868388) (lf 5033271307)) (node (lf 12550758539) (lf 8265105194513416765456) (lf 12550758539) (lf 12550758539)) (node (lf 794697) (lf 9298240000213807661152) (lf 794697) (lf 794697)) (node (lf 16309182643) (lf 1044943978019749958) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 107212584845336) (lf 1044956066809086012) (lf 12013723795)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626072694811) (lf 860288693293219852) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238713) (lf 8559955857719852957704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393365) (lf 107214598111286) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998013082) (lf 14362001480) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 8117234002149041668108) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 8117477200926966628372) (lf 2483134469)) (node (lf 6509830169) (lf 9297861653864642740240) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 1135012667535720512) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 990896933730746424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 8707854088174666743850) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 10201137176) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 630578720997998600) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662517) (lf 1062960575552520266) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268876947) (lf 864780749122306076) (lf 8707854102468317904964) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 1008892084880998428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 7305676339897124077576) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 120959097602084) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 7231952416195958210572) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 990885382684229668) (lf 4764852231)) (node (lf 319523) (lf 7896017190651223769104) (lf 319523) (lf 319523)) (node (lf 892997) (lf 1135020364117164104) (lf 892997) (lf 892997)) (node (lf 16040943823) (lf 120952655151164) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 878285499884830736) (lf 990893079265771576) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 9150404799263056248856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007189) (lf 882810539452432392) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 1044957723861254236) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910035) (lf 12886237248) (lf 9002956974950468698186) (lf 1677910035)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 860280997248581652) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 1098953083654209544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559289) (lf 9297996781644673400884) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 105014501015590) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 8707773006888699510796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 909834881834975268) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 8855301925681393827856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 8855401038958056620110) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952553) (lf 990899676537126980) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 981891930814890000) (lf 9003002001051137835064) (lf 9731940489)) (node (lf 33538661834789) (lf 98966515908636) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843415) (lf 1062924286098661384) (lf 1843415) (lf 1843415)) (node (lf 66528306077753) (lf 6789032397843495747592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 878304193596047406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 138550679928886) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304993) (lf 990896931314827284) (lf 15101304993) (lf 15101304993)) (node (lf 1056887) (lf 8707773004689676255240) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 1080983770423492698) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1098983323579875366) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 1044916484390027284) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1062930883168141332) (lf 1597575)) (node (lf 1826971) (lf 7895891089861657165840) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 1008908577555415098) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 1044940128856637490) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3277173) (lf 7231952430489609371686) (lf 9597722763)) (node (lf 1941675) (lf 8265123208911926280208) (lf 1941675) (lf 1941675)) (node (lf 794641) (lf 14965792804) (lf 794641) (lf 794641)) (node (lf 68727597867109) (lf 1062972120894373958) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 981891931351760920) (lf 1099005860212703292) (lf 1220629)) (node (lf 101167217918100) (lf 837755297430192156) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139083) (lf 882782499154460684) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 765686706262540296) (lf 17249018041) (lf 17249018041))) (node (node (lf 6789122479188201341064) (lf 1008913531129298998) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 16643981384) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 107764957872164) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 76969840771084) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8560235087493820203028) (lf 9463472261)) (node (lf 10805813401) (lf 105562780467216) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 8043744292016778559552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 1062950674377728056) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720901) (lf 3506557) (lf 8707691962986127622194) (lf 86321394720901)) (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (node (lf 1810643) (lf 666607518017028104) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 1098989367538212938) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657349) (lf 981891931620196380) (lf 9003074065242245660740) (lf 86321931657349)) (node (lf 101717107859607) (lf 8265069172313467502620) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 1044957718492545036) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 1080971125838446656) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 138555109113976) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 129755190755364) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 882782497342455820) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 101159096746020) (lf 10134560903)) (node (lf 1400995) (lf 9297969740255699828752) (lf 1400995) (lf 1400995)) (node (lf 892941) (lf 1117010363385823304) (lf 892941) (lf 892941)) (node (lf 8855513644349823500462) (lf 134153237332028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 7305793459875714990136) (lf 11745222795)) (node (lf 133602945179827) (lf 9150449835259330035736) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443285653) (lf 891787499385962504) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 1098999268176199772) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 14362001475) (lf 9003056054142271029322) (lf 5838659591)) (node (lf 66524279119897) (lf 117659824472116) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 1004403881905946644) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 8560172030501967134728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 9150449850652492824628) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 9002956940865608237068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143287027277828) (lf 3195235) (lf 1098986069003108388) (lf 9740205143287027277828)) (node (lf 819750800901554310) (lf 963849490866438160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998018190) (lf 9298167932724164952142) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 1044957722250641476) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 990899676335603772) (lf 1204243)) (node (lf 64324987412517) (lf 10469572636) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711868569) (lf 1099000913752653832) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 8117197971152999383048) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84626873552489231146975240) (lf 1008913530592428078) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120764056) (lf 123157785346106) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 942181) (lf 1044916484390510612) (lf 942181) (lf 942181)) (node (lf 974943) (lf 8707809033486695284744) (lf 974943) (lf 974943))) (node (node (lf 990879889489035404) (lf 1080987066810892384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687883271) (lf 7084387493895012302902) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803303) (lf 1004410480452206634) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 8117315071340380995604) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p29480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46828c7c3c3231d0aee1e382ba890315bc24043f587ca0fd2294c56b0a5110fe1f4843e88730fa421c443787d210da23dc56f08f511e62b7847888ff15bc23f4345878a0d121a4c3c506910d2e1e2834a87330f0c1cc439387860e4a1c8c3c307210a1612e828485030974140428784ba0a1a053c25f014d0b8e13082e285cf098417344bd87d612f213fc25d04fd10561f3841489eb15b427a4343878a0d0a1a3c3c5068d0bae13082ea85cb098417242e984c20ba214dc25f0535105e1f3841688270f9c209440f87ce103a208c3e7082110ee1f4843a887b0fa421e45318ad614c2296c56b0a5914ae2b5852a8a5f15ac297518787d2461a2bcc5690af148d61f392548b4f169c91a51af878a46ba934c18310ea1fa645687e8a4cf17ac1415265820e4842931c5990d954986411886590f22192410c8ad1041497e0d981f4a4bb1a9c1f888451141496e0829210a4b31f8c45052578bd21784391525580da17ac20b43f187ba0fc2929c59b003e478a928c5610f6615ca927cb85156e0d545b6524d837a035c114524b8b8218223f9c83b0fe53ffe11e8ffea493091c0cf52478e660e4a922c5e10c11490e32986510b5149061e28167068548fe43a88ab915a22aa91ed23d156a0d5c558523d86c20d645b5495992120d844ac4ef9818607f2779cef9247a07640ed8ef2a47b3c540ea8efea47717843024ef99e163be40eb8f52a47301840208084a4230f7401d812d24220fc2919d233158148de0d880bd03e9428e3db863f0ed93ffe2b087b30ae6474c15a4fb19ffe3ec40ea90a2a46b166c00f8284872b0f0c1ca523397220d545ba5231842e088c0cf5227a44e08fc10c81f8a45f005c00f8084a45b006c042522b80c20a12914c5e90bca1e7a16bc25b05ad489e11f819ea39f1edc8e743d98f760f62912c5d500aa17ec03e888d911a1f5e43787d6a44701040ca808aa44309742f08280872f0f0c1cb521f87861ccc1cb521d836607ea90dc7a30d421d5a5efc5b10bf52f3612c809505192b4612c809505252b3621485b107e12b1e22e8459088e44ba562cad1158a2b1c5e4836117992b1e1aa835917bd2b165688acd158a0d5c563521987861a343488392a42f096404e8292908b21bc4225215820e00e418a91a90fc204b23f1c86f0fc5484e33b866f0f3d484642387e5905e1f92907c5970b321cfa1e8c5eb07a148362e085e123c9482e3c987910f1e09ec1a58221057509f63c9879104fa0aea23ec56901ba11f2904c3c10f8a09441ec52078f8a15e2902c7bb0ee1480e3d483ce8eeb030c05e877500ca00a2900c5b5006246e28ffc5b90c26096404a91bb052220343fe51fda3ca1ed43cf51fb87ce15bc2b68416a3f31c3438e879e902f22d440b51f7848e47d606e80fca3e7046c25e4335877a0cd28f8c7d5107d47461dc91d0a3df0f9c03380e7082d0a0e12e806d05720a0a8f6c33907a147ae0528438a3d306d40d8843882d715b40b58029035e08a2409c8c51025479e10a822501f91fbe45d87eea3cb1cbc39685a8a3c7097414151e1814a10ea1e8c25d07a1477e1e083d8a3bb170c35d8604a3b7170c38b8604a3b31cc42a98770a3af069428d51778ade039c8bb51d5814a10f28e9c83710ef21e443b51d1847a0f4a395c72b035a0e1a8e7c6510f3d47362b583c30e7a1e7a8e5c04907e907fe35d876e83fb07f410781fea3930c04082812e84d316cc13451c784ce471603d91c38ffe1f5645b87d4a38320f41f851bf8e661e7a8dec74b0d51099612a8264a377095401b826aa37309548dbc31104d546d60ba812c90832104448c8a5112146ce18891b18e9a1aa23e7c7cf113e1aa28d7c6eb02e20d1a8d6c6710cd61e7a8d5c107025d46a62de831504d5469e118820d0ae61fd44628870a34b0f8c33f81070971468e09787e190061c4644a87e08e0f1c1c388879ea343011c1fa519f82b61b4c0c3919d8e06466e3f58879116146661de81590daa0cdc3819197903e2314453408f8e6214b2046c08f001e02328cac70b23271c6c3cf519187d218ac057843aa31f1cec1c941138226044411451778cba11f23bac1e703da02f4114811122ed1dce3b987850ee945de12e80c70052079c0f69176a317098418d918aa31b059c1b3819e909f15bc23e484990de213a3e5c7cb1091001e00380010bae09d282ac6130c224152406c8b5101921663e788589117175420247cd8f9a222a40dc7cf1035212e3e6884a901322d440448199032203e452880e82d705ac0b78028980b05b40b4802895bf05940b1802887a301b414242b587720f42053c0a7056a0a6a56bcad706ba0d3c5ba4ad797220d4c5b54ad195ae2b7c1af835315a12b7e56b8c0506a22b7a56bc35d069e0d6c56b518b822a1a441735189842208640fd5187836206d421e518587d20f948c2910d08ca43ea8c2c453089a440a8c0c78d0f1607a40f78228a2ff084c10d81fa84cf09541335059a0b245fc8c0907305e2430a82cd059060e0bbc181905ca3071e343c281b30729460617a830b20b545fe8bf9059a3020bec1889058a30341a417b90c0a2ff417c85c82ff21b9436e86c866721b545f624b849b09062a328bdc35b06ba24928bcc499093a121c628517780d208a277acef522ee00b40188f8ea2ef3bd478080371de53bd6017803500723bd28bac23d079d) (ReplayFast.packedGroup 6 0x374c9a3c35716b54d163c683c50f320f049a3872285e34d0c6e783c507820bc417f8dd3268a37da9a4d3431b9e363417b8dd6a68f065c1ba53458e320dda9a1c3c3078a0b9497786911aa637dc18a8d8ca6830f141e3933f80c209fa99ec3a911594cee1dd872911014ce699c8bd9073e2f4a99cc3a30752304a99bd3372672314424a8a82a67312a42488a7ca66f2a14629849318cd4cd65898bed074a2f4a94bd29704cd1a4e34a8692a6671ca43ac53318072098a997c0b5045a0782996c5cb23414cae3e0924c8b1721642c55329806216f4185932780fa470e8e1826aa64b06fc39e852ca4071e9c901532381ae0364014532183461ca41c348b784a222da98fc6e906954c7636c8161066d4c6e0ad86d309d54a1e2a39286a633201c3fc5287874a4a1a98bcc0500520b741a353158946122c5a0531389222ce2988c35902b21b5419b4bbf8bea2efa987c17109e94c3611b8186a6171b4c37f4b498a82150c29a8b48a61308d41d487a906b60f3a983c7a90e4e14ec94e5305878606cc11453038a9a15e2980c1b3072d4af603a92bca5ff1974073847ea5fb12a463452fb85da4bbc82c525d847a497297cc485093e125c53e460d869e298a305c60b0b1a18320a3c1610db208344118334826f04dc0a3802882ff1f4c3f4817ea5ef171c365427780a609da97ac075030d4bce3938758a5e306bc09d81f6a5df045417152038ae6480c3ab52ed89761e3c29652eb87d60fa429552e9836607e2973c01b02a54b960dc8228a5c71e143c4852f25c3086c42747f38fe60782415c7f110554a1e0d18729250e078296fc7e90fa54b7602985d723914b6e10d852ea5b31e4c3b852d78a6e491a96ac24525414b4e02091cf00514b469018572a59f1fa4966c83507a549b61178bfb106e21dc93652cb849e48ce3dc9232819303243e84beb848a1f045f552c9905e146a963c2b5258b0784961c7f1106d4b0633082caa57f4a5c1f845598f7215620b5c0bf02d50e260d18388836306bc0d8802887130e941c452bd82b2061a95dc1b3243d4ae60d7813b03f14ade2ef85a8a56b1e1c3c78770a5670a6c15252b18f721ccc3b852af8a060232956c6e30f3d1a4e349879ea55717ec954c7cd0ffd4a9e398854b0ee14a963e487fd04d54a8e0d1839d03c12fee1d58bfa87131ca41c452a18f8215e294fc7a9253b0ad494dc7592533227c4195297900e211a94ac3cf244a061a949cc0506914a4639e8530a51f18f42d4528d818202ec014528b82ce0d1a944c045018d49c631887a50a8e0694393842d0eb249c428d52878eb21fce3f988c0a50b06b428d528382ce0d22940c06123c549fe2f091e2a4fb0674046527b82b6061a5fdc7a90569156612285590af1297652e8bfa97d7155c2bc4a5d97d6126c52e52798bd6105293bc21b01f949d60d2853f24e71c9c28d5271905e22fa937c1bf0e7a14ba936c545248d2fee5fd849917d549ae3d882b4a4bb1ecc15a52518b86182244dc839113549361278578a46715542bc52258fd620da90ad1cf011129761648a5ca41b0b1404642b18c9e0ac2903c859108514663938518a407227c43951d7913e1d628e7c05d00be08a28e4c00d0fed47062e08604a37b083444251b98caa11fa8d9c019010946a62dd925ca34f195433c48998e4e22623bac0450ee946662dd91c0a2eb15848d34acd884648924acc031238d233e2da91bc919b16f48d948cb86b24662464c56b2499231e0198acc918b1cbc8e748bb92b225ba45cd23d246522de2b49206916b097490648ad8772480a452c255242922662b191d691170f7c4454879807246a2437c5bd237109a612a826890db00ec8e441ff8f6a07fa169c25b05a5098e12a826287a70ee41e9428f84b20a3a149c25905250a4612c829088030f7c200440787be101a19bc3bd066d09de12b827684eb095c13a42b1877e0ac2157c3bf055d0a3612c828c84d7095413542d984b60b6216ac25b05a920ee1dc9174879f0ee41e743cd87720f3225bc3e3096d100e1ef8402880b0f7c20244b387c612ca25ac3e30969146e2b1851a8feb20ec3fa4839907620e240ac83b1029083643c820c8fe321e43f8482f90f221b23f5c8790fd5201e41788068fb320bc3ec481d905e2072006c86f00191f7643787dc90b721bc42d405b9132016a44bc899112d218e4568862913f22ec45c486b917621aa414c8bb1051220646288808fa323143e84869918a21a242fc8c510bd209e4628826903f231440f4895912a227a416c8951059209644a88248fb722943ed4853916e214a3fdc8b50ff51f2645a87c890ab22d442a478391961e0a461c8cf0f05221e4638782910b23343c1488391921e0a440c8c30f05162e441858a90ff22042c5487d90fe162a3fdc87d0b151fe6443858a8fef22142c5420d8ff208323fac7fb04191f4e3fb820c8fa31fd4106405b8fa6016a006c7d100191f263e4800ca36f09542da91b6870f0eec1c3438987760e2228cc5630a3113ae2b284ea89d3159427444ed8aca13b225cc3e3097115ce2b08572a48f08f4928522b8786491a047c56b011d0f661e083d8a42f097491551ed8bd647b28e8c7b323a109f630c921681c7038c13e51e987d247a28f5c3e923d547ce34b91f2a3ab0fa48ea52558b7246ea395c3bb0e5547861f491e0a3970f948e551a187ca)) (q (ReplayFast.packedGroup 6 0x20143ff87cb0ff61f5c3e6888b080e1a24343868500fa17e42fd864726361eac4328884a5f300c417f82689b1b033c6c683c7078a1634140517d8ff61ff41324df7a55217e26f9c00f07e937be37783791c1d36366c680ce9bd7041c33f84b69bcf16cc95582689bc7159c06a820c942f285c1ab8a189bb701f43eac7d50ffe099a6ebc5bd1dd1374e3fe88050f921f8c059812e9b9f216c4024dcb801a20126c6c2250f3a332423f878d042a0fd4021804723ce354c26685789aa74be48be8c5109122a0a686c793043a1304266852c99930f141e38ca58bd601b41434c4b878a0f1c91049c580720c240be93628de7187c8ea40cf819e354c37984d51bb5269e04387cf8032031a379c7cf1bd6118423186f28f9f033c2688d5289bb4afc13544018baa100226cc51d23a90abe277816180c61052067ccc9134e200c44a816105da363401c88050fc604bc26c80cf055e37da067c0cf02c20bb43e786a90756375a157c2af26ed13666c682af1bd616fc2de8ddb09b237da157cd8d04aa13746fb88791b1a332401c816105da0abc40249a79b1a0584176933091971c5c339860a89bb363401c816105da134c6ed85bf134d0abe3f184dc819f232c6f58d8d019e37bc2d9816105da0abc01c89a784d620143f18cc909bb137409748cb9b1a033c6f785b302c20bb4157803904d6201442284cd1bb61be621283f08de734341518df2855f033c0b08d53055e0c746f786f31bee1f3c18b8dcf1bae36342d982ed0df2372c1c189a70546343401b93488df31f3c6c6816105da0a7414f8d0d1be649543a68803112a1a8a379c3c507821bbc1c2c19706f90abe6c680cf1bde16cc0b082ed07860f141e383c11ba60994400889111960c6c6eb8dcf138a1bbc37c86f316f22d4c45c83850706050457e83a51b9636340678def0b6632941db829f055e37cc6f18634938b27141e183c116f127160b088cb0636373c6eb83c10706271435e8b93074a2bf46e58215043a0a7414f8d0d03f64d546f949c587822e42465c0cf1bde374c3c68799078237dc39186f71721033e6c680cf0b7e16f46ed84d31bed13760ec8dd6819f363426e803902c20bb41358805119637dc6f387e302c20bb46c68039199204bc096822b04aa32941e183b7078a0f1c1e086c30d8e312c4e28c1b180e2f0c98881a302b2208c10680d3019e00329bbc4cf1bd5379e4658df71b1a058417684dd007209ac40287e3199204bc26785471bd51f3e34087cf1b9d332608381051bce4dbc6e748cb9b1a058417684dd007209ac4018895100a1f8c66488cb1b9e04143408d8d0072058417683c507821a9c09686ef26eb05d41be48cb9b1a058417684dd007209ac4018895100a1f8c2f783c3078a0f043e7936f1bae379c8d588a50d521a9c3a483a511962ffa9b7c3c3078a046e08d869705d54da630f8642a56f010c1fa4cc982c21a6c26e811f0651300e2e291a08f9f0f0c1e2867b0cfe0bac08d8de689bb354c6c6816105da375c26e8dcf063637dc2de87cf199209ac4018895256e300a664cd8d005600f46648ddaa56f1d3c2688dea98070f0c1e2811505d619ec6c68161063637dc2de82ed0d511f3e26e8dcf07860f1408a82eb0cf636340b0831b1bee16f46eb82ed1be61d3460187cf1005300e6c68df70b7a0584176826489bb13746f98c0326d234326f1c61326de372a601cdd707860f0414e8dcb07062de24d3cdf31bae1e4c1e1878d078237dc3b6874d1835230e448863489bb0a7c6eb85c109ba01046c6816105da0f0c11283c11b960e0c4d289a71186300c6648ddb0b7e00f413587fd1006203440b882d04fa0a4c1d88de300161d0430f91e105b2190c33d92b7237133262e083f48007000c002829310320b62601c3830b8236340b082ed0afa162430786191bc6029421e8c0304d600f41fa8dda9807058417687fd1006205c41682d9075e0ec408785471bce14746f548c39b9617046eb8d8d02c20bb468680370ce6230c568857d0c1e09ac401882d07621d0432148c39b1a00dc40687fd10de116460144dd9b1a33240188dd702c20bb4461829d0546372c6f983830b7209ac401882d07621d343a884dd1bed230e68688c307860f046868cc923ce03bc532536988ce4d546f54c03a6d237da461cdd70706372c14f845f1be52056623835918050abe32482af102a230a9b9c69105c94dc61ce8bd6a6df0f0c1e3860f0c220a6c0578de2a6db184c56847db8fb620029b5c62b05354da626f8ddaa6cf0f141e0819726cb1c641bc5261a4c24c72587cb11161e0e7c58d5363825a1f8413453618dde0de29afc4230baa0154203535d80724d2a9adc78d0f32134c3915359883617545ef53438bbe10525e5c3c507822f2c564835517b10bc644a86a682c30f140b082f11b9e4d0c5ab5357912a200a178cd8d05e205846eb83c507822f241e18bc70f261e3410a821d07060e7c1ce8dcb179e2c3414f829d0ee207d46f98d0d26ab136c2328ddaa6a34d141bb534b825a1c44401826aa6931a9c5afc8a3159b201c13544ff81d64b020b0c3c507824d441ba8175069a36349a586ef2692065c390819d09fe354c6f78cc9007216cc5668b5f0db2058498e9353a4c213b226ec4dd1bd54d469a483c11ba64d3c282934aa69f2abc1aa8b5aa69b14141ba534ba6920f141e08a5d06ee) (ReplayFast.packedGroup 6 0xa1a600cc0106b230d26c6c59f0535337608383c3078a4dbc17586911d9d33268f883f09093025404b8dfd0d0a39a217ac03307e247c403d42f1901a0a4a143cd8d050e0bbe17785b30b62367a177ce7b0b7e36ea143cd8d019e0bbc17882872682332474b8e7b19e2107402a803d078a0f1c13f8281271600642cb85cf1c3e0f0c1e3829b1c1209ac72c87fd070620343e5827d080a3ac4234843a850f033c6c682f110920bd417782871b292f7e2cb8642850f033c6c68cdd0dde33241e283c726820a042e78bdf078e033c1e282810b1a4d046c68cc91cc63a1c66b86bd08460a1a66ec6ef19920f141e3934105024e2c2e78cdd1cc6335c709842325564be266eccc917bf00f41358db10ffe33743e6842917bd36560678d8d05e20bbc6d28d9507ba00f41358805108a231c17782f1268200f41358805108a332466e841b07e136560678d8d1c1e36541354e0f819e33246c68e630baa1ffc3e68e0f270617e2707c7ff0f9a033c6648d8d1cc6175470793830bf5385e1948d4d0641383e40287d7019e332473183c507821bdc2fa8e292682335c01893751c1d36960678d8d19924e040678d8d05e2212417a82ef271a363474385c70d8e0a1e0678cc91b1a398c2ea83c5078e09943fe87ff0f961f342fc86610c86165c30f82871cd2013423584049b2b00c49bd4d4d87860f14691c11505d52f2e0ad930b1117466c0c142f190920bbc6cf8dbb05e233246d2841b2716222c6ca81750292348a445c3c5078222e41be8d9885e333246d28dbb08361bbc9a08cc3271600cc6ca86c307e23714421868105e1212617788491b3e222c6a6850510920bbc6cf888b1a9a1c6442482ef199236946cf8dbb08362f2c6cc4e01a69e2d5a6a6c3c50782353456283791b3135361778cc91b4a367c6dd841b270a36540ba925b09ae3532445ccc91b4a36ec20d93851b2a0f141e08dc51116297437b8d9906f205d40cb8d23a4b63532445d3851b2a33246d28dbb08361e341e2879907821c8c9a283751c2e3532424c2ef199221244458e971cc60f7401e93411a463372445c3c5078e0f044458e011dd23884724817504fe4d041bb804d19e238e420e93289c930f141e08ac506f238e2710ce01270a387c3c687990e464d04678841d078a0f0420383751afa385e0ba925a9c030f141e08e01269a385a6d8c03d1b6209aa70bc3c507820dda707c05500f9380601e83df0f1a1e643918a5d2682348c67d86f719a1364637b8a5c9a4709ac4028845118d2f4e01c817d264d212634d82f505de383c4248e171a4610746c88bd3053e38225e9cbd31cb1348e34d884905de332474b84291a4638046648e4917a70f0c1c18bd29a470a843428d23089a3a3270bccc91c42385c9bb4e21a68233c270bd3891c1f3324731888b9cf64dec2ea83c5078200c4211805504d620143ff87d70f9a01f42fd81750d0f1bbc56283791c5113fe2cf86ca85df0bb49c282ef1b3e384c17b8e4485df0bb49c284ff1b2a0bbc6cc86871b8a0c042038d4c90fb05d49b0468789fe0bb49c28d9505de36649b38d4d05f2366a177c2ef1b3513fe17684ff10920bdc01e8cc91cb2392420d83f10d0e4d0466a4849a70a332470b8e1f007a222a27fc2ed270a1a6c17f83150616383c6ad8407878a0f049a842f5880e13fc176938510920bb49c2869b078a0f0443e8d9505ea0c046cc93511a9921f6176938505fe3882424cd9f05fe384a27fccc9078e0f044248e631cf6367c2ea934119ae0154211803104d620143ff87d70f9a01ec27f85f89093101c66493870d024df44248da526d6332474d844b10fa4de430986851c0121269be88491b7e36449aa4db18ffe1f349ac4d91807a106c34383f090934df420d85d50d02096c1ee83c3078a0f1c9c493411986015413f82810032165c14d8d910c26112c3fb8dab109236c421d5387a7164e1a9c6c03d09b94e2e1e183c5078e4e2c13f5389807a106c26e440787860f141e38407270e4e249c5c01b05d616641405389878a0f1c13f53879c26388622b8e20a70b0f0c1e283c705ca0b8c2cc801b050d3a861e183c51d0e4dcc7094e1787860f1470b93731d414e069c08e632707108c9bd53819992106c2149376880f101c73d937d9b763b8c9a08cf126fa119469d537da6fa112c758537f81460a6a9beccc91d2e107402a803d19923a5c1e283c705024df4428880704d60bdc72c537d8b2e173c8f08db188d21012203c4071b624dee9a08cd69b6336c49aad34119e936c622593790d0a4d543098db0a6ab112c9bc887d0d124d529bcd34119c54d561e283c704fe0a049a080190b2e339c21e851d08c233b2445c41b26a921f622583dd26f2096c43e884b19920f141e3827f05024d0402680190b2e3374671843b083611a4445537999920f141e385cf0baa0a1c0308cdca6ef4d0466e4db1a6823332203ccc9080e36c47318da526d710a49b1c03d26ab4afc1334db1a6aa367c6df844b1b5617541ef825b0d0a364430993630fee1a246d88461099236da9b1c033084621141f853558baa108c02a803104ce1ff440287ff0f961f5c3e69297911601ec24a85f88d0f00c494b468587860f1c323c62b015e0a6a203c3c3076e0f1c7438ea11966371477683dd007a10a42038e0d08ca112c6a38ebd014a4daa203c5d500aa096c30982670ffa))) (q (q (ReplayFast.packedGroup 6 0x10a4908417b859a05ec2df85bd1d423a1c176831b1c8a359c01c8cd1266220143f1812f03b2133c73a417ba6de0f0c1e28e9b1d7a47c401e817b17fe34b468081070fda351c34892f905d6345c71e8013003609ac40287e3025a05d40be808719691fb68f88ebd1d3605ec5ff8d0126de34b40838c9b007a0f0c1e283c1062a19fc1359351100a200c3f18895025a04bc35386a904561fb25ffd36f17fe3374762923d062a041c657803d04d64d4440287e3025a04bc0ba817d0386269c678523da6de3b14083803d07860f14774869125f20bac71c8e3d0026006c13588050fc604b40ba817d010e33c266eccdd0dde4c8491e830f1c7a4be472f523d99a200f41e183c504d620143f1812d025e05d40e1923d134e0bac3488cfb02fa1c847205321a6de0c54067825710f2200c44a82a30d4e19fc22b8ec8a557201c43c4cdd807a4dbc1e283c119ba4aac34d831504d620143f19321038646ac0988e3302ea0ca456253218d360f0c1e2923d06520b8a955c03d07860f146688e3d04d620143f1812f038648f465382ea934f00fc4d3523d802600840634e3d87860f14176830905ca1a447204d7388ae38f266ec03d078a0f0466e8cd106fa0ddc0ba82ed269533761e183c5062a337433d82eb01fe00f41e283c106fa05d49a54cdd807a4dbc1e283c106fa05d44528e4f05463b244669357236d2ffe1e183c51afa2ffc6ae8cdd05ca0bb4390803d019e0f141e0837d02ea067465e805304d620143eb842700f933765ff8d5d0e42329e2c885990c112ffe9b78d73007a358c181826b100622545ff8d870cfe23349554bff87860f1434882eb0042004c0638215043a133c0fc417ba3e23af40bd934f1a0105ee0678ca701d647c401e8ebd1d360c24135880510061f8c3eb8895268248f40bd8cd1019e00f4075830904d620143eb93410fc62ffc0964cd181fe33725ffc0f702ea0f141e08cf119a233ea0bdd36f07860f141e080f719ce041c33f91ab025a1a9c354817b0fdb0d641b087ed074a2ffa3f6c69b26de0b341e183c507820d641b08bff0346138429981e10fda209c1c393210cfa1aa291ec03d061209ac4028803112a1f8c9b783c5078234ec6968107025a05d49a28d470cfe48f4353534582ea0f141e08cd18e2a22e2653d1f1007a3af474d936f194e326c6968d011a2e4d4497c8d46994f03ac01e936f269e329c6689345062a09ac402884507e24d542138ce6a6ab0c5413587fd10aa041c9a8867f0aca12da9a2d2f901d6033c9a28cfa99a3033c9a28cd0994f4d3c01e936f07860f149aa8ca71c66041c9a88e410d220b94176826b1c4e20143f1812f03b2133c71b5355807a4dbc97c9355195e3b147749351862a4d429aac3c507820674390837ca69f03ac06780f7197a4d16029842705e94be61e183c50d220c6417251f19d7a3a6c9b782cd195234747378d6700724be48f8934f268a4d46135867f020e0f8c0678257076e1ff4402880310aa1f8c44a84b7097246ac09686a70d521b4c0ad87270a7e069411587a30e06467c4588053105e08343e4809b0a354d1607580391a3a4d14067534f81d60b3497c8039019e3a8474383191c524d1613588050fae4d0407b8cd6a683014c0be8076a5f30bb418a8ea0a3e30a8c7408e4500724dbc73783c3078a09ac40288030fc622548d88e870d220bac00980212356070c06351b18cfe46c275ece9b07860f148c58d4d25de19ec1768ebd1a3a099440188951c8a3a1c15188cd1d0146d61cf86a29d9f184c31a4ebd878a0f0c97782ed007a2d7c1e283c325de0bb46a6867b23163af46a38d190d521d3c2688d349d7b0f141e192ef062e35342c8859923163b3c75e86ef236a1bbc1e283c123e2389c0ca88b8a3e319ec37788cd0b22166415186091dc546d63048ee89d7b4dbc1e2918b07864bbc1768d4d0b3e19ec3c9821d0d4e13442968edf23aa112475e4ecf878a0f0c97782ed1a9a19ec8c58ecf007a09ac402884507e21a9c2138cfa9d9f0f141e192ef062e35342c885990dde182471c83c50782052491e4e9b87860f1474d803d1d9e46d497751998dee1a9a767ce9b1d9e340401e83c3078a46646c3869105ca46d617691b4a3334dbc6b9803d07ba033c2eb825707860f141e3867f23e20bb417182e50042167c14d8d57084a46643fd861325570a8c6c04ecf9d363b3c8f8c03d236b09a440288450df13b3e74d803d019e175c9b783c3078a0f1c176831505c60b9407f80210cf6167c348829b1a8e3834767826707ba033c12b87fd10aa1fec25c86130c32142c77686f31d793a6e16683c3078a3a6c17692ef1d420c546b34e9ba6de39bc1f18d1d019e175c12b83c3078a0f1c74d82e325de0b9407f80211ace19ec2cf8039053609a46fe87fd10aa1fec25c86130c32142c74086f31cd13a6e1328d1d100a200c3f188951d36335c1518e8126de39bc1e183c523e23a1c18d86911ace0bac01c801b020e00fc07b91b5010d3a6e68e8e9b05463a0294bc3c3078e18849bf4e9b819e175c2158e9aa3e34dbc737867f119a391274dc7ff0f9a3a5e33385f89cc710ac2ea8055252d392640382649c1f17543338e0e9c430f1c1e082ca9c1f107c2fc488d80f622342fc4db18c26184470486851d61369668886851a5136562ea85f898970f1c143c3c123ce0b2a067c0cf1896) (ReplayFast.packedGroup 6 0x215425c850b087a3c4428680d28167041c02480431df604340248043020e16f433f802b04d6200c44a86a901661d3c06940b38092010c0838f0a80b73bec021804900b602cc0838f1108a2034e2668f1481673bec02d867f00860124015800f01663c0478882550b7a025c06987fd04d604361888f0a81a7165c30783e310aa1fec3e484b709c60ffc72a40b39df6010c059810f021a4aac08685bd062a010c059810f0c1e19fc01583e310ba1fe425b80d307fe374c43c40d3801e165c271841500b6010c7b2845101a50436021805b0219043e12a82591e62188478f40b380b6010c0598255021902ce2da860f0cfe0f8c08780b30ff5043e02d80430ffa21e4086cf2908a22042059c02b00b6165c33f8043001e0f8c42a84b709c6105405987c907fe3c9c7b283151cbe034e2668f688167025c794831501663a5a02dc0430c3e016c798804310fd016e06982cd001e004c015804900860fcc407862b0c3e183c33f83e304aa16f402d826b020e04343fe8803197e32ec78c8f05101a1fec44a88cd23fe2b4435486a70c9a1ca43d186d1110e20a41c340d380860124660805b021e041c783405b8b7a003c009802b0092010c1f9880f0cfe187c315826b1006225435386a90f46095430783e30ffa1fec42a8597097212dc2b184e30e4e1054781846700b6133479c405b8dae095404a91ff0f920efc326815f01a609cc1ff805b0f053c0e79e8f6d012a0ffc3e44cc18086187c798887f88ce20462668f2c901f203c40882ff06023c02408cf07062a3c82407c2ed0c56187c2cf85970cfe0f8c17482e707020f0c4078f011e623c7c083830d04b202549b68f2310220ce442d800d1e3a12dc02c84e3082a3c9a407c62b0c4e188c30f85970c1e095418a85bd0616330478c8f051e124db419c880f1e0621fc2eb91f11e2d3bee021804900563c6c79981071df63e342dc8f569df7010c77d8f791e66012478d81070056004430f843d0a163c3c42a84b90afe3d5e7088f569e1f010c79980491e36041c01591a30fbe3c3c0974efb8086114477d51f1a3f218228d1c30f1ead3c3e0eb8efb899a3e1a76fc5df08253a5e8d192549cbf19fc08381d70a1a46ac25c88550fbd395620a8f0e9c671e5433c4e1d862607548d54e1b8e6214a2708c30f03aa383e8d1826a9c1b187c21d4e058c5610f26f7c5ad1c1e361e954826681270f8c08680930f91356e3de879e9aaf066c0c7822897af1754211805508092f0e19c828484ef175c13b4bc18baa108c2fd4b1188563a5a436c6eb261d206e01b80311df50a5e14b81bb07210de608782f705b24d441354003800615fc13287fd101a205c1bc400385aa000c40d880304c50de616a82d30b12002c14942d199a205ec9ab803d0b7e0de44368d131a02346417e810504d61ff44028807102e1f8c09781d905a234d416c84c90d1234b2436cbc110da0bdc17e8d6290db2f042df803d10da358c13581050ffa201442a87e3025e130c2678e4f26823952436cbc10b7e00f406783c5078209ac3fe880510aa1f8c5e18b11065a21b4082812f025a05d49b28e3290db0f0c4364bc3807a16fc13588050fc61ff4406880717822f0c94b8d57070609f46b78793043a130c267852d0de64d625e1c6c7102e0f741e383c1020a04bc0ec84cf09863b0434482d905ae0e0c1d2839d1c0a4c845e14bc18b7e00f46ad8e11061e09ac40287e326d607642678e1c96230f0c10a821d078a0f045e043798b7e00f41e18215043a0f141e08327268a4ddc1bc8e111c4a09ac40288030fc622545888bc1961a2f1c5e481f90ab60e7c5e74b119c22356c5eb8b111c3646ac33f9374962338446ad8b1103b212fc70e4b119c22356c10a821d078204c45e08b11097e07e25e0c175078a0f041cf8bc097af0f0c5ac4bc186aa37bc35543798b7e00f41ee83c307820de46c38e5f020a09ac3fe8805100e1f8c422812f07e2076476f8bc117a20eac5eb8555092e2f525e0c1c3161a0e0c5e08e0c86f30f0c1bc8d6310db4a5c8f88d5686f31a042df803d019e0f141e0810510da09ac3fe88051006205c3f1889505ae04b4353832d02ea1bbc1bc8e2690db041434085bf007a21b41355377a68a16fc01e8d131a0234646a3810504d61a04436c7fd100a200c40b87e3112a0b644369375874a1aa29b5c12f020e130c70d4e378b7e00f41354e338986133c7198e37268314f49a05367879e4d8691e86fea68b4d146ad83151c494d666bb84611b014d5e668817b1a3a384c0678d6726ae0cb471482fd2662384c6b3810505fa00e440287e3025a05d41e283c106ea0df43618326a6af041417e803905463a0414e85b91c8a37f413583830ffa205c16953558b7a1a0413582d726a3205c3fe534f88963502963c22f258d4d1617f82fd1b0d4d0608786890971301e6f1888485a30e0c6d28d11020a0f741e283c7078207641d2839d1a6a112c6a08769180e2f0c1689321819e095c1e183c726412f06067825707860f1c1e082d1073a2f04990c27104de1fe43e4860f01220a6a94bc685252e35bc2258d80a47b20e445951f187062d6240ec2d9103a1fe275ec23507a53a6e3d786ff116620e41e94e758f5e0f4a586c3c3078a0f045e38bc9073a2c3271ec50d097133760ca808c82f705ec668cd071b3e115c1518dbe97ff0a8c3b647ed82fa)) (q (ReplayFast.packedGroup 6 0x328c2e9857b0b0616142c385cf0ada157c2b78cab1bf210941f8883d108e21543f28823246a47ec773804d19960cdc6e88cbf063237a408384b9096e484409787c9034a056c276817923e2034469348239e4200ec2bd87ed0baa175c6558df9084a0fc441e8817069a174c2c185cf1bc23c7c90b8ccb066e3864348831905ce006c142433780760fc441e8855102e041490882d702ee0cdc41184c310ca37a427684b69e3f0cac19c8e19020a0b5a655cf2100763c7c7814ca38ada15bc655923519453c7e2bd8f1e9e4317542eb857b0bde341478184d7007a37e478fc4dd0af6160c2f893489e3b37845e1c0611785376672592351bb1228670c92351ba11fb62eb85d51baa228465f8f1f19963c740178de9020e1fb26f4c56d0ade37a491a8e929e3b3c842f78f1c9e43175c2ea8dd50f161e5c2f78df90e461bdc52e8f571a0a05247904f578f161e5c2f787231e3e3cf62b4856d023e48c42844f1f8f1615a42b687970bde46fc78f91bf11423cf46aa8cbf0baa3b9c7ab8e92a3e315a42b78bef099e14e46f64f579eae041c2eb85d51dce378403085690ada142435d86c3099e37b48f8812f03ae1cac91cc03f011547c62c187df10aa12e429a853b17f146fe4508cbf0baa3b9c7498f3d1aaa3d5c083857b02ea04b4388880304d63c0a7abc0391e053cf60ca8f209143175c2ea85cf04461e5c1a38f3d1aaa3d5c6f088a1005e485c67048a18bae17547ab8de104461e5c1a385cf242e3cf46aa85d50bae37547ab8e19020a332c3f6c17d0baa175c2bd85830fda04b475a87e309a622848d1d1991bf13d5e2e78f389e7b088c3cb83470bae17542bd85cf1e063c840ba8195199600c413588050fae3ce46f0842b00fa01341424f398ada15bc2074ccb8ada15bc670923519953c8626b8f209e6715ac2b7844b23d63bea790c5ef0f1615a42b687971e3f1c8c2844dd58ada15bc71892351ba91cae2b6856f0e5519361518d051af6193426a8d209e0715b42b78f029e3b135c68248518fb2214278dc053264d3c3e0c980f72471361619c82e49ae317248d04d059af634146b882a31b0935c66bd8d050ad615bc2228d709de315ac2b780a5087d3b362b5856f23d535c68f58d709c4718443fd4dd386b6370e0c19225079d35ee6e986d71b86388c6bd84cd08ca35aa6bdce231b86119c6bd4e239b8613447114dcd9c0648d46e64e5589ae37e2711c4d508ca119c73c4dc39a1e370a703c67f2331356633f86a69a1f374c2728f0f1ab2117c6c28e0b1c0e343c7664e0b8ada15bc2eb85d51ca9381e2b5856f04aa16cc7058e070c1e10da705c0370b661ff41334e0787c620343fd8ad10d1219fc1c08e231a7e3bc24acc05312b137fe98c8f049ab3374c3158f0f1ab218ac705846708ca381c26d8dfe9e1f1b5c6e94f099bee099a6a5c3111a95176623585d89e0f205c16a4f058b66099a72ace9f246a37d26e9cdd309a23952781c5d70baa363e6c792351b513b5e11e87b307a6474c9234e559ba635c4266844d1ad5374e72a8dd29aab15b42b785d70baa355491a8d6c9cab135472a84631dad3bee2b6856f0bae17546f292351d1d3b9e2b6856f0c413b5e2288e6c9d6b15b42b785d70baa377e6ef92351ccd3a5e02081931cff01840454df98ada15bc6fc92351d49397e08a82e89cab3abc26a844d1cf137b62b6856f0bae17546f692351d29374e6bd84511ae1352e2d991ba9a7f1a4408a831b05d134c637d88ab1105176602c85d9080920a633f88292355349e43187d29983056c11b87a724d215ca65dc6ef0a1113962728eb5197633042258e7e9a37018c8fd4ceb80a61f22660c4e51d6a32ec266844f1dad32ee65d8cc11a7d32ee65d8ceb1dad3456083830d025933ae2728eb5089a33aa65dc4e51975343e2b6856b0ade10e421b80210b3e12f2272c56b0ade13948f58d3e8c5715ac2b780af0c5610fa273c69105d1139627286d71dcd13962328e7f099a119c76b44718e821572237c4e709ca11c423791bc99d7133473f4cc185463b9a65fc56d0ad61e0a65dc4511d6922f635d837e910f0d2c1bd487f8d8e1dba414d2590d5120463c184e0901f4a643ab464d9a7e19342d88d1b1022341401d83f1108e1f944038829101e352c2678d3903b204bc1878d0a901f346c189880e905315b42b580ff020e04146988d150d2e12f2408cd3f1a3619342d884d109ae131469c8d4b1a621d3c33f881107e2210c44a86a90622342a408c03d1a15203e1358d0a8f070fac8f9475b858a0dfa395cd27246a343a36bc56b0ade1b4630f84368c9b15b42b78429083632e4693862180c6104228dc7a70eb50ffe369815b0f5e0d841e988350fd2218c455818707e713b4211870284e71cf40df8396839f1ea4393929c838b0e6c180872a82bf150437f810fa47e15ca086c06d24f1034e98a9313166102ce3db91be80b7083c93b40578086015c266845d1e59015e02d8efb0166034c02b83150cfe010c015801124aa3a5c3fe81d710aa12e4285843d099a114c7b94057805602cc77d85bd01a6384418a82550cfe010c1f18879114a1ff4402880310aa1f8c44a84b9096e46ac35486a70ac6056c0e781c503ae1e8c39386d30eb222f445f8863105e13b428d8097001a015c10684cd19d5034e00880490086016c0598efb0b7a19fc01582670ffa) (ReplayFast.packedGroup 6 0x1ecc41d49b581ba46e24d2c9a5138626d41ce894893870e7c1d58932934b26944e183a5126d37a628e843c9bcb018c9114de18b861c549224ddf8bb617743cf4dd98b8a4ada19ac6d50669375614a82729ba3153496a4dcd951a4cda6bdc1b50a592a862cd85930c052a366bd8a8d091e129c63d4a8d9af62a342468aa09b1f186c2e085a89af71294251848b151d355603382289a4f125c24d84991541346e61c848f18612f0e6518d1b1786107c7af4d1b9a36328e2138ca29a372f0c7ac4d0f88424212682c419084a4542665c5d704e9328e215842122512f0e21284191ed528460678e391c12387c1c1832d00051f563ea8076938b087c10e895f8d260ba248ec56f01ba08a248dc23503052286261930e907f14e42b94823923624742d447ed845e08e411a8a108e571cac23087d98896442a395d0ff089e43ea37cc39b073a2c5a36cc6570b5114be2bc820f042614bc3c8884e8d4f02b4290843c8d2f1e243c8876a8ccb15ac972464d8a761c9c9799307117e0804964460f8462077a2fec22f2545169e3d6930a8b0f21ec41c91d08b0b00e418a882885af1a0416b4515820e38f2274c6910d95137e01c8e0e88e30c241354099807e018407b808480ff01fc04c43378626208a051c1c308e102662b6856f1b1d01fe2f780a31a0a01fc2628de880ff17bc0518d7b0e5601fc66580310b66095402883e3066e37e433f84df1bfe183c77880991d1d137e05185ef1af61cac2b6856f246a0a8c19b8df90cfe0f8c2f780a31af61cac03f8ccb006216cc12a80511bea37fc30786111de2379219bc3e3014617bc682833709be048219bc07f199600c44638337108d04862b6856f1bbd028e090807f199600c42d9856d0ade145413587fd100a200c40b88550fc6211444a89c5269604bc2c38dd502ee48d405185850b4e37a42fe84e926aa130c6fc45fd8ada257c46384c11ccd13a693084e88b4f1a2416b84b7263a1b649a940a38ade15b491a807f199632fc19c8de90b4e0f8c4638e6709a637e405186a9097214fc2668e948243041c08281211bd21a5c2c245879bc20f9c03f8ccb006216cc1358803112a15a42b689c5269637540ba85090dde1c646fc80a30d4d145618785148af700c478245158ada15bc6ec44bd8b660c244e2800917a50cde4038f0480ff3b9c7258ee7097a1cac6d4807f0b3217bc2d98336897b3b9c03f85971de23a3c15184451d3d0cde6878121054300e470841218ada15ac07f8107097a37a2051c56d0ad619fc3408de923e6161204cc6190c22380c1508e9e80ff346c6d480990b0a04846ea8d1b1bc217bc051807f0616395468240a3813216142d98255197e37a41f18d1b00a217bc0518e030a2a399c2bd872b1d9a3a3c30c83371a0a137c6fc867f22f915ee68d85151cce02642c281211baa16cc65f8de9006e09ac401889509a6381c6fc45159a361454395844d08ca3a3c36b8e9e8a2b346c2b5856f23d615ea051c0990b0a346c6f0806104ba17bc28a8d7b1a0a1cac0208115014600a41f28e670c5615ee2208e8e8a2b346c3158e8f0b6600e41358805108a0cdc37c8e66866f02642c28cbf1bd204846ea8d1b066e134c33f8df8866f0f942d9803904d6200c44a87fd04aa32fc6f483e31bc2097402887fb0c1e184474f85c90b521a448d140999a36378403082230f2e0b3404c83470509026668d8de1242e4a0404c8da88253067404540d1976a122c5d24099813200e417e85b3054e3784068872b0566380c04a826b0ffa203440b82910b123c7a068c03f1bc2018407b819d010902666f085ef1af63414787872a80a317bc2e785d70baa03440288ccb1a3602646828f030252161417f8e54825317bc2e785d70baa01446658d1b013234140908dd50fda3952090cd1b1e3902662eb85d500a2332c06885cf1bc23c0c03fc2fd061216145e18dd480a317542eb85ef066e3ad40288d7b0c9a1cac7998e0a80a317542eb807f1bf20cdc75a84290066034465185d30af6160c2af830107e220f442388550fca1f642c28cbf1bd2026408384b7025212e40d280508133175c2ea807f1bf203441808585197e37a419b8eb5085200cc2bd83f1107a21542c18121097205e42ea85d7066e3ad403f8df901a20c4c0908099194605dc2af85d30b0610a4019857b07e220f442a83010b0a32fc6f484b709da219c3fa8863107e1f342e885150a2e3bec44186d70dea382c33285fc8b0b15b42b788a0813310a4019857b07e220f42c28587009e1f2404c809b1df618ac6fd407f8baa175c19b8eb5085200cc65185d30af6160c2c285870ada157c2b784d71aaa133c26183f11bda37a441e810710aa12dc25c850d0a223bec315807f02f205dc27688670fea013c3e480991b9901fe2eb85d5098637a42678ded0b06135c6aa8107066e3ad421480330af60fc441e88550972144425b88470fb21f9465185d30abe04a4028c07f00fa08b4028804f1a4e13b23f6c0d106163c0a19bc5ef1ba2173c79c85d50bae0cdc2698df8866f03442ea83131c9503462ea85d70b9e17bc3f680d11d6a3ce46f08cab19960cdc6e8c4d51a0932ae0ce80431cfd0cde01785d50bae034475a84c11bd2175c2ea80d11d6a173c79c8e4b066e37e42bd8823099a37b2411c1d90e9e20a219bc0d109a63ad2068cf21007617542eb87ed069a)))) (q (q (q (ReplayFast.packedGroup 6 0xe47864adb8b7209aa556caad15b5310e621849d093230c29d4c49909062d0292ad2550a11437e212841f21bd2b6e60c8adaa7231ebc9c883d2a2f345e46334c1f966e17f460f53a7846a08bc555460f834a14e430753a58f620f4a9d1c76f09a20ca29d0c4272165310e61984971885243e1b08357121d19a63d88668a4d71ec4334889b24d54e7e108822101f94e762fa8668955b306411a822f155930a6614839f07562c82614cc29073a2d323cdc79b05d54e6e1758326a733171c2744a7b945629ea9cbc335040e0e1a9cac54f0ed54e4e52a848b14a54e4691e8700a71f29ec1d68a50a363056c8d8930aa717053c0fe5389823e060a515ca2b145a0e9453253878c624cca9c2c5550edd1ad635a8326965f0e841d18b2e94570e7c1d58a2a98f7122463d53838d421e8c11c835d267a48f4985521ba4363bc243fc7910f12155443f5381846a08ac516537f8c36190a9bcd00921720bf482f53518c8216a27b5c89f0ea5388e9bc8ad894c7152c3b54a4f9c461ff2512ca4f144a29e41af8a18944b0d6c1ae8a24949f29745288361142918363068f6b14f11836306835d06ae293a306c60d14b9298616d93510729297e01f8086942f297c50b836106b2298252fca79144a0d545314a2994be0ea41d58a2894bf28dc1d38a5ea6fb083c2bc4d1b881601ba53acd1b14e94dee00a8023018d1f3e00787cea6f30d7c5ec537783f613440fa5365827207d2993d365090a125c4e35259a4b24c9c57152598946123457551b38a8a49623cdc79d0f36045c8d953758f5e0f3a9b6c54923a93c761f38f1ca5572cac60b83a518893c7e3c887890a9e21fa58fc39f163d3c761f492ab1893037423d4c118f5e3c7256ec0d900dd2b5656a835715b920566088814988f1ebc78f4c19847a08c411b8aa897cb2fb45f3853717c91896312829a97fb311c5ee4b2d8bc6103a4e0c58d17f9261e6248b2d074a306248ac91522f629741b0890c922b261c4e0835f122926e64dc848313752c961cd83a707522c9256dcadb04562caa3bbc15b0eed2b261b0835d15914dae0a984e09e731ebc3d88c6c98733ce424e848718712ff62c7865e96332ff41d58b18a6cb277424189cea557166c9555361874e0ea45a753598c4610ea8a4c5f51f0644d68a4841d22694d5e050809f04514d56007801101d14d4e0338412a6a308641a3534b8aae4caa9a2c55526550fce1b083f2a6830fac99289faa66f219441b488b8da6056c4458702a64f12445704efb82b21b5477d53218d8e1db298ed23d10754c5629984e0a627176c3035197a32e3862987c22f074e0f3a981c5990b3e197a972c125074e077a1f9c15b0da608d43d783ab115a3d5c41a886311560fca0efc22b079e20d441b87e90fe2077a96fc1590daa48fa968c35b14b94a561a3834502da478a83cc7a7024a151494a47d3a0f21f4a964c36126121a849b052618f46498295ec11f03b949861189260a557168432f52a383664a7616d8394a52f09741308344a4c30eb49305295845615cc43a88730fd21fbc0efc1df030549862a286a124c215ca93cc5db0c05466e01891c50af51b6632c86d8a10b0d6c3bb4dc3a336246a3bbc235024a0e9c6e14705a10a107483d47018e0a1ddc38052778da61c0a170c2e10d31450e7b291430852448a934c2311459498643a88731156227c37f921b8ef6486a92cd2d1266548c6455889f0d4248c292ac4c109e93416682913d083e44b291fc88b0dfd48d60b8834a8a3708ac3d1854525a2146a428c85100f5412e8258425205948c63aa877b0dfd485e031847aa4230b6c1934c1186c20d5460851fb8a8a0eac71c51f182b647c28f9c159066947c61fc84ed8da613b28e1c429084641d203bd1c300ed474e0898172a37f1b541ac8702a3734b7c0c151b3823208a28d8d19b030d468e25d8508a33b041c25b5199806215ec2118055238945f60c3919b0dfd44ae0b88348a253123c5f850899f1244ec20e914e9187230c400486b845e1fce1d588ac8b9b21ac41942038e421732100c1a50fe64bca0f2c7210c15078e0f1820103c9062601c8266830b0624101818483bf081c0ef507990420cd2831c509097e13d27b5ca6106a629427afc7af1ead311e56e835f188d3d6655f8b8f06aa2dca7abc2352529382e705907d08b23eaa79ccc43090a30ea799ce11211241f422490929e4301b48f140d181a22e726fcc6d5233a37e278fc2351e3b0f3c91e87029e1f3dbc7c5841b1ec53c0e03584f308293bee3f4882111560cd40c183010dfd3bc63d186a10dfd3b9e00880190115173638c85cc80bf018402f834a9d2b418474a8f229dbf094c1144eb5802246ca74ac41d20c539560178f24822b04541734e4b8226054a71ec423085244aa71cd24723a620ea70ec05305e9386636a87029c23384483c844f20ed38462258461210d383e0318ede9c17115c22f8fa09c0f09040fa47d580c6104a16bc10505ad1dd612e87748d1300c43ea464d8f5219321bcc68906f1051e2b281469c0716bc8cc4dff806e37ba588c5ad162137ee18991b097a70c245e94df984664af26c7c5db1b1d271608c89c4907f08c441f4df5806e099a238c03908e102ce1e180b29bdb00d470e4de3877e378a450c6eb1141206e01e881a97f7091498149c3845e2fea463c3dd118d21e612a88789077) (ReplayFast.packedGroup 6 0x10646798e990faa3c0c031816109de3b1c2598a5f195e116422a84411a7a3b5475980f50a424752259c5650cfe158c259885d0fca05d40ca819d1afe38ec01d8d1494bf297c22c8d3c82d7199473e841f1cca10ac66c816b0b1a05842778e711a3e368401b867f0ac61594259885d100e24746f28d68923b0c54134416b8b1a058427d87d500c632a42ca8593123a297c06e80b9048205aa48ec58d1e0632a42af80f7007e031c4d3819926ad03d607a891c9d4700fc8ea8475014a148411480f5018d19962e086651d06117c22d84451a3e39dc7518e6a9bf707cc6b48dfb1c8d3a8e2c784d91ce23a2442e88071b4221e42688d689d1319fc2b185650965371ea0f8d8990ba3526403887899fb19fc2b1856510aa12ca332c5c1084e10643324cb3807e03dc27d80868ccb16542c9858f0b1a116422b84411a8632c474e8cf71d72478423a803f00c63c0c8ea80a5005219940cc80f5010d12d625a8cb328463a2421284571dd617047774cb39966508c7444cb3896a32cc2af8427084a106422c845508ae110467e8eeb1d4635247708eef1d7e177c707847302c2187c37984f10a3e1e7c8d687670c8512d68e38d890ac61594a118e890076116422a8457088235247708eef1d7e187c26c8ed1020e12d442c884307e216fc6e35423a8461724777845b099a3b82a11d1a1099a352422e8ee0a843027c052884e8803159c2b28400a83f158c2b2810709694d7e3e5935ea51f1f048d351c7a38e116422b8d4905463bba8e3c4d51d111a260188267100a1f5c029807d094e1a22783c031018e03ac8e345b58e9a16d431a47d3865a098c00187fd0b123c1a080c103020204143e951c3878a1b843cf4e058c724a3a057c0af1c0917ae03685eaa16718042ff85a8a1631f0432a8579042611fa79ad0b12166108c79a4705a83e470c38245eb8bd6104aa0fcf2f1e4a106c793532f8b2e163c304482b8d260b921c4c1a3071220ac997503b8b7a4d22815d0452056112481d4a9d8d1a1a2c3cf4a67953a0e7c53342b181aa0ac2307c3ab0c1d507636e86db0b51506e9678182a6a318ec9a8436d86da4a0aa0cc22108fd13b60ad84eca5eb08cc97a5225a44a4e926f1c36123a113ae32783bf0ac620d441b883110c6378c440851709d5505e011843ca82b103c59694138bce1e7aa08cddf0c0545a699c9168a81f17d45b2540d84ba0aeaa05c4a7092a2f8a9fcd3f91741019e0338410a81308e415a5169986e0e6c610515fa2be45bc2869168a80f059c0cf5405807209ac3f08126a8074fdc23c54018c9222029ffc5f50e054ff60a181f8a7f34fe45ae53fb81120174031847ea7f32e5c5cf8a4127062e129fbc41500ce213a9fac06301114fce109821b0186381c9b2814b2645203e1d487a9101e4c229f8c627086d4fbe35d8722a7db1aec9f5c55b0ee54fa62ad93e78d8e1dca9f2c37f235d4f8e30085ff23c94f860b3837e826316fc083935c825704c4002812aa7bf17042cb861d23f2181261ec25500a630566e5826295f70e7c57d4b29965230541d28c3ca5572bf45c983a516f12d3e1cf8b4e985330a495550dfa1be439420c90ea8b0b16f42c24dfb8b6a37ea9e2c5bf27894e061199380a3e70d648f953dd806209a2895c6eb22553c862f58f2088df159c237481d84b620720afc7a302bd4f6e3638328a77319ac9dc4f1f9e3e115c22f84451f953ef67de845708be3eda7ded0e708b23ef2990c7ad0ae548ae22290e085071b1c91582c9050544ce009801b01153f5e31282a485070a0c9904f1f9e3e111c22c91329e3f3f442208fd69e3b2e7424e8b9a90ff02ac1c581190381007600a801d01150a0e363887f05060d340ce87910f121dbc29982c50c363b9c78f843d27b613441938641057e3c7406882610506067432c8c490db2058416f84f906f94f6e6218ed717354f6620c8425220d4f5e0c383cda44a0f329eac06127814f4e29281c0a7534ea49e94fa388823e8a141c2c910fe0a0a9e9cb31090e2ce29e8c24f23e94c863c88789264117962f282808cd319a49d253cf81aa46e29d1cb85173e0d8455b428385061b1c915c7910f124e8a141c7910f120a0c9904de985b648aa141c34d058a1e443c482830d7a1dbc29993d117362ffe24c8bb485070afc5ff828323ee226a141c6410c360b141be86c71e3a0b145ff87910f121e543b7889b0cb24f3c12e828327820ce436c8c49003237a434c489b9136034624c80d0a7a33b5c24e8b8ea79f4e7c3ca865923ee0df41a582df04c216a29dad3b5171d2ede18c834a91372e545cd8491173919a644d866881b7036c07e4b71971a2dc41ab8bb6a4b3496457253cd885210748a843ff846a0ffa126c24d07b14f2e56f9248a57f38dc2df803d257d4eb69d6837ca13316ec84c4bff8d8e1e443c48bfea7930ca49d6c339064d4eae9d693ab0b7a16cc8b953c78882115c7bb53c58b6e16c484b53c38b6616e42df913aa78317948f153bf8bae379a9dec67f0d514eee5ca848517354ee62ed93b78b82181a9dacb81073a2c1a9d9c86d0a114ec65ce848717292dfe5c68b05073a2dfa4ffc497093227fa814c65723aa312278bd029084e3c5a9d0d3a11e6a109479d53a188564e829d7d3af1eaa10947a753af8856109c88053ad80a647129d5c0530b72471601891c504d546a601d91a89e1b)) (q (ReplayFast.packedGroup 6 0x173e25a851d09ee13347388e8910b619fc1f181111cfa153c27c812901ea158424d8499109a180c4fe8643192e173c74186330c5e1fda426c51f09ee133465481111cfa13e427d812907d203d432a84030f0e1f54425c5df0c111f56a0c9062880719542af85611bbe1e7c37184f10b5226d447c41298b2e187c094851d0866100c22b8111099a13e49978e7c8807044425a85670aca3b9476584cd1d0616ec74488571096213452f80010066100c67b87d51d39213620c84271d3a383c67b41298c3e04440948ee509f24cba094c401025112ae27b8c788803158c2b084f70932318a094c4b50ace158c2af856109ee324463c845708be13346548d1f097e39c46318e890936215454f889d136a37ec27888c50ab9044625a85630abe15842f781290cce115c200884d022232a4222845f1cd6347c25f8e710956214c2788cb70c4e188c3cf85751aa610cc6318ce989362a7a65bc4f31952157c2b091e123aa11d429082290aee07c47518cd908562e6a429ce6b0c5a15942b0885323aa153c2a48c8f0e9a391a429c5670aca15842cb862310a610cc20b8c750a9a1f3a429c5630aca15846428da7190d12ae22b866701d6159c2b08e8910ae214c255842b01ee336242cc2bf1e41213609480f5109a04a422b8cb6880304a422b840110b232de22d8e7690b3100409480f5109b116c22f83f5008e34da200c12908ae100420f884c880304a422b8401109b13347324401825212d422b8401109a216425f84cd1b5932ce0758086825304440944acd8c3a187c29442af8c3e16a2088c0f5096a04441fa8049008613342608d7919de36e47618cfd0995044607a83f5096a011c0888e8908ba130469741118092011c07a84b502220abc22e8d02855f217440384cb08ba3422094c129055e2b3425a85af1966297c01e8dc09967115476584bf1db52b3625a845908aa0a8c2d78d37097e34bc52f803d0546342248ec66d0f3d161601b886e89bb195423e42af825236841578cd90af6368401884b50b5e1ff440287ff0f961f5c3e684011cca33f473884ef021a37742eb80530bf2128403d42af9b423a0c09480f5096a247473884c51ad221e43fe87cb0802399403182af097e39dc2c284dd1c55247625a891d1ad237947328401109a2164744491d8b5e00e42fbc3151d121606566885c825303d4212842b02223a0c212841f01ea10ac0888e6519b2018c25a85af025239c425f84c5055e39dc6b485851c5613742388da089bb0c3437b85af10061ffc44a87cd0b0213743554585833a117491c8d1e89bb173c2cb85af0e821a7432186610bed04a6031867f1d12215444e84dd1bca35a42c081291c5516061868e0289bb3a2442e8807008235a42c08da082230fd48d092b7196e015c65940f5896a163407a85c50b92044426e8ee5083e10ac74e8cf70086018c6d9816089bb13742e2845b099a3b5226ec42b083e163448e84dd196616142608e908b0b05842c2845f1a5d1616263845b0b0932ce2608ce88b0b13bc76144dd8b0a137248ec42b083e137448e8585899a161248ec4c10b1a33a47488063196605822c2ce8910ba201c22d858109aa35e22c0c03912391376266845b1b71044607a84b5022213742d58585099a199c22d8db90af620043ff88910f9a17e42c085b51cad137608884b509ba03d26a5c7bd0cf113762c28d4b0b0a13742c780471be203dc266845b088a3ab48f08e3b8caa4fea6f8c45b099a33ba6a5c6671a9536f6031808a9a9715942b08c5d09ee319a2c2c4dd0b9237042d584d51b06161418a847127ba38fc67b819d1a2b03dc04645858ffa215474484c11d9513762e484dd1b82117c68444dd89ba17246a1845b099a34da26ec5c90b56117c22e8edb09ba46ec18a84db1b05137622f85c908ba3b6c3fe8855098e3a2476544d980864fd2088c0f50b921714772811108be34f2088c0f50b8a36f42e48ee50b1e12d408881c308b6111476a8eb309b207cc7638d7f1cb61d342c2411181ea011c2e28dbd0b923b942c684b5022202942228eb282233b942b38565018e03ac15f80f71cb633cc188920127561ff46f887cb23c63c840268d1481eb163c25a811109ba03d4741845f088a347c73580a509b239c4744885d10aa201c44e8dfb1b4221e46b48045018e03dc66c92011c8d03d607a85c11cfa36841518d1f088e39ac7238d4b0ffa1f2c2008e651c7639c46d085c11cfa391c6a58cfd99fa1ff271dc51d09de19926d9c4fb011536b67448e709b4f15d433c4d4f88b63a0a26ec1111cee116c741845d09b933161518e8289bb0a8c68f4111896a044426e4ca188ae3b6a26ec0f508aa36e42d5803d14be3b0c2628d79062a1372332c5630aca3162265c31527b905ae2b385651899044622c84cb02d612d407a85ab1a12199452f8e89005600cc01d88571096100422085950b26163c2af8ca1198a353c6d38dad00c607cc05291e1005204447514665899612fc6d944cb896a03d42c785ab007a297c22c84410cca0c4418a84cb1c9a136472846658b564e32265cd2f0996340a0b5c4b501ea115c2d5816b007a297c3324d1588063a62332c4550cc905ae0b58dbc8ccb1164220866494bf0fc49038e888ccb163c33285c11a7a3b5475984d91d8d199676d8d431d721364765416b8b82370207ac58f0b1a19940b58427084a) (ReplayFast.packedGroup 6 0x27f437182c90e6927f61f480230b520abc2e589fc909b27a42af84bb0a5a086410e884d0f3e13c423f4a338b8e190a50fc5471cad27a604785650ac22ea2047c08f0ccb133c011408f89ee15e412588b7249a008c34d877f0ac6081410587790aca023c54a8c3f15de1994280807513d23222047c5790496083c9268a33011d27a61b0917c811f22dc011869b0efe081410587790aca29cc50f8501098629fc54d808f264a0d8453389e8946715e4107924d048a28cc05a849b004608143bc856509a6130c4e6808f264a18b46309287183928ce2b28a3309362cca64dc5630aca30fc1b08aee9933117c22c8e82991b06fc39e839498ff177c0b049ff884e1084732463393fe18cc73e46fd87a648f437e447581ba0894110855f0f3e31fc1f3840908ea158439a88f9096531fe27a852308f12a5e1a691de93ff10942158cd8939b27344ff4a5f86b245f24fec55f139a27f43cf851f13ff328473b49fd9952115c65849e9a2fa10ac62349cd88aa353a4d3c659081211fa201c403084a107c73242af87d2171c15748f98046171c2e588f91d72110474148f9888a115c73541b9837200a242dc655262514c610d84750a61215e12091f490a70d646fc47f7a5360f3a3a0d4170b5117de3f78833138514be23c847b0f2a13ce11084f489bb1cc429844b588f211ec3c892da822314a4295879125c103d60df92908047137401185670aca15842fb874101ea31d463f84bb0a9e386a07ac4f309f613e407a802309ba1d042fb856123460444427847904360f9c29584b50a9e281a088c74109ba468c011811101ea157c3c487910f3a19542949411099a14ba3a0c4dd0e73158c2b08bae8bef13742b18561175e13742b38561174603d401184dd09e615842fb884f08f203741f384b50e6b273424d88f88bef03d401184f30e8204442af87890f221e7432a84f9097650442948eb3099a39f49bf844b1dc913ce2b2856109ba008c2b38c7518b613cc42780dd09362a5a279c5650ac2159c63a865509e514be75984411cf9137627b80230a5e15242b1856518b215942b1856718e6126424d8c8709ba2a52297c4f70ac615942978c590932126c643932b152914be01185f725c614ba2fbc4f702d512d623c884f09de102410d853109671cd439c85a8887f195442740238046044421f8ed50966115473e44b3887e044407a84b3234234f2259c023022210fc22e8ed4887f03d425a843f08aa116c22e84b3180633122e7c5bd0e9e0c449de44b39a3e13541fa8d03005613046848d2f0b7a17da21fc023096a10fc26a8d79098236e46e38ec2887f008c73b845708b23b6c1518d3682d705ac2b285610ace31d424c849b18ee4cac54544039d32106473e412981ba11fa011c0230ace158c2b28129080615246398c590932126c64389b51529100e2b385650ac231d462d8499093632344da8a968253008c1f4811101ea159c2af85650ac204a428e851f0a42100c2a48c7513d2316c23a847309362a5c21f85cf1d8e12cc279c499191912ce2b2856113d203d42af84b3283a356a259c111096a14242668e7d096613ca2e7c5df1e0608a41238509283a464a279c5610aca316c22b842719ee19cc679443f822212d43c6843f099a058465485cf0066326221fc55f0bbe179c657879e8807165c219840e8253008c2b1856518b2126424d8c8705922a52011c3e9022203d42b1855f0ac204a4201843f0fee475421b843d0022008c05483f51cfa32a468f862f10a611fc279857718c6126424d845f19222a7c7418241235a1d842ae48538ac6157c2b087890f221954a0884fd18c6126464847f7880604a43eac0ad087910fe25f84030252214c3fb80ad087e086c10c80f5109a11fc20487d490a7158420185770ac6084c2b38c79042212fc426847f081204a407a87d589f218243ea484d8f2a11cc27a47f7897e13443fb44f389e611d411447f7896a100c09487f68957159c2b1856109551fde8ea843d01521fdc22c8d2e8fef11642dd855f1a06326c01d822914be13cc20c8d248fab044422c91d51a79100e27b84028c67109c67945cf8b7632b464c842714bd100e3fb80f50252173c28f83e909a213ec27c85510a9e18cc3ea8403193a157c22b84591b06340c8d684f10c5e26d49bd44038faa0fa409485cf096a03d43fb84fb09f2153c20186330aa216ec01d8a5f08b21064213884b136a34944d38cde8fab12d4201855109a21fdc08881290b9e16ec2af8caf1afe00ec52f84590832109c69e8e9919e613cc7514633822203d42b086430dc618cc22b8ee48c67180c93c862f0c65100e2a884f909f61fdc2e785210a3e147409483e9022203d4763884d0806180c93c86338bbe1f52201c3e9109a32b42af840301d618ca426c56109e218bc7488419139918ce32a87d50c661e7a201ccad080619c422b8eca8fef03d408881290b9e147c1f4855f08764784011845708b2350c69e8c9b0c5e46b42a786428dc727fc4e645cf8a3e04a41f4811101ea159c2af856109ee133473e8ca90b9e47844ed8c511a3e18bc068845f235a3a0a2e7c4f70a9e133409480f50ac2173c63586e318ce190c3188e828dc703d41f481290222147c29084f7099a39f42b085cf139a18bc654855109f213ec2af8655109a1e7c3ea80eb0c671f0c27984751dbd18be2ee86e30b51))) (q (q (ReplayFast.packedGroup 6 0x95c34580930ff609c41484093878e0f041458b52800719ec6cf83c3078a000c709811b02f639bc01b8093062e4be40bf8d671d0e20143f18dec81270f141e180031c26046c73783e31b3e05ec01b88490cf60bb4067825719520edc71482630ffa2014401880d0fba20b4146829305560aa430b810b04de0cc4197800d012603fc17586911d0e05740e9820d110a0f2c3a483b082bb0ecc05b83af0e9208e48de410b87860f145b440038cf60bb46cf80cf02160574714832d04ca15f4001415d821619ec6cf83c707820574447817f006e00c468e82d119ae0a8c07b831d1d020b2c74386130cc216d20bfc67b05da367c135886f0b720bbc74388cb1d01057633d82ed1b3e205c0ae857d0b1209ac00282d8821719ec1768d9f019e1ff440b817f021638a20bfc32d0fa60014169410b8ffa05742be810a82bb205c406867b05da2b4414982d100160c7432d82d882170d343fe8817101a19ec1768ca9019e0f0c1db83c10b12185430b861305b20b54005815d020a042c199828d1ace0aa45bc868919ae064c559823502fd1a261e083c316f23a041518d1d1b3e32a406783b70d122e0416480ef14791a263d88885041a08d4344467b9b3e0f0c33d868d1c8a0bdc5ac468d8cf60f0c1e38e4507061a1e6fe8647053e0a747348e8108a6347233dcd9f07860f141e08e131d42046c0bd92ef05ca39bc01b8d670cf6229418a81750d0e40ea345c39f06ae1a8a332c5d70bf1196e3408e868c67116422a8fe28b971c549284567846a08e4510453182ce0f143cf928306960d9c1c789c489e7096404a87c889e313c42798e791d9a3abc6b885308abf15b42b7816a8a63111476e44f38ade13c42b5844123d63aba278cd3909e23abc36b845f1db913c62238d38897716f45af93bc89571ea41ae88ad106a48c441944778b924da2219c047018d100e2d9857b25522f0219ac353059e1b543948335114e3bc2200c24303f10cd640f8827272d0abe2a282312405082e0da82450a9a07e2102c6bf0d5e16a20dec3c70cb61e7a047c241018607ea011c5650ac6159c0478023095631ca0b5c5df081d008e01181bd09ee023c0b541bd8a92008a0dcc1bd0371008e20082af0aca15842b3808f18ea008c34d877f040a082c3bc8c510bd60cd427784f1099e13ec27c8aeb18fa100c319807122fa0d341ac912b1815100e2b385630ac231e44ee89db0abe177c25986030a5a087490944018ac2023c2b3856518ea13ec2b0808f0ace31442b28c7500461a6c3bf820504161de4575840118fa134c45089ff14be302a200c561011e159c2b284f918e90cd62698022855f23e401185c70b96163c04791e1055e008c2e385cb19310abe6a184571a3d023e011808f0e26100c19a84010f121e143c3869b0efa08143bc856109a6130c26782af264a14b46bd89cd07d210cc10c821b0b8e1d8c51987c3185211dc27d89a70b5209741308a03137a281c4a0834b121e151c23a44778ac2100c04787c3185215945a28a1f191d100e19a808f00461f043dc857525c610cc5198476866b023c20183350e721f1427b850319350cd62b1856109e6318c2798403011e158c2b08531066a32543dd87b7188212ec6484335880619944598839114e207c279808f0f0a158c102820b0ac21a2c620833526e91a2e04785630ac21f0c64884a7058a2a7a298c4030cca22bc44b84f3011e008c34d87810efa158c102820b0ef21584298939d192114c63db87c3192a14c4620466580461a6c3bf87790dfd14c63c288a7115222cc40f889f10721d5419ad33d07560e7c5fa8b47184a460c95182cd066a303a279c403011e1e042b182050aca1f043e284f7187e321c25d8c590bea19a225dc0230d361dfc10287790cce1bf2201c08f0806158c2b28561190a1efc644440389ee023c01185630ac21c4c6494401811e008c34d86910802100c3df87b90f8a13dc3c3877f0ac608143bc8565191630fc64484bb26ce15942b18c3f069a326c1ab928b181912ee2b1856507560e7c5a19183184511d63ab929926e9100e2b084010ac6023c0118565190a1dfc3bc871308ea134c20144758e26324c3db87c3192a310427d8af125921adc5fa44038ac615846318565190a008c2c885990efe081410587790c0618cc03884fb19261a6c578917d0d6e0d7c5fa440180461a3c04787890f0a0abc33293251af6164401186b308021f049b484768803008c359859f0ac2134c4e68a330f8630a472384551cad0abe23c8531109d0446279847e811f199401189e908061024200808f0ac2158c08889f30ef2157c3bf847308ea0abc23bc4d3139911d635b86b30d5e13ec54e8bf5192a324c57883c125923102201c5630ac2023c08889e900461a6c3bf820504161de44508c0f08061adc35784fb17ea324c6318af106a6134c4ff917c8807023c08885630ac2100c4f989f50db211d423f44038046158c2b085cb0b86100c6314401811e044425d85630ac227a4011877f0abe1de423b86b70d661abc34584fb17ea32546498af1259231041e0879f0caa10046484477811e044447c85610ac627cc4fa86d90ac20444047856308ed12ee04785610ac604443c88477909e11d663180dd19d104464f484750976044223ac9e9011e1a3410d847725da11d2346c43313d2023c0118561134e21343c787910d1a) (ReplayFast.packedGroup 6 0x15cc43a88ab10e2158444086fb0cc60b1c4b64b6987ce0fac36986d516d1301e3c887250f1e1e9c2b083e707d20fac0d08219043613d42408c070a8a241c4a3892d127a24ec11b83bf02b61b4c3ec4c0787ce1e3c1f5821909ea1c9434d8c87180e23a492383ab10ea241c4a3893d11560d842d34c07858a0b1c46e84a912d91f663278c068a370f941f483eb190e1c94393852913f224fc48f851b0fb243fa648ca97099e3242200c1b30801324e24f88d69923047c2b883e707d2324c10d8c90992715c41f383e903f2084c648c47b264d32266f188e8952f133c54b814f1911323e1f383eb17964b7c4f3886d1339322e7b58872991315041f283e9204e110481b4a9789ae2a5a643c2af240608dc4834a978f4e15c41f383e907d62a5c80b90151ac2406480d854516a6241c9758529046e068410c821b0f1e1c943c884f5090224f4237893a952f1e9c34d857107ca0fa454b8539204e40dc6438907127e08dc393857310e6227c2258752990f0fa481b83e5204e1e9c34d82310ae621cc44f844b0ea61c9c4b24a978f4e0f9c1f483eb01ea4bac294820f04321e3c3c284f5152e0e941cf8907128e24f4474815b046e1b4c8ef834d247d2a5e3d389b3122624d44d586d302b608dc1d5923f152e23a2642c9051376279263ec479123131e61f383e9092231244e34c75858a23a2639c025002e155c0634c6387561a224d6c7290e4e26b262cc3b9077e2acc4bf4c5193ba2c3c4bf4c418aae24ea61fc557128d30ae2ab893886df05241b7831e913310b444c47578e4e1ea43ab421f843e1e7a40cc6e106890b661c182d9103209f2612c1b30721308e12a8037012e4a92533c2550b72184498c826a94bf299c52f468b85b60d141a1878f0d1530769af883c98370c2c95f4c0f961e260a26ec4dd13e930363c7876c9817268c43689f096c30ef41df8974937f06cc04749bb87ce0fa462449b98a9e2d8226ec3e907d61372474c3e707d226e44dd8b25137e128462488e8937311a44dc4b2587ce0fa4568453996a614e44a5454b8a962d82559c2bf16491dfe2a88ab285ef1dfc17b4bc186820a125d4c91f01ea244a4d4c3e907d626a407a89ca93d70f9c1f5815902b6267e4cf886d13d5221644286d50da62de6471886d11e52dae10791de87b3090c1ec4b25857a2c9229cc53914112da6498886d127914e629c89fa86e30dc49044b6187d20fac70d4b5f893e12244ee4b5396a614fc2a289f496a7250c29b893e969f02d43bc4b2585822c925a3c14f09c12d1616d8320968715345594b25961e26ec4df849511d12c8e1d29332963b14347be4b0f8cba0f9c1f480e709012bc610c821103f12bbe1f383e90caa1202575c11f28352b4632a8478956706d49754a9f8846449a54dc2db02fd2a56370834524ae4a52539c23f2609299e1d5875494bf1d545929370947b349c78e42fb85f60c4417b42fb947a3fec17d8fea947b0be4189905c943f1d9c3b0879e909321248724a03a3f62bfa4ffc2db06fd27f627784e093e7179c3758160866b2dec19a8ba093d312445ca49df873e4cca4edc53516c12736232844d1d6d261e3da93ee8dbf179c36f81608a47148c270490f89162fda47ec35b06a22daa47cc61b0c3a1e7a465c15906b24c32457c35f16b522b62df9362863b0c741bf48a9930e22a459183ab185522a61ce8b4e89ff163c27f46b9a7864f1483e85ad20f51ab635686b90b5122865fb849f14b5037e1e380df015a08a244bc3ad1835223e3e6866490df23f424489de86c70d8c4378fe6909b115c426486f86c6115c7e7484d888a44c2425c68105b1212622c8fba904b11647ce481f947e0d5c51d47dd838e040c09747db8dd648d2124c249280d1f4e00c801101111e06313851f08791dfe17f8311062a400a17bc2f705fa0c3c86142f7a0420bdc803436d8dc20db23bec6d327fd1de60d183a503c1080629f82008eab2c3c5928b2f16391d2672488a28e7303ac16546fd859e42e2371c56d25591afe34982ea8d5f164432146a3a312221a347c81515e91a361de81590fe91a2e10c83948d131ea40d2853f258d1a1e399920487471e949c342f580a616c421482f4866b0e8c19a467b8cb2058232dc5970b3e0ba494a43af875e3fa422b8fd28c67061430bc235259d15f64c48a5d131647c44c643cb87ca09c478f43b788ba116c7e843b3888e116483b43b193824dfa1d7c45908be44fa1b1c45908be44ea199c79527aa0d22198c61f08790cbe880841f21f10b4e8e982288557115c31942918b7e16cc872428d8b62426205bc03704d61f6c05b428b8b46165432142718b42164c321426f8b1a1052132c25f2819098e2cb843c82ff1b841a3415d8f220e52093c5c51095042e3d7815b1b8649da049c1b103e9000e72283c3078e1a1c33d82ed1b3e033c1e183c500060e0c709811b02f639bc424803707c6024c7438d3f0d22359c17581d5020e004c00d8263187a201466b87e30fba049c05b81751965024e14480030706384c0bd80b1054a367c01b83c50786046c737867b05da16f4437867f100a200c3f18895104a37b46b383171a9a38a42cc809302161bbc37b924b1cf5042e8da83628127367c00183831c2605ec1e283c3023639bc01b886f100a1f8c6f68d670cf60bb418b8e29019e200c44a87fd101a19fc2de83e31092)) (q (ReplayFast.packedGroup 6 0x78617683e507d2123c49c8c2b1686272c216853b225e4afc84341ab82b2007c1f2801707ce0fa41f58927141e252c5a1814f0aae27ec270869b09ee27544f881ab141a2c949a589e5120a021c1fc8075085a3d920d5c6d307ce0fa43d585f50df622c443291f113ca129c0afcc491209056603983e507ce070c0af8a09124e283c115815911d20d843d781ab141a13dc4ea8aa113e217d4651919e83572c944f2848313a9069e1f483ca819b03340658c5082bf01cc0d3815f11d20eac117854707ca0fa427b81ab040e08043168f1f016207840d081a503ba096c2a492ea84030eac11785470402073c0ee420187d20fac10089a904b603d44d983f3135508061d587a9045e151c1f492f3040222fc46080b1105e20e41e5889910d62c941b089e284b726a44f383f313f1081e2fb88e883bb0fa41f58ba88357057c47481dd0fde20cc0d541dd82be23a43d4854707ca0fa42fe80b11e3e18b459188c1107206ae45d886a834f057c47483ab0f5208bc2a381c3124228141b083cf106e20cc3f8889f034e26c45a783a311f60b2450041a787ca0fa41f580f50aba27d439592f282bf070c0acc025002e0fa416382c5018e0f2a039c3e507d20fac2b8815f034e01cc0e181ab03ba03d42ae84e1023e05644b241dd834e01cc2a287a7046215cc439889f0fde25541d28779164618b48c2418187ce0fac5bc41598a8a1e9c118857310e61fbc30788e902b20b1448084a9058e282a0acc5450f4e08c42b988730fde183c4748ab30e4e21d43f48207030207740ac83590305077625482c7134106063d38545034a08c42b988730fde183c559872711d2081c0ee88750fd20f9c1f5886d058e08240ad80ef0301082625489ec840f081c16282c711fd081e3d3857310ee15841f383eb058a237c1df8649110906ae0d3807302be15143d382310ae621cc3f781c30ae20f941f483eb0356235c5a780b5122603d448f855d034a4af427041ab87ce0fa42428c49123101ce03981a9892e245a039c073030f125c4e94157890a278a039c237034e1e9c0af85710ac20f941f383e907d601cc3f387e910be21d42b9853309c2053c5b48b5301ea4bac29484b5126a08643c7893b267613d423684ed127901ce0d3815f07ce0fac039886d020715c4284407380e60d644a84073846e1e9c2b083db07ca0f9c1f5810309c214cc2b9887510e222ac03988691196061c49888d302aa081c104815b02ae15444cd899d09ea1c9c93985190d9a220421781a90dfe1c0c2e884b70d3e162a081c11f029e060c0ac893080e708dc3d3856105da0f6c1f283eb104201cc0d4810302b21b548f991bf2622060c37f825b020a16bc2eb8053023e00bc8d584e10fbe14cc40488170ff615cc66582ad10e2192c99d41038f4e01cc0d4886305da0f941f58931029e13842998551133a040c083802f025e1f7c3e58855096e13b493b848517ad06a6341869d0dfd040e11b87a70ae621c443483e707d20fac0c18cc102aa081c4cd927309ea10b44cb8795133201d424080dd11c501ce410823705da0f941f383eb00e6060c0ac8931029e4094818841d132d01ce11b87a70ac20f6c1f283eb023e00bc27085330ae621c443d8275020604bc3ef881703520b0c0d681ab055a234c3e48073132d0ab636a91f310961bfa0d4c3db07d20fac07a8551126a234449881a919d64c4213ac8690a6600bc1f483eb0a320b0c07a8551126a2da4498933b0e0647cc3469311055a1744082804f04ea04bc3f1880a85870f941f383eb133a46fc4e58423085244920d3c15f124e283c11b87ad058614cc2b9887510e221ec3f48863104222ac41c87d1129615444fd87571296053c17681ad136e069c4f8931b0be2268c16d832306ca32222f8c7530f5a08dc1ac88cb237e14e40c1802f0b5e20a20d3c1ad034e1eb41ed83e507ce0fa41f5886d134627541ac91f3119646fc2f985f10a721a0440e8423085210bc89147d187d20fac3e881a5034627ec07a89b68fa3249c11b8a0f0f5a0b0c299857310f620e44388757924e1d4c50782370ac203544c28de3156503561df87d10196035464242c3924e1d4c507823702be15c41f283e707d6138408f814f12960b0c43a87e903060d649d989a28ea70f9c1f5815b02b2302a161c7ad046e15841f383e907d620fc4fd934125d614a44db84b5034208643c787250776279427a8493092227c44828a0d02b61b4c16187d91309057e0af89728a731eb41f383eb0dfe169c0e3c6d51815057e34d8c91099e071c559823d0a721d4c4838b6906c2057a3a9c3e907d60eac8fd8545190e0d8439287270a52247a29cc3e907d6251c1d58545190e1c94393852913f1071e54b8c91099e1e9c34d857107d20fac3a985290a72071c4748c19248e21d4439887b1156227c41c87f3128e27e41d587568fe71fcc4838b6906c21bfa3f9c3ab0fe61d5c1b0891e92eb0f9c1f5897510da25f228dc947125a24fc4a28b69077e1c9ca0041c792561a6c28d8c930f4e071c162922f180e23744a780cb077e45d2603c11f004a005c0bb80c71de51d4e34d85710e4a301c9758539190e1d4c48383ab11d2324e1628c9292c3246459289228ea71a6c3928c8712560eac474896f0f4e1a6c11b857310e6227c3a98961192a0efc4a749618da61b541f383eb12c221b44a84c95846e) (q (ReplayFast.packedGroup 6 0x43e0398431021e140c4b485a50b261b2c0c386a10356077424984a9094a07861ed89d083bb0f941f383fd11d506ae1f383e918924c9a0c3c10f0303140c0c38968821f08041df84310b4a164c2d0859b0796043c49284010f463bc44538181124213dc41185650356220499d81dc8357192432789608303100477888a70f460efc1f383e90ac24984483877f123e1c9c44086450c9e31f2087c07308620f2c2d285930d960f941f383eb096211b447484750f461a840d58237021e1dfc0c084e1023e323c5e585370ae6453489c88750fd222ac0c28701183a231a0c0c2c7046e1a843d183e707d614cc2b9887511563bec2d382c50302082443684a91341043e3d1802707ca005c1f5815316d213847788533021d06ae2188201096211b447484750f4601cc1e582a70b4a164c365802707ca005c1f581ab02a62da44a184e11de213dc2a48c2b1162229c1f7893d10ca1fac28d815b034e47c410392f5146106ae218846d11d211d435080730b4a164c36585190356078411982c70efe0fa41f582c5154223ac47b85f522bd1466163801f07ca005c1f382c51542274404388ff00ea3c3a0f0c46d11d210c423a86a10f4601cc1e585a50b261b2c0f081ab8aae06aa0f0c3e507d6138408f88b703c227ac91f4475858e282c16289d3094e2402236c4b100e610c41e585a50b261b2c1d49309106a1fa423a846d128d12c62d2859300e61b2c21884b1002e009c0e18153024a0eb435090208963007c2c983e50b36005c1f389d30c12022c5e143cb92de0d7c48441dd8e4e0772100c43104020f2c8bd8ab312160d7c4c143cb840210c42d2859300e61b2c1e5892513062acc3d484b088db1dfc23689f9140a14dc71c43cb840210c42d2859300e61b2c1f487a30d4214641d4857d161e161c369938326164b2446b88b310724c3c41d89071242030c10383ca8b0f16942c985a10b3611d441184f7264d11d61d486a10f460f941f592c9095e08d43bd8b6908ea1dfc29984e1023e14ec647457d8f46242c96486d30daa25d228ccab312161a843d183e707d225e428c897f09ee25f40ad930b116221943f591f125ea25ec62488de8a332acc4bc88e9058e128c4c04201886216942c980730d960f941f384fb0a06146410086a10afa2acc4bc83fd87fa34122bec6a10f460ea49938b0f12fa25fc98e930a8403260c50289d3161e080228cc96f06ba2acc4a7443180e610c42818991096b125c4c4443180e6243421888e9096a26220d3c3e707d22c946248c73034d12d616282c711c2129c4c9443180e629741b084311322161c25a443180e629741b087a30b4a164c36584f7131226341f9892f08621f9c3f5885f116215f43be8b25132510c61f283eb0aae138427b811f0862263225ad2470a6e47ec4c7877f125d12c69848835106e1fa443b84af128e11b43bf8a0525ae27e2257c02707ca005c1f581c325ca054c98a446d87ca0fac61f84e109ee047c4f7843182b6246a200c5a50b2616842cd83e707d61b4c36a882310da24421fec5930b361822039c0730777140c1dd43fb85b60c7a1edcb25138d057e1f383e9091612940af89e4877725a4156c95b055a129446e42ad92b626ec13ac48b12b9080624589e282b3129c47d89bb091a2772039c07302b2080450082c911f6096e5928b5e840301cc0ac81aa83c30f9c1f586d30daa267a0d5c48713ba26ec25088fa82b305641f383e903560784100825b128a3124243893a84b7030c0d3420182b206ac0f0801f07ca005c1f38aa1010e08045e18938840309d400f8017010e13dc0ac81ab03c22a8412d83e507ce0fac5a1814f0aae138410082ad046623fc47588f70a764522156c3e507ce2f0c48b427589ee06ac0ac81e104b60f941f58c3f124a251c480814f04660804270425b8f4a1e8c5054201968608041f383e907f6086c12d86450902278448c88f113ae271c4f186490bea01d44bd919f06c22aca12dcb4307b60eec1f782010d3609d4156825b1a620ff447f85f511d50ff606583fd161e2acc48c89d707fe271a1fec9810bea25e2156c90113c6032c607427596860f6c1dd83ef055a096c4e98901094e282a12dc01f002e021c55085a50b2616842cd83e90da6208c47989ed139209d412d43fb848a07e21ddc3b907760efc55988e9080225da1f7c5650ac6279a1edc7250e521c9c4d692a303ba272c47b89f713f226741d1c5f510a50ab65a18201048a0f9c1f481f90342086c8de847b1232056c4eb4201803e005c0438aa10402274424a88ea84030f941f383eb040209d41fc82ad05860f6c03a88ff074624021edc3e507ce0fac4928923074717d48a4850d22890b0e1f383eb1ed214347b342ad91ee129c4fb42758b4a164c2d083e50b360f9c1f5882313de23cc4f689e700ea17d458e9148840316942c985a10b360fa410083f9104627bc47989ed04b701d42fa8f7484030f941f383e9228507861f383e9164a078410388d911d623c45a1855709ee23dc10088f2840f2c949a5893b090624e20f0cb250b4a164c2d0859b07ce0fa40f08907122e246427b8b430aae208c48f820187f210b429d914083c303ac592801f07b60f9400b83e707d20fac04384f703c2310449d89d711aa271c5a1814f00ea276429d8f731ef63da478a8f5d086210bc25884af07f60ff401d83ef2391) (ReplayFast.packedGroup 6 0x69e4b8826104be0e440d983db034e255c1d58928834f0f6c130825f072206cc1c98725034e255c4b18929045e14fc34483e7253d0f6e16283da87cf18b41f2c0b105490f6e16388db079f12844b543cb8c860a921ddd37b05490e664ef81cf077509964a682c1057e09941cc886e877f14040a1837e877723d40d388e487470e7ca044399890e1284477426581ce197413242d38c7e0a94164937a858708448ef41a7837e069a156c7b90af109d600b93e3242509c63c7878716d60e5212dc7ad1c3108de1518f21256a1dcc1a586c709cd0826277810c840f1c24389879e840307cc0f0c0a52511077608689f32505071e2eb85b30bf506b601f82a48357005c39b873b216506a61d28be0834f098412f873d0731061e2e086428307060c7a784232201060e20e841b1ea905663d88632819b08d4912891a804b16ec1f84017819a0ab400b80250a020562066c0250a02273c00b8c790199007e1209376802f061c4b6801711ba256c2478b2512b9005e1f389b512ba009400f83e5002e256c0d3808b17861c840c141a787ce26d44ae80250a0e122c4b44187804a14140c382c912d9061e484895b00ea23720c1c18307ce0fa47a2846b1e8d060e0128505034e007c2c983e50b36005c1f3808b0306181c5e14183830e060c49081a7164a122c48c41a7830e0eec48b4187830606a40c381a712d106a64b483e7030e25b44ad89b504e9069e2518c78830f061c47485930b360b1c303801f002e05d404383e507ce2f0c4ad4187830e494c1a6802507920d5416588dd12b625440ab822115de123c4ae4187961e257446e848f12b5060e280802483031e443b7415f885242d20abc6e10691054e3d38572821f1ccc85141038f1e1dba06ac72b221a440c224911881931eac1d140739eba3da420d8f82804b009406a890100e6278c5928a0b094e274a039c02501aa24040398493140901ce01280d5120203244928073137227e400f801707ce0fa42aa84f713de274c043807507f20b0c7b240d5804a040c06a8a0482074b2c03940d5804a0f9c1f48c4902ad03260c0802581920f9c01283e907d614bc9934025804a03544f680c9093a25a206ac0c912d20094592848513ad032601280731372169400f85930b420f942cd801707d2140c2aa84f713ce272441180c9268a2c94479808713ae01d42168f731eb6118431f8f7681930094039850309ee27245509233003e0f9400b83e7049e054a012c0250a06035406488fb0a06096c50084a7139d035624b80c9019b23ac24984a903c10326012850303550096012815f004a01cc48b92cb0936235a013c7b92499009603989b912ca040c066818300e6061c3f387e9106a00940878c750f5e3af2012c0d5004a1ebc1b083d2804b0354363815b0aca138c4dc8027003e00941f283eb156623a41e087bb12d215a42aa8251241213843b783650e662d840e0895505a606b40644187820601cc06686c702b6060c1f283eb030e03540d388e912d2155490484e1069a4e220d3c6c707ca0fac1b0891b023e13842aa8968830f040c03980cd0d8e056c36983e507d6043c63a87af046a246c08f84e10aaa26ec4ee82bf12fe13ac1e9410389c6040a087c34d06c2093447440cd819a060c49786d302b608ac03984b513221ee42aa810f116e493434d88e9122a23844c487af00ea45f20c1c0cd00e6060c2ac8991030e127c47041878ab226441f383e9189212144c541838ab60f941f586c7168d057e0d48920819b24240ad835f0da601cc06688e90f5e08d43bb815f259a0d7c3f488ab03060c4c37f415f846a1ebc1af83e507d60f3c6e98835106e047c45588770dfe1a6c27085330ab61554923894282a7021c5e1410f804e0f9400b83eb0ab215549b540cd85da01cc2d28027019a090c2ad810f03f22bc40fe81b305d20f641e48ab302a60a8c95a410f80e603342ad82ed09ae043a0a9d253110d043e2d280270f761dbc39982e90f1e1dcc1ec83c915660a8c92986a2819b01cc06681251255033616280d505da005c013815302b60d7c2b283e507d6060c3f387e90fd6217c43a88b12636057c06693210b4e14cc34d84e0819b0b1406a810f18b223ec06691b90342069426e415f84a248ca087c2c501aa0f24559801f07ca166c00b83e707d624b44a188d9077e152c2aa920901960b1c0438939127e13848ed91b9128a14448a440d5845608cc46c40738b4a164c03986cb021e283c4ca8187124e1d4c1af820107922acc4c283bf02be27c42b2820701aa077450485570a92252c4fd8125034e06949e789e481ab01cc2d285930d96043c50781870402081c2998995124e057c4f88565038e0f245598985077e0d7c3a987ad046e15cc43a88710fd2218c06a8183263604944a5877f13f60b1c28b94011419081e4ca892702be27c41e48ab3004e0f9400b83eb09c2054c163820682bf13dc0af4207941a1eac3bf89fb06be081c453877d13a9081e4c28a0d0c921eac2b181c7077e0f941f4885f11024c6c289850f22ba442c18882711c22424a0e3c3e707d61b4c0e34201821e01cc4ca8a0f030e249c1af87530b4a164c36583e507d623a43d784af046a252c1008aeb09c1080611a835f0ea614cc2ab8a091c724c8443a87e91156060c189853883bb08dc1158a090aae252a0c3c10f0a06057e504815f13a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc6e48db50b761b04012810724ca46a441e8847108613cc0bc88550fca22546c9919d097246ac9de862b034a1c9c3d18daf01fa025c23780ef11da1f22051c7011aa20fb401680a280a31cd423283a300a21c043ac83ed0d3a13c42b4856d0852107428484e5099e12fc0ba855f0e063a4c4528d6c80a300c439c86ef0e42139402884291bcd0e8e1d187490e0235aa1d1c465006209543ba87390d3a13c42b5856f0b621b443a48d211cda0f8404b84cf097e3a2c73985bd020e1bf4272807f07451bf62b7856b0da239b41f087390abe399c02a8c228b6316c43a48d208b63117c3a48e8488cb1a742788465099a336a232c775197211342328ce50dae33e2051c7390d3a13c42b4856b1b4616c426784bf118e37246da884710861b0408387e5112a1aa4051812e89931ce434e84f11b4616c421492651b6a132465f8dc90dfa365a3bac7751d9a1a7427884cd1cda115c1518eba8eef11147424775888a110434e84f1099a0a8c74247538ffe1f346ca47358446085c6698735023e067c34e84f1099e1d4a3acc739257d1d5e0188f1a8dfb16ec37e47539c861ce434e84f10f1615a42b68797097e13442848e351abe133437787230cfe38b42af91a9083a38c23a4c69d099a13c23a0c4cd1b451cf63338f088e731bfc39c8dc91cc20c3c3808d8a8e731a7427887391b3a0c542688d648e730c4418987378e02354239ac7011abd1cae00792e68e0733fc745841d1d491c0634e84d109e11bfe34e84cf09e11bf6180925a8df72adc1ad8b848de7178430346d98b2e4a02366c6cd19c11b5601b903a870b1c841c246cd8832108466d46c18cfe1a046da8cbf1b2d1ac62fa8b0885870b0c59e46ada69a0dda327c2350c9d1a7e0cb872106fd1a7634e84430d3d1a7636b869c8d3f1a7c22e82a31a5501fe029805500fd1a8e33f86811ce632fc70a469f88b6110c75d469d8ad615bc8f5845b08ba3512291c51f0a450b0e58f8b2684e30d941388a61068e1e14161468d8cea2472344c6c10d6213aa341c27305d513a62e1871709d119ee9f0834a8bf715ec01887fd100a1ffc40487d70f9a09dc19585fa8c9f056c6e945fb8bf621f403e464b816a318a317c06b1aa911f606e93d108fa19ec23d460f837e1cf494e46038de610f431387708bfb01548e445f7a0e60c0482d45f381ca00a22f5c0bf1c0d0fe62a881b507f1164e79091770bd511ce30f85c90bbe0fd400780110826105421e84730b2612cc8d6879f0c061ed423b45f18b7a0c2c3a48e028bc70b0432345a98b3a17842ef806f0051169e3ca87890e45169612a8c148b47178ca094017802e1ab22d0c01726a1081600b82048b37005c3a044b3802e12ca2c9c0170c5d06e600b81b88127005c04941b1802e06c22c5c01727e5161e00b93e28afb005ca0e4573802e4a4a2b3c0171c09159600b93ca8ac7005c36c4561802e363a2a9c0172645152e00b9316826f005c09b4539802e4b4a29bc017251914be00b92428a37005c3ba4519802e22d228bc01723f9144e00b91e48a23005c602450f802e2b7a014c017005113ae00b85a889bb343c79744b58a020dfa258c4fb0dd910c611a93d6843f087410f4231846210c2257c3c914bd11d63d5877c88e31cc49ca43ef8f5e0fba1b5c36915350a362df828c84930dac124446d8b6611c2235c23d0acd10ce052843288631e9c8d9440181a245e21fed02902510fbe1b0877687d70d8462343e986b64b921cdc3ad20f10b4e1b08f5e828f0ef40a3426587362cba12fc1af26c9068e16981a304ca097a169c2d30592127c46d43e781ba213a1e7c553011d0b4e4b5825f0346127413242ad8ab64ad2132c55912cd097e12f88db05a6068c2aa824f055a068a12fc25f058e0f3a12fc0eb04be09921edc24b0af10f2e3dc92a684cb0994153873887771b1c45e425f84be0eec0d142d392ce0b4c24e896a85a7097c16981a2877718fc1dd43a39b964f720d3c39b034d0a2e0188c3c834f0d3c37e41a38516069c1ed83a312ae25c44a9896307de14ec0d189290796236c11c8445260d0e8e200828b034e0f6c13282a70b2a168c12f83a30596190c15280c3134a25c44a989290886068a1d1c28b034e0b2412f897112a6236c3d483a31066227c1f382a50c5a110c4ef43e791b64dec6e8849f12cd0e662278f5c8517069c1ed8265054e0f9c145839907d624da1ccc39907b626941e58265054e0fa21ccc3fd0732254a1fec3db04ca0a9c4a483eb87960fa65f582ca879716542d1825f01860b241e54399873216542d1825f05920ff4494439987b6099415382cb12521ca43d48dd112c6236ca04853b106e20bc942428b834e0a2c1f58399140e0e7c4d7439987d610c41648399073e0fa2218c3db04ca0a9c16583db134a16542d1825f07fb030c1e543ef92e20e7c4a943eb87b626942ca85a304be26f41fe82a507de0faa145c28b08030f6c4ab43fd81860fae24f88e685170a2c4b843998592127c481428b873220cc44f83eb05150fe611f93fc87df0b2432143eb8a82259a1ccd25d12cd0a2e3d483e7034e097c14587590c5a0a947ff894101861cd2145c25f0e5226bc49983eb054a18b411e87a90516127c164839887d7030c1f4c49f11c90f9e4b883db034e070c4d2895307b6255c2a381a3938620cc44f87a90346097c4ef83e7258d) (ReplayFast.packedGroup 6 0x1948f14929898a21b244cc1b51131249e39988be924b1e443b84923883e3dba44cc21d043e06cc44c41458e2a0ca209ac145026a00a2490c45708be3efa48fc42120e906ee1e181ba923b230c13549198ca2194c34485a68927033c249491787c2299a48ac7850f2219e23bdc5af0ef5244e5638fcc8a8b2e845cd854515fd244612780fc921f138c65d41bb811606ec3bc490d834607ec0fe80410361242e0dc852a921314d42a18b0291ef150447b4907871e0464175490589ae0b42481c3c50a2200a41138119069524067cf845d20d923ce0dc87d487670ecc4798fa091ff0c9c92f82ea91f7016c43e488d80b6479c8fa888c8887117422184551f951f9626d87e491f32ebc29e8b0491ef151c58248f5808636f2373c6e70bd923ce1d98fa291e3115422c8fb891df172495b4431956e10c40ad8b9685a7056c16948ed8786089a03bc03100ed23ae3c6879d0cf1239e473842b084e4392474c7871c65239e7a184251e9523961a489ff0695238e288850f06f923862158f2691bf107c2108f2e91bb23748a7842b1ed9237620f84211f11236e21d8f1e91b30f1427586e90a2e4a5212dd1d1247a096a46bcbe71ffe2f62218cb8508622ada46acaaf156a0d7456048d3881e10442c68df291a3177437648bf8f6e1db21abc8bf15ce2b4c1ab8ad8919715bc28b8326918b1a5419048c19626150c5f348bf98020d541b08c08917b1ba41a348bb8dd24a2a45ac5790a1122ce374834a916314e48ed441da1ce3d3420e90ec914f1de475a48a588823f5208dc11b09c1226636b873e80430064010488d804a105a443cc3717b21a8461a4885804a105213fc06504fd21f612081f690f71ba411440f58aba12fc07a4877970a2e845018b9a82e7419c0b9900e90eb1ed42af487394260d5451d487186aa2dda089c11309c91b8e37186e709d521be00b85a690d3168c20946e98dd21b9427548658a1e089a313c6270451217e3df857882e70bf485f4021804205ca429c70f0e3e08a2425c6950e7d210e4218f5108323d3a421c421084e43e241fcf41084e434a41ed12b0a1120ee11f81f490731094869432fa7b20cba205c40b0a1120be8448e3d1ec2106c7b6415f9e6a20bc0af8f36905f106c20e8f3a905720bc4158f54905f20ac21091069057107c2158f50905315f439147d983160644113418383061f6487c48238bda144a410d1911e3d20763708722902b17a45e0480b89f204323f9cf310856425a3f7c21b0fd7084c0fc47e78f1e1e1439141f183e23c94215907a83e310942138f2e83d707c40f582268e3b4eb41bf46718b821c74338923a8fcb05cc11347d9a20e10a47a847d1a1ba0c54804479f8d6e0ca23cbc57d07b91e2e3b1856e8eff00bc19b477d867232923bdc0530bae22323bcc18d0332089a3bbc30d20e51dd60d882268eb303e407882268eaf017490b475183b21d4458d468f902a2b5434747498e2e18241bf837d0bba2eda3a0d39314b10e2e1c582a486db4a0c1b685dd0c111ce62468b3e8e6b1cd439c848d121d1ce639a8bf109462fba39bc66f262506ae1e181ab04511cd65f48be309222f9a383c2c90c1517de282860a837706ec0dbc1b700510bde17b85f71fdd1c0e09493fa8917122c3818a41173604a44f447038946123452381291745122e5ce8bb51492122c0948ba484e30b6c138406580d201941134301843647a48c3865708fd00d601a81d723550b5e18082d68dfb010437e42af8e520e941574701862a4afa28cc519030d18be56b8b57268e2972012c0250c5d168e01285a288e70094239468d804a1a3213ac02504e9081e01282068dff009441546fd804a392a06fc02501bd1b5e01288f88d9b009453946c1804a287a35fc02523291a8e0128d568d3b009435f41bd804a06f2298c0250a611a4e012895e8c570094a0845b1804a4d5a2b7c025153915b601294148ad7009490a4569804a4f7a2afc025238514e60128dde8a37009490940b3804a02ca28bc0250d2513c6012930489cb009429c44db804a473a264c0251189124e012922888df009428d4465804a47e21eec0250a2d0e8e0128706822700940894229804a1e7a113c0250451088e012862f082501fe940834a804b00942b4856f277500962b7856d004a188403f84190ad6115c2208e9f0da23a3a10bc06124fd01fe3a4807e8243075405b407f80fe39b409084471a4104861518120834b0b246a9412180fe1ddc73640a397ce2f8c248849317d20b24529407f8dae3b34742845f1a4101462cc85910c0d0096012807f00a21ce43a492bf19b5009634e84f1099e1a7427884cd0d3a13c4268807f004a0d34111878b0ad215b410b8797033e1424391855f0d9901fe0288025069a1ce434e84f104461e2c2b4856d042e1e5c01886ff00fe134426684bf033e142437787230abe1c0c2de93490d4619fc20e8e9280ff1bfc01280510e721a7427884d1099a4afc6b58e8b02fa00940288739257e1a7427885bd26521d5c004807f00aa4d7427281210abe136c6b64051998e009434e84f100a21cdc0be84cd0dde1ce46d184c909ca157c38a8da91b92107436091a880a31a74278805109a23542028c025069a3cf2012c69d09e201443a08051198e1dd468580a309ca157c6d4841d00aa1c046a883dd005a327c39c869d09e2089c10b856f099e)) (q (ReplayFast.packedGroup 6 0x126439c420391ca06ce76b8bfe81eb2e845c2839f16f5017e38c805e81570ea41d38b3c80ff266420a405f80fe023415f80fb01e603dc8998ee7003a02ac1ba86e100be010437e8e970a2213c448182e91b1a0a9202fc08d00fe0afc07b8ee70e3e10c404680ab06ea1b8403f80fb01e603dc8998ee7003a017c0218cab0052240c26d838b05d2164495b405f8e3e023405583750dc201fc15f80f71dce080c02f80f5054a189414d862910a503d604680f7055613e404685010dc203cc773801d097e157407a86df036625a202fc375011a0afc07b91331dce071c43e82e100be022c40a834b043217aa218c2a50eda18a44bf42e19fae1a4a0d9c12912a61e4417040ab811a0da403f80f7069a1c7c28084f90156134426a82aa8157023407d80f322661f9415f80f71dce06cc21881c101561b7e046806311ea188420a85230b4502ae04680f7086244cc77382bf01e61b7c02183f50b1e02ac15246df85921b7c23d898d27a6138236fc2ab0a6626b4200443187160c9a0d9c1c71fae232c47f407f8e3201fc031808b00821b7c47a808d1dce1c7c36b84f90c4210542d185230879034e99c916917d901fe4778501011a03cc07d843106d21c7c4be87210dc20b248998ee7003a0d3403f80410dfa13442728e970a2206cc1a589c51cbe1e442c881ff0c8503465f68be52672235a03fc97d0dc2023415f80f301ee44cc773807f0e1e034421e85230a9e07fa068c08d05923124068808d0592034a387c08d226603dc07982bf00fe0a7c1648ee70c861644387827305d20bdc460832f127f125c49c48c1a66a230446b470f86621574221407f8592381c77c81c70ab608644c6897b127e01fa218c72109f2140404680fb01e644cc3f2871f0e1e1b5c1ba82bf267e0a7c1648ee7003a0d344b7832709a2053c4b18641135e11ec21e8c8d08620cbc24c88a888630234164807105f610c24d7c08d01ee3b9c706844292c70b244b1864292df0b2430d885312de16444e08683066211ea4d6ced718710ede4d7849f13590aae15583b69363128463d49af94ea127c2428a70935b121476b8541152526ae551839f14d10ede1db913708be3f324d4c679234e4d624d2c6d7030d268e2de9172934303dc1524957915230a476b8956933f3e4c223901685f730a424e88a885ef0bec17b4899913207d24cecf9f08b241aa4cdd0fb088e3efa35ac2df0d69266690785a2932f1d8c3ae887a932b28cc3e386d6932702bc8bb461d843218724c8c49717fd263e24b8bf6931b11ec09486570d4d262e1878e3693131634931435994ba2d5c1ac8aae927f0ba49818692902b205494093d5241e08a208bc117127d26162c7829a866b2db419a8b9e869f2ac41a78ab491db1e643c6872290fb06d443e423196b208c45b1487d8aa221f208cc119022e23b4172498394ba503c5ae48d58c4610f21a8c35116e9189e35d8a328c47188c31344ff899a10f4260852c879b13fc519423196ce08c457b4205840a169a0e3c24124bd06160e385b31b0d034e038850109f22ab43108c4924b2034c61c8735024a0e9c1e681848c4318840b0865907cd22be46a88af13030d8496848af915e2e4243ac87506e925fe399829a92fb0f1437086d692f716345ef49798aae4e2a414c641105125de24c8483174925d680e906f223e444443c8dcf1bd523964728b8e92e71ed43b749718dd21b0243dc3c510f525be141937e92db18ec374896b85061b024b4d3590f0208a2438c8711725253e55f894f171d0abe5d08b7b17360abc57f49678b2e163c30349659dce39fc2b94963850617b41ee4961836602aa4afc0af191a191a2b1c7910d32158a1aacab916de0d545c3495d83ae43fa39ccc27073e325a069c0d3166e1ce45a5495b8756304a4abc491165125565158a928d631ac458349538ac611fa4a8c79108fd253e1b08bba91cb17d45c8439585b60e543c788e48d5f167c357494d802648b2297c3390a2e14ba483c2db0725187610881f483571ef40d54121861e04821dfc14f077d024e0d180928a33187428c410b86c2042a1c4c547071113a618c84e88c371a54483449384da124a1dec3e1184504061de810087130e941c445698c3615a22a5d2970a9514be31e81a30ace14bc2f64947861e0c44808494588ae11048784941928e25023c1c2730f05240e02f8902927324e44a283a907562c5a45ecb6306b62af21a1c8bd04ba0d0a452c45d08aa3efa221c4431149252e56c8125164d25262689248928f115422d90e6904b209483046fb8df62d724a2cbdb075a2caa49ccb4d188a0e9c5fc4573a52e15ca420c35b15cd18d6420863491e323c449c845d1f6d20e641c90d89287112c8774941a1ea115c871493f8232089a49ed0d3083243522a9c1a30aa524ee57f8ba107562e1249bd1a30381225e49b8896927323c4871487190e22b0a37cc9390df22f6c1d08c168df31be41d38bd492732cac37c8b20926f4aac1d5839d1705225e5858afb15f91fde1d487a90fed078e96181e28237046c19341a983522f42132c265112d100e2018f52926b0e7461047178346161c38b90a29267161c45f40ab81560a6a489cb1317b20eac5f64403a22e41b42019104914b244c56388a48dc71b8c11449318b0e1192118c3a5046124be11a84ab875212aa496c7b70ee110e605684389257) (ReplayFast.packedGroup 6 0x19044b64939a3ce25aa49ac26d019e25ac36082b90595105e21284271ee90cfe1e2897b082e47bc32e9177067e187c3538226923f068c32085130edd246634a93009047068c3208822871f089c1c785ea920f14441a548238ede1e4441148eb83aa3f821c9c393072223163c2937c91870a342de85b32279230690582ca91434f4432e82ca90f74cdc2764873a0da22b487f486f977e2ef241fc935186d20960da852a90330a0413f861b09251f56359875d0b4616823d3d20d00bd1e0e93e873f858a1cee0ce805e8e4b0c9c270878302351c3e2b481868dff1e3c3ca87990dc51b7630f87d48233046417346c38cba37321c5c38b11411a36535839d146918a639d89068c4b2d6457b839d16b5166e78793cd225a108c89e44e788ae111487d44438da2110a1afc07f0032006c1af424b8496501a012c025044e088c0708028892f1ba494140d181a2140c16f434589a20aaa16fc2c902d3125c355415382a6247c79241538832109c79340d181a214040a9863d0c7218fc0b480d10f82068c33682c7117222bc46186e9068a0d2443d82df04221cfc2a4857881c7038c20844b3882a221400c81c082a70344280815302d203443e084e7058e22e489584b289cf0b1c9d144b3922a469c475856d1785096e33c86510ca608120b4c15311ce054c41282a302a603443e088151f7a02944d441538ce6054c28080d082a70344163932f02d2054c457881526da25020b4d32f09ee19bc78f82ab1f7a1a9c2bb8549117210f421b83c501521c3a0a9c0d1058e2fac3e082c90f9e13dc47e93e70af2250410888b92746230c1a488970bba105442140d18d8612cc068825b0f7a1b741e2881902ae1b8410c821102d21c8c8ef84e70d36166c314862d0cda0a8c34691cd0e4a4ddc31286fb155a2d249d781f102a60c0c5b346dd8d8612cc163834e8db7133c478459b8b3602ca361c0d10c52239c4a1462981a2096c3de85ff8592469c6a9459b83461944329886e8967034412d81a30f7a12cc39186db0dba159c12d80d10f7a068c48c867882a71e9c6458152871b0e3431444b38d86096a1eec873147d080e0b7896281a3096c30085ff0f7a0b240d1866f0e2a0b0406883c5152a055c28b82211e06254c6a940d1858e19cc101834f01a235cc00140d184b60b1c101834f0ce60b243de870b0e2a19bc0d181ab0c0217fc1ee86ff045212cc7de905901a220fc1ac80bd11aa20521acc913094a24e2101c2c704b619bc0d186730e1606ac38a86010bfe23041ac820300063ef49278871084e0c8e66a8cfb0e9a33d2101c25b0cde19cc0d1870b03560d642ff86010e2a23043de82290966080c34286230b36053c19142038c02068c2ff87bd0e1608a4259820286b31c540588359064205ec35f4359918a0d62420c9451592210452e496381ca346a489ca29271e28b2055c0ab122525167118c34907b02a421e425b858e096c41e88b884b7096c16488e70d55096e16385ef0a1244ac12d82c9092f126c24b8a4684b72e145cd8b9f04b62db24a1c2a3104b198442488250b66250c40d826692871ffc3e685f90bae427c22c8fae926f02a411343238a2e15bc19148bf917e11c49f8490389a21dca461c8b90d1622ba224c449118611844a141e78276079c01280288893439c87a844921e123f626884cf0651235e1608f208d8b1acc36284ea9187438c22790e09183068c28990a28c6b20641a743598642348c194435186a20d622dbc5b70c6a0fc245ecb8516ba0d745cf41478196051a429c6c3069f0d3c700416ba7ee05aa40fc8c304cd20564a2922b21cd019600d80648fcb29043e8cb95092a2e72314c6290e7d036e12780da8e1f1c3c23f4739903e292a387c5df11091b7e97f8dcc8d9311fc072927e8d4b14e4275465d8cba1a92355ca41093e2e6a352c0e705751a163398f1e80cb00640e080648cb74a549104079806601e22bfc11705d50d7e0e0802486a71aac2bf86a486a30d44560835315610d461af83508c4b22f45c6434f91fa0d3a310d27f0036196a303c5df0c0d17b63e8905e8bd7045c17444db84e64752218c84f1aa50e2e250849d14b10a6622c91028407157415540ab815630dc1d68b2680bf023407b8299054a017c1e183c704061a1407b8f1e8533023447780f700be0f141ba82ed06fa1bbc3908003053211642128d3a8533000c22c80cf1a0e00f49df8d3a8407010c773898507e9057645484a3185103d62128e5880bf017c1bf80f50d924adc02f837f01ea1b2435b831906fa0234164860b057e03dc773801d07160a9421882030fb6183c14c843d09d61ba4310931f0bda08640ae4431811a03dc152837f0d921adc15f80f3003a3c844a988208717023407b805f06fe03d436386c905924da4267844281eb017c1bf837d011a03ec0798ee7003a03d402083171d2e240c3ed87870a12134492640f580be0dfc193805f06fe0df4908808d057e03dc77380f511de0a9414d858f256d03d61a6805f06fa0dfc19e833b011a03cc07d822724220afc07b80f505c30a94101c6471e3d03d6908808d01ee44cc77380f512f207042a484e127a6110a07ac0f512d607f449b84e081eb0b243e386d705da182c28484e3040607048d184e10a661a9c07a420385da182c0fe91870a6612fc07ac0f512ea080c4cd92bf076503d607a8c43092e))) (q (q (ReplayFast.packedGroup 6 0x1b7449b8330822b397c08a81670d9911be2cc86e525290c1e13680cf08dd0c162c9855d060a1ddc7f74305860e0c147fd45938bda251c83483131fd9162e3c386fe8adb417c95f90d2847708ec934455d86120c0c18590208727056c842433ba3960e4a12fca3d06760a8c12f43938aae07f219fca7b145629b41ce8a36867728f414f82a3003e17248e592b70982140426685030676190c566837f275a22841be862907260cfa19dca3d003e172428184cd0a0213dc0f283f5256e472c0d187b9270a0604396873306fe1ee4007829f0546007c2ae93ad06762284208455d802601249cd45518b92472c0814545a03641b418a911a89df14d42a18b14897f213c23d8659082912be3f780c68923086c479847a86b30d640554213a2ee3c841094485890a502c894448594aa123452d439384120e4c4544401951628741ff8a70867f0cfc24d87e487af1a3453c428d91860a3483f85af20f50ede24c848309362a3a1d9c7ab0c650ec62d982a08727129c246895481c7038c21284271f150cee31d8641078a1ba44cb833a83cf07b40f343678eba1d8c315435f88fe0c043f5433f944e290c5268a4924e2291208dc11b24de19ea19dc6c110450b0e019803b1e010a2e05e827d818a00a2109c47b08f203949e041038ab607f2069c21b042607d200fc28b05860d941eb83d507820a8c00f897905da13dc280829f0f06040c0f280d312f61abc37686d70c8616ac5e181f1274222dc442881b0a921a9c135835f0ffa20341c0827c85f709cc14b843c8587040c4bd82a3003e13dc14f878303ca034c5e1810d1142103a145c01f0a0614043ad896d01a5097e2ab83bf03f904f619d833d071e087c11340d3827a007c08182a304be25e42ab824522fe462427888b701a5097e12f82c512d1097e00f813d02060a7c10480ab04be099626783190725097e081813d003e02ac14f82090a0614041be824f85b64844268839284130b0c41f820912b5088e1e083c302a108261c083a5058506a66198c6f07562ce20aec5010c1504f6151813d099e093a09ec01f0a0614043c18945053e0a8c09e82ed049e26742ba857709a212fc2a492bf064e266c14591ed0da24f2497f8818827b1d6c4b440e39ec610ac89e401f850604f439081a905461e0c625813d02060a7c5e193af0412038c165805b0e3213e400f815d04e60e441118369062e15743924223927e4eba071c65d09f21c7c2b680e3081d08264058bc282a305443aa84af04c906a6151878302060d345c28b9d173612442548ed7172a290442b854482a312bc0d48754827b0a0c111837d0446040c1e2813d132a1bac284413d84120f1411181030f8e0bb44bd91c10f060a7c151834d0a1205c437586d7027a0afc02d89290fb60e5418b8151097e0bec9d7828a82a3138427788f8827b0b2c09e84d127921b0a09ec50903464e2c12986df02e20f1427784e1027a0c5c0a887db004a164c13c88f2844708243c181a305460d34111858b23ee310c242840084470a8c3c1820918960d9c081897b0d5e0a7c11184b11329088e1658c4b06ce052419382230336097c2ae868312ea045a111c14909f61c92104c2830412040c3c1829f05460dfc1118551028620ec11f923700b60cc416591771b99088e1bf837702ce312c299897b23820d342ae827309f6088c12391f7119222344ab8e0d17860eca111c37706fe0b2c0cd8dcd25fe0cfc32e420985060a8c3c18c4b020625ec14f837f041203ac15f805b048e47dc11183b10915082635792f705960dfc0cb8dcd09c24bfc104865c85171a6422c906b2026428487e90af1e9e041c1f1828a85f7068c1db858b05f50ede165865d18720edc4d889aa84bf097c47f444381c217ca081c1030a02040c3908a3d058a068c31d8641020615f435d8783053e0a8c02d921f1e3a4ebc221808f16fe128c9da444383e24ebc2ad893909a2105c31240e38cba038a0dec1a3011e05340d841038c82068c15181030d661da43ae8763037a48cc1078213042a130c3ea852d12a6110a0decf1d034618ec08186c50ec61d743c182a3189622c40de8bc28b43050c0fe424f914a21ca081c29f0206155491985030f7222dc3b7891f049e0dfc27b873110220c5c33d410382060a0e1628a3c84f711fc070833082070a8c3c18c4b04f6242402d810306fa13ec35181e501b210445e193ba82070a7c15187831212016c90f88c10506068c15f83671286040c2d081e50a1224a43ed86e7062e27f2494cf2112524f22242ced7093a12142a18b409213373413dc2a3053e1e0c46081a304f60b2c02d91f701ba487c1be8509134e250c484427b853e197497f83d10346190431d86e9053e37a432e893504f6242608185a091830dfc0cd84fb03ca23046e680fd01b2104447ccbc31e3923068fa82cb0cba4bfc27d810c83031e240c0481191820df234ec1170d391ad648488f88d333e7c4568fbe82071cb408186990d6a046a34cc4c5062e1a6233dc811064d040e3c38102850f19ec1bb41bd8bce168c0de82868927124c2d0441786220c3c825427d84fa105c4b141ef83de07a4113497581ce37324b7cbe90942294a19fc279067d0a2e04a828a92db126424d8a4892d329042508b9c92c744c42158f5a8b174e7c8f3805b0482162c1134945800622b46cd43b3876622b44cd4943878a) (ReplayFast.packedGroup 6 0x170c28986030bbe1fbc24040a78c7e1edc8ec81a3035e170c2ad811b256a0e243b880b30992144c2ef818f014e031430184810276110a0c7c55b0582063a0d7c63f27d5029e15280af014e213a0c7c1a30f6e18fc3b885870ee6170c9228217058e063c0d780d1063a2bc431441afa3964cb40fe418f8c7e1dcc269823f03461edc31f87710ee6170c2898587248a085c0688197031e48dc0fe81f9018a086c0d785a8842f18fc9f48dd9042e0b1c31f87b70592138438b837706fe143c1e2823f02ce064c91b805d044e0ab429844e189c2143e2ad838889c3156c27044f585924914272c08d01a1138625f87b70592068c2ac877302364ad43b885c30992161c28992450bbe0344046823f028607e410d80831aa512fe3db8678892716e440f44918b8a1bca225d02b0896409c22790228917110c3ec414b8f1a1e4c3b7413d8296012a08cc13d02310ebe3db85c30eba18dc335878b0d490e3611a86d306c23a6a185cc671dae30ca028c2c900a231fc27c860a85370f044294187858a22e2056c3c1078a22e2028c0331dce0b244b380fb01ee0afc056829b078601440c3860b0e2a376416281e5226600740798fbd1042382c15583af131a0c2c27283290df6140410f40ad8592259c028818713410146164860b0e361c2c38a80331dce03cc02880ad08fe31243ce86970a9e2352056c0f70066376402882c912ce3b9c46d40518592182c38a81e500a200cc00e8dd901e617041628953071a0f143c980031c2e25cc1a784d101590e3616493b90c161c2c1c6889a882318d44574399939a4d3c694438d8d82009a1c4c78912490dce5b184a514710cce0188dda81d3004c00d808880bb017407442fb96f62bfc520838917410b860b18b3c84df1404281837c823b086c08e42639ef6015c77f4249971e3b5c5da424787fe2eaa0b1c5470a762cd209cc24103f604e40a58162846f17141fa421f8932263a101c26f07e907760ee842b124507768a884211f1506fe27b88d28377424421190828367080c284419f8a2e0e3411441638aa607ba0a4c5a3082902b66ae8e2f1b32390420c8700810712040568083043d04de3b48632822f1ac457f40fd8e2a182a041c527087902060d1851312e501de2c584f4806701dc04082470066050c04180c3012501de01980c3091500ce07e80f7059217dc08b814901fa01dc2828167048e0f142d8816302ea0b2407582a3058a1d640d18137009a067c1b984d70ee606cc45e80ab006506ce0f888e7275e0c0c24c8b64833f065c08bc0fd00ee14140b38163048e501c12484fb231a140c1a682c9022e043447c4117834603c406083c50b620b2478e8bc3033e00a420a8117263d067e56e801b078a1d6416481f1275e067c62181b30a6601e427781bf046d06ce76b849917ed067e18787251e2d01de07e80f700ed00ce7a090d321ba16ec0194165861e4d7208dc78d25b101de16280fd0546030405d81a302c6141403b856502921344317894080ef141428184fb02ca0b1407e82a3053a03c405d81a30182143c058816302ea0b240cb82d10eb23c74164860b03462f0c03b81b90822105413184be80ef0134164860b03e21ab4176834d0d7203ac03b811b099e0c643638897231e0bec9e383988237046c29981b3188505960b182c90a06141430593af1e3901e63598698806701e40198cc881fb1bfc0d180fd0442035c06c813701e6492207ec6ff02ca0b14164850501fa020c0d18081037606340ca850309f6058c12382bf0f3e23f4194831f0d8e067c0ee833308fe226a0cfc7c70f361a7436b800282cb03f417081a3031a0654282850309f61bfc0b182c9057e0b1424881dd066611fc0cf85c709264e640b2419f8592067a248c62f09221b6c18244918c16260c42442e181fa0afc04181a3010206ec0b182e081fb091c07e430d861a364221cc52108710aee08682bb0cba2cb2245c503048e1b9a08dc4e10cf6149408d416382c603cc95b858d09f6140c24581610f3a0d0a245c163256e16542c7858d0592020c04084fb0a061de40b0849111350d0e16480eb0915067e182873482cb490436c834282c71d5412386ed033e05940b181a30a6d1d5612386ed273e067e26a819e8ddb067437680c30dda050c26688fa8b5b16cc2d785ad21351a6658d854317f113be27786988e932ce42a38c6e8ddb0b1416486ec8e5b264478e472591ca0e9c35846ff848e06748fa82c90a06226a376c19d0a0613341a684d3048e1b9c6b88773132221da373c2c923ea226a372c26b15b6268a36fc7930ed91a6634c853d17e90476110811d08850a6649082991f8d1b760a7928887333d841cc8f5a8897118422590368daf116422a8d348b27164c7cf46c594a23b5c52c44978fda2aa2249c7630eba18ec2e388bb092e1a44249469989de2c5a14bc8f70d322c2a0dbc391052e06da111c3c504461b0e3178e268d6715042a38b168d33150c5dc430782760c1a054c0a912a51a365ac8b67073e2d6a341c2690b6637da2fdc5b30bf501f63eb800900f918ce31d8767105118ae97d83048b43156c2d043cf836a0f3a0e3c0c3038d08de15f823686e708644a4414586e60512314c5c30e91180e052860283b717b40ed81d91f2117ce0a6813b005117b680490d703ae3ed22aec9930cb900862ae80210661164e95f8fbe8abb)) (q (ReplayFast.packedGroup 6 0x237c47042bb857643ac2108f4a8577107c2158f44856f465c8f942b3875a2e4c5b383a71615076e0ed85ed1f72075480642918b1615f42844125824a193a147c4cd116d09ee5718a1b09522b9212fc25f0f5a1ebc618425f98d21ecc61a41b1986212a4619419384be41340c981b084bf064c81682a308b23e6a0c9c1931f3635c482684cd04bd064e22e819284bf116c82341b188ae40b20c9c4cd208d063621585b30062014c8cd8f050ffe128444741898bae1a0a0c2c0ef0ef505fe3a0848f094a2fba033c10d0cba019c15d411989a21354001811909ae1e4c1e1878d0782388406182a30ed6225c22b8e5c8233049c33084d70f261e341e080b105460a743b684d5000605ec6688185080e0bb471b88011122065c02f817f1dd2396408c85b51dc506161e183c5078223b431583210d1a1b0a0bfc5ad019e175c40087ff11221f342fc842919ea33341918ece824f033c13683c50782120426a838501a104666d88ee2822714041b4809996c628e42528b5c81173b5c5b140858b8e0ebc1b3407b8a6a14ec5dc406980d23c8c832906105ea413a034c291115a3d0c4ac909e80bb145c08c4059806e061200ac27b0da1001e01783150975000682e8069213a005486780011e7e10ac02980071f6603bc8cd4007a0ba00548678069213a175c0008f3f054615ec86887ff0f9a2c42000c0590346417400a90cf0b6638940008425083e4314863804300c6021c0ba8195033206740c6900721820c240038fb3099a16c4866802901fe50140ec90c2800f11ac00a90cf000210942214001a0ba01ec01b8fb300020a8c8684001a0ba01ec01b8fb30072401c01e90c5000200ac02c81a300d2427400a90cf0bae16cc71286670bf222243e58809000e0a9c0428087218e176420290c908d20294219805d060207b4089408780c6021a042c07b20ba00e40ca900680f701a484e8015219e175c82e85b300f61cf4868407b810a417400a90cf00d242742eb85b31e120054867866721a21164221405980d2427400a90cf0bae41742d9808b218e016420f809900f609a43fe87ff0f961f3420284870bf101ee03d905d006e03dc7d9409980f60054867808b218e417407b8fb31bfe43440c9905880f7005403d90ce8117026404590c480f73cfc215807a81330054867842500f603dc04c408b80660054867808b085623d479f408b806623d403dd05d01d601a484e8015219e3cfc029919a802b01ec0758015024e4174034909d01163cfc21385bf1c39049e26a90c480f70054093807b2189049e26a80148117120400a407b88aa110422c90cd219208047d9401580f600540bf8f3f011643142e285df024e1cdc27c816a802b01ec712817f1e7e022c86285c523420fd47d9801508e611aa045d05d084e022a0bfc07b00a237649fa90c5007e026622c8fb280f701a484e90c700b24174803803902fe06c479f8421013243140c488050fae01ec0778c031f65062682e867321a216e40c441b1a00e05fc33990d1036243040dbc2c924f906c682e85b900d24274863805903623cfc6ec8464836310845e9417fa18e05fc86290c7200e41746ec8f3f08420794860832506122d720c4c189200d05fe20c817e813300e42df83f1108e201c0c4408585463eca034c069010a433c2f082c1276e43442488464810b02640428f3f08560c8482c8b5c813341740428f3f006201a415990ab054e0b0415f82bd0af6097c3fe90d1101a184c14790c30cce2e3c1cf8492810b01a416082bf010a43440c9832120b202344c18b5d0a0e0dca042c069057a0afc03082b321560adc153825d1c4a02648608333010a117c7d990c3064241640db8625017a08fc0d888648667417401f80411f66401c18491fe813301a415e873a80d301a4867809906663cfc0308f21218e13840c9832120b202245ae804308364312199c09900d2433c82e83330af61ff43e59199092a2f5a270c66721a1026603490cf20ba026479f84c906673c84863409980d2433c82e83330b6602647908fb3218e37d43ff87cd083e3652264c5b30af6108c3a94333a0ba01a4867825d02ea3c8486383331e7e4a0499f858d0b2e067445d44c78b661d4c0c443338b66108c02a833288cb115c862417fa0ba022e17b92be80d31784140927f00d2022c7d982a321a205fc22b90c50b8a18220bfc72102fd022e93f80690bc20a0412e8e2508be4344339924b0b8214640bf86e108ca19c42b4870f0cbe158c00f84c7123d02260448033011512060288cdc88d7117c86843d980a249f20c9d05d0f4e064c803817505463ecc86182f703aa0f64221c8ef21890f664c587e102550eb61ec83ad07562d6a1eccaf707522bf21e7c6e302910d7e1568217031e156c4a042ad855a0f6410b93eb0d7622ba156c55b27ce085e156863f0ab23b9c04682a304820f3c198889b0eae085a156c5590c7e28f412080c30ab21b9a10bc55b1219063e0c784d327d507be18784de837b0a7495d414d8ee607bc8c086de814f11ac1e9408181020a8c053413b86be4782053c0a701fa4faa081c7871819020604085c10b864faa040c0a70ab6040c8bf9189029a04ec10b8051037a00642d4860523ba020210bc0a70ab228f20d7c7650ebe15bc352418f9ae2154208dc2c124fd029e0c780a70ab6195431f87b723b2068c3b9877103fa) (ReplayFast.packedGroup 6 0xa8c7c940cf819e116480940cf8ce635c47c984cd2036114480b814b08ed02b67c98f9f06123ed202bc65502d62b42024c5610b4d00b626d82a4805725dc9d84001836e0002001c46d1006225418486f70e960d4a000c0010006134c26a83290056000c26a84d300021e4c3c68215043a0f040fc876f044500ae000812726b6000a000c181000200b402483c100561cec67d402b80563bb40938ee90af61ffc3e680cf0bae2c42024c001024e01240158ee3024e06dc76984671a76015c1ca404987821cec0008049015a32d4015817a815b10ac05641058c2e246a056c02d0062033c0298131078e0f04056826b238a1ffc07587cd25821992056c0cf00a6175c1e082ed0bf501260168131000635c408c80cf0bae095c2668057009235dc76c8ced1d56132c1f086110ffa09b43fd867f1d81012602b80031ae2012467a844f19c5012602b80031ae2046413680491d92360475b867f0996373c28a405780061e4c10e80a52342163c27f40498e960464136844f1d52001c6b7402d88d600b40018d711b7e13346db8d0d089e36ac05280ac805b341c6e281271b76033c0008cc3005636fc01682d08057000c2e483f48003049c00180cf0056011c021829b0cc200046838cc31b8a06146dd40018536000c00881270f3a1e3433c80011a1a0cc2000c02b0006011c02180490cc2015c3c681270f3a19e414f8225087e000202bc127019e34046be8cbd030a064a000c1310006010c023802b019e095c02b800105fa041413587ff100e1f3417785d70cca10ac67d8ce3199a1a041f086190ff10bbe0018043008e049c0678d3b19e23ac416ac053077904c609385b31bad000609380cf1a26333c70f81850001015e00180430026003c09383c3078a4dbc17581310b32015c20984471d621324746429b85360f141e0826e85a3199c0c241318006012402180470056049c0678257196a351c69d8d011a52344469685af0262186433f84188537000c0218047042a1b9c51e418189a6000a093c12708860602136c4c10005099e2de807d862a01f202bc00300ae339a0c0c181036f13340014181824e1e3410a8579147a19cc0c08ed908ba35020c0c45f08b634d20bdc45f19e904c608281071a264dbc69641279806000a07ac2f52702125a056c181234101661d08a648007049c00180cf08ca33441688119031a34ea001c2ff00060a8c02c84591969016600182ff053e016405681b7003d02b615184591a2d0166093834d05de000c02c8e5919e236ec01e82670ffa205c07a817b08c602b476984cf11d902b60938e591b760c0c00180ad26de3b140ba8195026235f207ac3031c120d340678e1f14220cb41c1858905a901661a6805901d60e9c07a826d032a0d341e283c105360c7c317429b869a0f141e0862f07860f14194869101d20baa136c0590a0a03d61a680eb024e033c13683c101ea02b414d831f08210a6e26b88ec81eb0d341d38127015a0f0c1e288ed0d2225341754059824e0d3417f800307861e743c68215078a1e6419080b105360e641c286ef11da4dcc34886bd231622641ee80cf1b3603d402c43dd87860f0444b4385878a0f041c28a168733049c19080b1069a000c10a821d078a0f040ba8033074e06540fa873926de0f0c1e283c111da4dcc17686bd067e366c6b181311c9d0a6e093834d078a0f0414d8399074e065418f85050c190e9e067826d078e0f041d34399878a0f041ee429b869a0e144768033078a0a6a1c2c03301590c861a683c507822414476817b06422b14019860c85ff0e1400183c3078e0bfc4824385824e000c067838502f63344168803d0232346469d8d131a82351c15283110bae1a0414489171b490e1600183c3078e0bfe05883e50c8e0e62093c2ff070a366421b83c30f3a08941e283c7078211cc093834f00660b2c3398507054a191c2184127870a10dc067826d024e123c22a8c4a891f0b24272412788e60f1c1e08033028a049c165447385fe0e146cc8437078e0f040568033059619cc70542ff886e033c1e183c5078211944828d471a3205ec68982ff070a345c190832d161a2f245e3839f01022f3a1c2c46505a20f141e0838488d70f0439d446588b2000a22ac3c707820144165444380a2479a21bc0b102320b4220fc5e10cb5106e1648033157d10661f0809d25b90ed61e983b4880f21bc5d041d7880e07640eb8fc4880f23ac88b41d583b207547f24405948212245ca4185885606121f8c74f20890b6603180888507117c7c941e588b23e4a0c0c58f0879052e305863b07e217048e581e5060a4f6c0a582370026004414f86f301021ed42828501099a06043b787330e621a4c19884ef0506104487b900d21ae42b485e82d921dd052e266814a87e3189c30543cb912a23321d7c45f099a116c7f043ad8b721602002c00504d50e9e06882ca80fb00e443c935d00fa20121cac44507290b6618981050d020b621cac84d08b613348ac438f9b12469208ac14102290cd63c98334864b1ee419240878086021a156c34d05590dce028808c847708f42b88aad006608ea1b5c33d0a5d0da61b5839483cf18849104045808a079a1b3c7b7117d0cee8d0833a866b1a541c7416b8bbe05aa199c21b13190c963988a62864718fc1e54301866a2d72054c43d015210da17ac22b045a08bc50c42bd89ba)))) (q (q (q (ReplayFast.packedGroup 6 0xcb4192896d05f5062611b862d03120b240b48203a51e06fa0c4c4cd09a6116c8d0858f008e021c26a872d09ee0a3c0df8203003203940c487cf0416091421e857905af1e2442741898c5a1dcc926878907ce3be414e91d5005a225c285812722360e3c8364087846e133426a84c109a60e14043818908b6422a0c4c45b22c23dec81e91650cce00c421584cb062a12f40c487fd21e6429440b83d106560ce416b90ca810f46842c6816109f603dc0434385899a13041c242378b8a177c11b8609001e13e49a1438588be116c7ec436d89a61fcc2668357898213541ab842b22da459c8b9814b20910d5e7bf8f191f1a052c7c242f790ea0dfa03cc2f700f10d2650b868f094e0d5a190c3190e960c6e838814b22250c66093874d07e10bc642d847885d70e2425f42e9921e12da172c2eb1f220a8c174900b201e116c17242eb85d2402c266845d20190ba622c8f910546115c80742e5899a403215cc2b927a9078e2a381e31385098615f843284872b0c1b08b9283e3068c339893283d7161c0db408b81162d6a03ec5af00f9001618885bd0cfe173c286889d1146215440380050971079e1ed88b706fd07062a08bae837b0a040f388d8835b17547b4416f88264d4c0b781ea833f00c4786414b8072052a0bfcfab1f323fa477a8fdd029721e440287e30ffa215418a84bb234a14fc8d540a382fe028a042c715194e170c04286cb09a60f6427a84c30b9613ec0cc8de106da177432982c901d2135c267831f05d64c9433986770642067c0d681328167483c071408589a60f642e1871509ea06642e585dd0ca6068c3db808500d602cc0898081059203a43e981c1026600fc1784115838204ca062c6e103e1004e26980d08003156c35d8691002600048bf81fd063604541af81fd22fe04541bf40138d22090c3dd91df0d0e0c6495c82e8800306f469f87ef0d761a44130800105d20b9413e80130036052c121837f01890006348831900020d7a0a0c2a30b42085a000c141047e4ad457887ef25d2489c09f8001007e152c03083488047008c8de4101804604021c1c02311050836011820c8703008c3fa41678046220206acf3308960c3c06a40c586be03140a5c167029507ae0f587ce86d73f9418a81070cfe0eb425b413d8b8604f4275429b8bbe172a050c09f01420a6a19dc1130c110cb62a681b5048a07da190c8d10c36034a0fac29d12c207d217fc7910f02213a02cca2d00b2294217ec4ed005e0bd65eb805510a10bc6160872f256509a613486e4806b1aa42d785bd21223ea47fb803521190bbe5428aa514462a641ff8a7685b340fc211903085a3140c0c04001800215fa14dc001114d02160008084835f00040d74139800204e20a4c0010291067e000819e851b0004495402180020082022c00100890a0e00084b283d700040f540258002009213fc001134909f600085ea80cb000403242758002188a136c00112d508a60008930844f00041b5422580021de2111c00110d10876000827e842b00043cb420780021d620fdc0010df907e600085a283e3000413a41e98002081a0f2c0010d8106de00086be834b0004351418580021a4a09fc0010b6104f6000856e826700042b54113800214e2071c0010a35038600083a281a7000411440938002089a03fc0411cfd01ae00087b70e6214e202ec0010c7e0b2431e863903460b1c14f82a30ce619b433a81a5026601ac0fe861d01a63bd402e82ed1196159c0708093030210fc23f840d0812461c2d187810a3e0044048807f07ea0e041c8836901a20c641be828d0dde1aac9d081f101c609ac81d87fd0b120bc2049c0d30c3a0cec122804b012622642f3806e81c300040d1806b0cda19d402e88cb0ace0a8c069863f11ae17a423f8899048a060202ec2a300d6034c09981a50cea19b416086730c7a18e4163805d08fe063202ec00101a607f40d18f2100ba0fd419d800f002206041e78781087d017600081fd0a66034c30e82c9034603441a6837f06ea22cc02e824501c24ebc0f88719082e126c36240e185921aaa035c133034a19d433682c10ce60a8c14f863f0c7a18e416391cb01c201ac0c6847f1e4203440a783750a02472c06882c90d564ebc0f884d701c60c44089406ba396063400081a3087e11fc79080d106fe0df418b813d0dd2309445987db120e01ac21a807e81c3068c5f5818101ca03842f94133854618e411f8185031a068c09981b7107504ce0008133027e07a424541b781a6461c21f41a5859202341518639032a20ec0699187087e06365f58180830b0a8c0fd92d5043618e48c3843f034906060d2889a82f70d849ba416b848a155c91b92b904fa07f20a5c001047e1dd2021c04305b104c632a92ff0d91049e0939013019e407c266845b2035049e0678457203d0466067901f0232115c80941198592046480e81270b8a181a093c0cf1fde046480e80511e16407c2dc82c901d640542488ffd0842256208cc0cf203e0a0c067901f02320afc07b8f211fde3c2c80a80311bdd04667fe80f71fde063478540cf819e40747f781191e1615ec4028845024e172400080cf203a3fbc08c8f0b0af61ffc3e688050fae1ff43e585b305463e4c01b81a31cc611744cf818d202a406c30f8ffd07a2499c46b897126d1049e463901282330464477901282330a8c0f240cf819e) (ReplayFast.packedGroup 6 0x1c8c6c2815100f2100a001d1a10b2a130426680470012000c48585290f9e1e14624924d0301000e023800b234216ac26084cd09aa134c6018009000600a40028f7b00623e1c01a8f2c800b00a41ca8005032640f48198ff5206e19fc1f185d50af60954527400580520a740028007088a454a003c10707c600bc014800d000e4532006c25500aa3c1c048800d100a3c12002c02f21164254848908720ae415484183e3020e19fc2ea809d04b217f2001c00b234216ac26084cd09aa134c6018009000a000c16c8037211a108c8404037a34216ac26084cd09aa134c6018189060a0ca404d875102ce05f488a40039ef63df47898f2b1f02000c0b34005800a00c401b8f2d089e3ca201bc0351f0e113c7bc4035807219fc18a80351f063dcc0d68916806b0c5433f88cf1a92228a018cf15089e3c42002c82b057a077401880050cfe0cdc12b40058326049c33f800504ae06ea002c0050846113c81c4005a05e00147f9402da342163c00480a50876254427f400ba34216ac2608d71099a13542698c030012002c0e1804d228e459c7bf84230ee600b4026916322d61d3c5d0400b898235c426684d509a6300c004800b11ba0b143b9893b005b00b4890400ba34216542608d71099a13542698c03008e00243e780c708660244485877300162374014c0290a7a0b82014c16318c9002e8a5909322e2458c8228f8522320f7c02a8311020e00e42d2400989a6019c26084d5046e00242668d71234216ac0058029008600dc8b881932242076401a4037805a00dc029804f1ff2076484940539e3207647c2404f805a0c4433f803104d212ec3fe831910aa041c03e8164809b00d40168037806e0c441898ff8806f00dc7fc8f19063200c425d4037806e424c3bf8f30806f041c26f4035a136064c890810703dd00b688c831b024d00a60df80092342163427b841501ca006403382031ae208dc2c784cd008e135426084d3051e008c06392cb249a0a743c483e706da00b41048ba122320c848904023848a082c2bc91d505ad002e00491a10b5616346b884cd008e08dc26a84c100ce134c8b5908f2082459c18a8039001613dc0868203082a429c7bf804d003221e43fe880904ee0d5c5e98267238a4efc783817901da070c08084de80171cb426084d300ce00246b8916b09aa41048478315046e459c8d085950b56011c16484d91efe132c40280530fc61954a1091a70f7a031c0e184df025603fc0ba840b005100262668009006e13544778ef5046e130403384d30016008c01a804f06221d3c25d404f83260754083830f025e1c44401830f266100d626984d5046e00dc477800900ce13040058023019e052c22e8fc8804700d40118900806b11747d640239dea008c22e8f8e80470cdc2d7845d1f51002e1f185c907ea004477a826300163e9c8368ff5212a42446f681070cfe16bc3ef8855234a12dc28584e3066204348439051012e10bc043400b8016151418783110325002e77a83f70016033c88d9117020e21e425d867f0b7a1ff4401935d10aa22548d284b71ab21c9c27686f523ae2182005c00b032645bc7f281070761002e77a83f70b7a002c083803505421c447f0880327b9002e2de867f1dea3e5c82186d50be21bd437882e500160a7c7cb9001012a03bc05b400b89761d147cb85850ffa21544068d750b7a074c0e583a506f24014027800b02120a7c8008293179a185415380230efa0aa47d8404f9f2e16f433f84b9096e142c2718331021a40dc16a8fb0806b19fc1f18107235637b43ee812d03ae0744699817727ba1ff442a903b234a12dc28584ed0662219c7ea804f0701002601b85c907ea23bc11b84d50982134c004916521164584131903d0b5e443c7ec82a1001603bc0904009806e23bc11b84d50982134c22e8fdf1f2a3e947ed8efd0b5e0c54265880510061ffc3f188950f9a10ac7e1874f03b200d426f8583001217e425091c480a706fc0c0403789aa00dc260806709a6010c0bf845d006f130403384d31fc6424c8b891630cfe135411b904522da0c54083803709c612dc42e880727ba11b47c2878321e900de08383e3212600dc12a810d040642a47c2805310f21ff442a84f30f92469485b80970a1602bc8ad417d889e0e540019034813718b43b99161207a45947bd910f21e61d340be830d0a0a2b3a027c04f01361692003c3e304aa19fc12b81271ea6442c88b8e53020e132c30880070ffa200c3fd87470e86215444a85d10ba612dc1c188630a8a4d742768d5884af23344518807240221e478a4189869a18b43b9816722c240f48b28f7b22a6443c01c8315099618443a688030926225433083530dde101a0b3c167089e455a0b3c167089e3dc20b3c167089e45520b3c18927ba200c400882d1122059a0c4c315062240620b3c0310e9609ac40188950d520d4c2c486cf0cfa059c227910882cf1bd43a585b5089e198c2fa8ea7206a059c13381d9106205e41da408784ae4b7203ed03b02ea0ba2033c62d09a613542668237010e06240338181052a28f48d387bd09b20bec2848175075e117c22d8eff1f2e3f947d3842b00f90bee77a84e308be116c7d3836b1f2d0a56033828985921cb2033c18909ee06fc03380dd1222080e95b858d02c1019e27b810d0c5a08dc10181bf051e062426a84d30596019c2ae8289052a)) (q (ReplayFast.packedGroup 6 0x31c585853b010e2c0a063c08b0a8e14f45d9808781160a5c29980c7116e2bf42818aa70a02021c05083ff15fd031e04582970a66151c0648b67116e031c2818ac2818f2e4c04183ef018d03260458547149a0a5c066850306e20b1c904836517422b0c0508bbd01922dda066c08b0a8e0a5c2818a4d010603345618b93149a140405082d300ea2e82066c22d112e07346ea8c8d0c1e2d541668b7710e2051a045c53301161ad41448a3d0e6218fc496408b8a66009c04540cb8592106c1238b8e817b17d45d8408b8a66022c29e80bd12d2022c299853d12da02f61918b99148a140c55d8075116e140427b8b8b01422e9c25382d3017a2ec2063c501014102f61ce8b7d0c7e4ac2045c08b160a4b2c57f849b144d022e2a180bd0592022a05ec49d160d022e24f8a26810f13dc580408389ee2eb203fc9c30b9a49d203dc54710d60eac9624045854601fc0a780450286020c03d85090d3e1c7c2ff407b818601140a1807b0a11020e1df807f83e6030c16388b71479011626280bd0346050c27c814f008a21b41bd407b83da07cc38f8579147901c611c8a8280c308f4255403d807a067a029c23502f5013613883688083086c04140358b8606ba007c1391c0d00360068195033a00d41828329006628e424d8b5c801b002c04680fb1a2a0b1416487a706e600d4038800d001e047c0208de509a20284026807b11721e1c37588b4809b437c55b8b9d07662e12007c3050652260c4578848801b1e9c1b980350b4e023415f82c505920a7c77380710c5a01840068329023e01046f2807f010e1c0c00790df06aa12347ac400f956e2e745c2924f02b100361b9808d01e603ec8998d151dce014c020922303f601fc043800f243a0034026405386e61f9c4b9808d0592345418281fd16b62d745578b5116ca2bdc15982350c92014c08c926b084a2572030c7a706e600d43f385a7011a3454162829f1dce00743168533026e1344182832916ba003c045834f0abe01842ba88590685022e5ae87e70116437c27e87bf029101862af81570aea086430e83970461003e007806300c2021c1a790de806b02b428084d30f0602dc26b8055011a0afc68a82c505920a7c05680c7099e13dc0fe924d0f42032c97b831f059a03341fd8897006a033e9d18499129d00d668a81fd011a0b2401a811721b1033668a81fd0142023416488b9006a045c55382b715f1032e2cc869108de1adc90c816106a2437c18040c78ed21d8c01383db011902de281803302d102b61448168814b058408680d081473f14151911c814302845dd8499173d02861648a4b09362e7a04fc033042e0d7c06182c51df245fc8c4831d029902761fc835e8137053c0e3409797fa2604565835d15e902563df881c8123115c7a140878dc215ca03ec00b107101ee4b288b880f30b2471d406f94ba2b2c5ee82d317e5014e7da8f9f1f7e014c0378c1b1f91014e7df8053084a3f12037c4d31f7e014c7e2842509ae3efc7cf80ad257d014e0298051011a06540568a390a06127c5b14067866a038a02ac08501f9014e028808d032a0ca40a280850c15013e093937906120bcc82d404d96ba2e145b681a716f5011e2ef8f0280874bf4636403b8aaa0134019835f049a010c0d181370c8218ec023803b0ed214cc316829109a22ab418581e504da0c143228bd9130619a2026c0470aaa28f2023c7610ed2428a021c7670ec2044c2e08609277206da01dc5550ed218fc26888fd060a087a01cc03d058500de01d80391ca900d602f81da805b483c089400b80160b24016818109ee140c280828f006a126c2418401152100d61648404806330b42448a6e805f00bc53e8a81151228bc631842d0756117c326402f89122cc4627864b18ad00b60058009099a42c416f400b8e5a1334002800909ee140c280828f005a00c492692cb0f421e2409493a901d6002c01a8c3318a631b45728c5d0e9206a49d3836107a60e340ad86d31eae0fac0ef883100e200bc3bd881301b60ac45e24035890e315c6268ae1185a31542a389c30756056c3698361106a3d5c1f581df10c60bf2018c02d051e140428184f7099a001400480f5006211a497f8035006e0bbc5178a87143629fc53787ab02b60d841e980cd106a048c3f48863115649ec27682f524ed00de2508c33178a31b45728c5d16720ee479c836107a6032c0ad80b5106a20dc08288631156083427692770392131c7d34035893612641774031851e140428184f7076e1f4453e848705dd00b626684d5000a07f2014c52b118a14a2011d3a9001712642418c7719022bb464183f31875001e03d81c117650016002800724fa000a002c0070016011c26984d5099a00141948305000646842c78029071625bc011848480534b5471d80a2801b0b8c48c82e68017011c00380c70142000a003c0f700050016078809f095d000e00484d5099a4684260858f000600144128d7b0f2204ea002c4d5099a000c3f791a10b1e475400485950b22300c061847b03024b5426a8af10fde134c00485030a0205ac1228579051e01bc2788787000a1c74194400586fe09f4182834706920aec4b740039ae213342698773234216542c8858f0982133426a84d31806011c0048003014a4754130843b08664c9406e8033058a00b423f821903721e543c4806f249a179492a93c90dde) (ReplayFast.packedGroup 6 0xa4016401b8e2a182c36387150b9616749978599099e0a6c2e1867700d6004c05480ca8027172c2f08012802f007c2f08673002e0b04910801b12064f2200dc01f0bc219cc00b866f058e1edc1608025244249fc0b6801b021e02040c2803502060d1a01ac34106fe034c0cd873100c9009600f82c12442068c06240178346005c9288651008d007e164801f24fa0d3433781a303d64cbc3db85ef01020b1c012869b09a6170c01a829b0676210c39983bb07b61b1c37c823b094a01649c883d6804b19cc3b985550159007e00f8673004a012e60180d0804b02043db82c90fa603a40468055007e066408784710229007e00f80250027021400940478346161c070402583e24cbc33987730f6e11c400f82c9099a03443e9843d0d09007e04f8673003e13343b9401f813e19bc0d18229265e19cc3db80d708e2007c06c8684803f007c04f86730206035c33781a304520094110847f06ce1a12012c55520c5007e04f8673124e1edc23880d70592007c9f580250aee0352012c6730cde068c114809f01ae1edc2388927003e4fac02385df059249f433984d100960b1c0d1837f06fa0c9c16e802510fe0a9200fc19b09f6177c2ad801f26850366353883d0349035e04f86730ee5027e33781a304524cbc04f87b7006a170c09e806b0bbe02a4363866f265e068c09e85df0b86032e17881e70301005e00b9250813f16642cf8591042a329a018c29923aa001a00fc01b0505002600f82c70ce60022017c209006209cc017400980ba003405680cb0c7e19b4151829f01ae0bb4004809f275e290457f80b50b25002605687c109aa134c0048327044e09ba04fc09f04de099412740d7816e12d405640d587aa094a066c0630291027e163809e81970b2400fc00b003d027e19f849b0411010e0218a8681371ef412d40938126292424d8b9c812703341e480930a02032a049c093160e2ed404d926d1779026e5da809b012600cc04f80011ffd027e1e493b50e6607fc4a780010491026e0498b07083608d41e480330a66026c5da87b304923ffc1f4834d129e3d649da83ab16ca1a2c37082db057e2ef420f8986813715542a48bbd17620eac03f8c6308a64c1a049c001079200cc04d80931eb2027c2ab8248813f00041e480330136024c7ac8b73048226fc5c080c327164bc45b2837505c60b3c85e409b806615641568bb500023b5a049cbbd0f52106c11a809b17020e7c0d1809f056a20c441388350fd21ca412080c327162d9406a8093023e21f45d881c50002203a049c41b16ca0d6c5c083c90066035c04981a1070e0b343278bab09f24f9206bc41b02aa246a06ac2410436035c06c85f303ed027e5de839f0a66155c7ff8bb48137026c05085010e59026e377809b177a156c04f409b8136106c1b08b6507524c2441a88331156227c000921a819b0b145c740cb81422e7427b80ca819308d443d8e74811f008c5e1808d0a06023c01180cd05964bfc546408f9786008c93e90df001a03340648655251e352c04780d50e71023e064865508fe086c5e1800d019a4bfc25f928f15a223a4011808d032a066493e9283051a165c04785e303ea0cbc1fd8358811f2f0c006808f054903265e18023011a06640648133044a0b049aa40c99786023c00680c881ab12945b840cd819a437c1638023069a482451e408f9786008c01f808f1a2903363c18bc281930aac21c8f1e80472f0c164873f0192226c5e1873f019214041628022819300cc5e1801d0252195c32c80f7040a0332011cbc3001a2f0c07b80c900660b2427b92cb0556155c01140cd858a00cc16490df129e2f0c00680a10bea0d8a064d0df019200cc0c340c9806614245e1912b05720d0a063cf21026102f60d1870d0355027604e84a5094e2bca04eca2309462882047c503147a38ec6a9408b85921cb49e8802a810f177c92540838c2616da027c04b0239001e273910d0882440a000c083000e00042ac82c5058e28f2000c083000e14cc043818f02824f9c3b992b527da068c045809f0002013c1bf828706ee050c11f85a125720a2c06a82790c061edc165404f8a6605043b993ed00024ad40c7835f2516050c56b82e502e6013c17c84612175022e04180070ab2276c5b140878e62050404e93e707120fe417b40078a66021c45b8006810f021c003c00702d1021e045853b000e020c2818501017a031c0438b8b09ee023c0508ab5171228fc11987a316b61a848d8807527f1021e28085030192033404384a11425021e28080cd0c62021c52284a71731021e27b8501014224bc4c18086819b02845248b6509ee4e0c5d540c9829e03241058bb08193053c250820b1489031e2808503115e053c05080c704162e2a063c50306c2082c55d40bd97d6020a047c14f0415022e00380830a662934045808f25aa2ef2047c4a71741022e0038a4d093e2ee2003c08b000e020c299808e81170b240458bbd09322e82045c0830a02028429982c90a76022c05e808f836a023a05ec0bd1731022e164808b173212645d8408b8a0202841628033059213dc0458087156e126420d4087810e2e5c24c8baa81170b245c28499171d021e085811f0415020e04382c90106151c583849915fd020e0458297010e0b1401982c916162ef45618b930f6208ac041850101421b4c12184071822076444540878116))) (q (q (ReplayFast.packedGroup 6 0xf2001c03d0a02000c00a83cc80070054001800f007a00842818023048a140c010800b0012007404788e700c648e42ab890c8047025c2538072803b00542e0932f0c85003e01e8501001e000c00580150012126400e93610a06025c01180871279008e004807c803b126400a849b0051003e00185030a02005400e84f7001d007603284a717b9003e00e800f00f6129c58c401d9596129c02b400f94ba014c4c088351156003c013807500dd003e253847500b5000e00a80230006140c041808b015600545ce800f186e2b644a587a509ee14046178841186a221c5e5400f802a2e7431687b1001e12ac59e8ae909ee0fbc630400f801e1404573400f89ee140462f81251675000e00a8b9d0c5a020401c801d0f62018402184f90a0a000c1ad800f09522cdc1c98c5a801f003c1cd8032804700f400a8b9d0c5a0084041802309420142011c5030942011c011892f00690086015801500121efc27e8507048a25ec3578bfb008a012404a80212805011600a870b04fd010612880090f8a477a01ec0150e5900e60d8805080634f24910401989aa0d1416380190582010426880450072131400b8721265e135434f837d062e1f6c01e820f042201341a5878f0a5a225c018404180321784022807123c5006600c848109aa0344280880b0262060200cc4d5068a120426a80d100720c1c00c872b0235006624084d501a20c1c2f08039058e01042848069013a006409f81710509010624084d501a2178416382ed060e005c01c801309ee0b040868281168a225c42193a30ad900f628484d1254100e624084d5032e062c0c880d10bc20b441098131018e039c052806d07a2037c37591af010a019a00dc039007a006a001c0030081018600180608087000c021409b8346026a04cc0030131013e0d1804e8143000c0b7409f83460a2a04ec0030db902360d181bc8117000c07a404983460122044c003080902160d181348107000c4b7408180060e2a03fc00303c101ee001891280f3068c0d5407780060802039c003144901c600187ce80d3000c12940658006294202dc00314ad015e0018a1480a3000c537404780062a2201bc003148100d60018a1a8067000c5414029800629da013c00314b5008e0018a86801f000c517400d80163c7a001c0030592024a001c499001a003c01380230512000c1a6803315d200d42808c710a9213dc9268c610f12011a006c2890a02121c144800d00524f445ca4029801e009c1448003069a00cc16480b10a9213dc92687850f1200a49d393a5106a218c01b852d034201ec9d48b3b15562ccc023c12907ee032201bc033095a2adc050931b172d00a600182c5036a02fc05c82070346238a007c023005200d4318802700060d3401982c9090e2b8462782350a761c9c03487f727522f8c061800e806b121c62b4029806a0a24011850100060b1401483fd07ee009c1a6803315d231c40648046806b0a2400182c5005202c4013803501862bfa01acc631731009e1628b8480474b2c144400f801a016c9cf800e80070b24001872c803b2e7424e8c6a8007014415f80230a020b243058003000a0072001c501057e008c028825d018202ec01a82a3058a216401993a3004e0ccc21c800d00062052013c5010592182c5ce8051054600cc16293a321b6030c013893a8047008c16480930a020b1401984992745008e01b8051001a03ac0028022802f015c163801680af004c032401780e215540328017002a07c4017825f265e1edc238810f00e601c429980b1059206048ea805700ee13ec05388370fe23b5c60f40779862127c537406580e215543db806480e7156c038c071002a1dca038c013002a0baa034c22f18c601fc1d58453039d00ae00a802a80a30034045402391ce01a200ecf210045003600682c900231264049400d80660144008873f241a0a2400693a3012a493a006c0f7001600347de401181ee01cc019801d0022483407d80f309a601441648071015a00ac384871310be13f417f847d03d2033413a8659011e1a2437d4073801a134c39f8fbc80e300cc16480ce80d700548d3403f807e01e2032c0150bfd017616492ae80b316d41888e491125007e8db801f100616241e5402f815a140c9d140158ce60164005808f0c7e0b241638065053e0174017820904e60052032c2c700b2002c047863f0592198431682a300ba2e145d08a4115fe267405a81e30146131c7e0406189560184038401580b2195400a8ad080bf01cc89a8429153d016600688d70012015600580d0808f13dc6304041813a09ea00fc74d003d00de164815c806b03e41038511043900b63a68082805300cc02f93d0804b00243de80bd234d004600c80110111007e2dc891c803700dc7f840138e2a1c1c00985cb0e2a4cbc26784d703fa006c00f91e1098620940128081131100962e185cb0b3a0a6c38a932f099e135c57884c300ee1b1c012850917d6182a012c5dd0d9a02cc305401b899e006a00fc5cb0b3a1664267829b0b86254c00dc4d70fdd004e2e585db0e2a4cbc26785dd0536134c34d801b0986262407e80850cee004c274801f21622b4408892ff0082257c284839106de0abc4218c29094a0cfa00fc71501fa19cc997801f23224784152401f81fa19cc26784d30556006c07e80130cee0a740c087150b96262426184cf04ca) (ReplayFast.packedGroup 4 0xb1c002800300021c8499780190026005c0c091e10012140c00a837f06fa0c9c16d8897000d00260c68005816e000c0008721265e00640098017058e0dfc1be871d064e484416e833d01c6212c00288971ba206cc04f4005802a148c0034003800a000c04780ad00460222001c0ad00421f04011822303f201c400792d480030004001801300321c2c004801b065201e430087bd0582007200dc04b000500263378003805200060028003058e00bc06888d70036005435c829d02be20bc3828613003e0004004401f802a20bc0c1866100b2166a00dc003058e0b040098c0301a2235c910802f02a6210c1818019006222bc12580988007005400280d100060c1c268807f0891000e0028003002a2502001c29d000a034446b84cf0036000c00a8661060a009c00f90691d2a4184829802d20bd007e330802b21d2007c869402b884e4afa013d0e720ce107495f4009899e017a001c00300163d0a001c02b1e9a009c0198009000611642208ef71e8e01dc194403387da00d4478402780563d342e380331e9200240138f47006a113477b4033806600d601582a31e9900ce2318ef680570fb404840258caa0092014c0150135006600a8018804f00549b44023802a4a3a004c0090075008600a8914803b1784046400f8142103a001c0030082)) (q (ReplayFast.packedGroup 2 0x1400380230159001e0028001002a001c01285e30549001e0058677000e000400a801905560014653932f0006000435380d9034a147c28e804f01c6044c19e84b0800f0b1c390837f000a000400a82a50bc602bc012860f06f9001600a919100020a92001c05d01590006000805d030200fc000c0031806) (q (ReplayFast.packedGroup 1 0x24a001c0110003000c00a80010019000e001800700aa235c004813100090026005800500d6001c00180d111ae000400a87bd0f86023c0178fbc800f) (ReplayFast.packedGroup 0 0xc25080008007000c01b40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29480 : (runProg 6 (evenMask 217) (s29480,get4 s29480 0) p29480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7078,(R u1 Z3 1)⟩,⟨(R u15 Z726 15),Z4712,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,(R Z5598 u100 100),Z1786,Z1786⟩,⟨Z2684,Z6314,Z2684,Z2684⟩⟩,⟨⟨Z172,Z3769,(R Z7259 u82 82),Z172⟩,⟨(R Z965 u84 84),(R Z4863 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,Z5835,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6562,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4044,(R Z7694 u94 94),(R u1 Z408 1)⟩,⟨Z1298,(R (R Z5067 u20 20) u84 84),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6030,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6731 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4360,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R (R Z5255 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6162,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6873,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7127 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4747,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),(R Z5671 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2733 113),Z6442,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R Z7343 u94 94),(R u65 Z225 65)⟩,⟨(R u86 Z1112 86),Z4898,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5887 u82 82),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2978,Z6598,Z2978,Z2978⟩⟩,⟨⟨Z462,Z4108,(R Z7732 u94 94),Z462⟩,⟨(R (R Z1336 u82 82) u94 94),Z5134,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2330,Z6064,Z2330,Z2330⟩,⟨(R u108 Z3117 108),(R Z6751 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨Z1506,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z6195 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z6907 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7161,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5743,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u86 Z2797 86),Z6490,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3879,Z7577,(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4935 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5960,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3006,Z6658,Z3006,Z3006⟩⟩,⟨⟨Z497,Z4174,Z7772,Z497⟩,⟨Z1376,Z5169,Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6094,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,(R Z6818 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z669,Z4548,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5420,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6227 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3298 127),(R Z6983 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z7228 u82 82),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4827,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1941 38),(R Z5778 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2859,(R Z6532 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3996,Z7644,(R u79 Z341 79)⟩,⟨Z1274,(R Z5013 u100 100),Z1274,Z1274⟩,⟨(R u106 Z2187 106),Z5996,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3051 127),Z6699,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4232 u20 20) u84 84),Z7837,(R u15 Z531 15)⟩,⟨Z1413,(R (R Z5230 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6125 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5541,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6260,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z7031,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7107 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z736 15),Z4720,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1808,(R Z5615 u100 100),Z1808,Z1808⟩,⟨(R (R Z2697 u84 84) u100 100),Z6338,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3793,(R Z7270 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,(R Z4867 u100 100),Z1023,Z1023⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5855,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4056 u20 20) u84 84),(R Z7706 u94 94),(R u1 Z421 1)⟩,⟨Z1302,(R (R Z5071 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6035 u82 82),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3100 108),Z6736,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4384 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,(R (R Z5262 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6167,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6881,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7134,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4754,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z5704,Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z6454,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,Z7393,(R u65 Z233 65)⟩,⟨Z1141,Z4910,Z1141,Z1141⟩,⟨(R u40 Z2050 40),Z5915,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z2990 u42 42),Z6606,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4122 u20 20) u84 84),Z7738,(R Z481 u42 42)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5140,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6756 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4476 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1513,(R (R Z5299 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u113 Z2540 113),(R Z6200 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R Z6914 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7170,(R u65 Z70 65)⟩,⟨(R u79 Z790 79),(R (R Z4781 u20 20) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1929 38),Z5751,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),(R Z6498 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3883,Z7611,Z300⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4969 u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2168 106),Z5966,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),Z6666,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z501 106),Z4186,Z7791,(R u106 Z501 106)⟩,⟨Z1392,Z5186,Z1392,Z1392⟩,⟨(R u106 Z2375 106),Z6099,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3190,Z6825,Z3190,Z3190⟩⟩,⟨⟨Z678,(R Z4568 u100 100),Z678,Z678⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z6232 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,(R Z6991 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7237 u82 82),(R u65 Z128 65)⟩,⟨(R Z888 u20 20),Z4845,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R Z5784 u100 100),Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z6538,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z4008,Z7651,Z349⟩,⟨Z1286,(R Z5020 u100 100),Z1286,Z1286⟩,⟨(R Z2211 u44 44),Z6007,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3062 127),Z6706,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4240 u20 20) u84 84),Z7841,(R u79 Z550 79)⟩,⟨Z1424,(R (R Z5235 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z6852,Z3220,Z3220⟩⟩,⟨⟨Z704,Z4678,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5548 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z7036,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7117,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4733,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z5650,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6406 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3813,(R Z7287 u82 82),Z194⟩,⟨(R Z1046 u22 22),Z4881,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2038 40),Z5863,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R Z7720 u94 94),(R u65 Z434 65)⟩,⟨Z1306,Z5104,Z1306,Z1306⟩,⟨Z2302,Z6042,Z2302,Z2302⟩,⟨Z3108,Z6740,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z604 108),Z4408,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1494 u94 94),(R (R Z5266 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6174 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6889,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7139,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z4760,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1880 38),(R Z5713 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u38 Z2767 38),Z6460,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z247,Z3863,Z7444,Z247⟩,⟨(R Z1154 u24 24),(R (R Z4924 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,Z5947,Z2096,Z2096⟩,⟨Z2995,Z6618,Z2995,Z2995⟩⟩,⟨⟨(R Z485 u42 42),Z4140,Z7745,(R Z485 u42 42)⟩,⟨Z1350,(R Z5149 u100 100),Z1350,Z1350⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6762 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1522 u22 22),(R (R Z5304 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2544 49),(R Z6210 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z6928,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7184 u82 82),(R u1 Z90 1)⟩,⟨(R u79 Z794 79),Z4815,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1933 38),(R Z5764 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2834 127),(R Z6511 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3902,Z7632,(R u15 Z315 15)⟩,⟨Z1248,Z4980,Z1248,Z1248⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5982,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3023 63),Z6671,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4204 u20 20) u84 84),Z7795,(R u106 Z505 106)⟩,⟨Z1397,(R (R Z5208 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u106 Z2381 106),(R Z6104 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3197,(R Z6830 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z683,(R Z4580 u100 100),Z683,Z683⟩,⟨(R Z1630 u24 24),Z5521,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),Z6244,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,Z6999,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R (R Z7246 u82 82) u94 94),Z141⟩,⟨Z935,Z4851,Z935,Z935⟩,⟨Z1990,(R Z5788 u100 100),Z1990,Z1990⟩,⟨Z2896,Z6547,Z2896,Z2896⟩⟩,⟨⟨(R u88 Z382 88),Z4020,Z7665,(R u88 Z382 88)⟩,⟨Z1290,Z5047,Z1290,Z1290⟩,⟨(R u108 Z2223 108),Z6018,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3073,Z6712,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4250 u20 20) u84 84),Z7851,(R u79 Z557 79)⟩,⟨Z1433,(R (R Z5243 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨(R Z3227 u94 94),Z6857,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z712,Z4692,Z712,Z712⟩,⟨(R Z1736 u42 42),Z5563,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,Z6283,Z2655,Z2655⟩,⟨Z3456,(R Z7043 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,(R Z7122 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4740,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1819 40),Z5660,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2719 49),Z6416,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R Z7291 u82 82),(R u1 Z206 1)⟩,⟨(R u86 Z1058 86),Z4891,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5875,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2961,Z6591,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z4092,(R Z7728 u94 94),(R u65 Z449 65)⟩,⟨Z1318,Z5112,Z1318,Z1318⟩,⟨Z2318,(R Z6058 u94 94),Z2318,Z2318⟩,⟨(R u108 Z3113 108),Z6746,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4440,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1499,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6186 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6899,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7149,(R u1 Z43 1)⟩,⟨(R u15 Z766 15),(R (R Z4770 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),Z5728,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2783 86),Z6482,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z275,Z3874,(R Z7567 u94 94),Z275⟩,⟨(R u88 Z1162 88),(R (R Z4929 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),Z5956,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3002,Z6623,Z3002,Z3002⟩⟩,⟨⟨Z491,(R Z4152 u100 100),Z7765,Z491⟩,⟨Z1369,(R Z5154 u100 100),Z1369,Z1369⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6789,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4516 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5309 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6219 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),Z6978,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7215 u82 82),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4822,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5774 u100 100),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u127 Z2849 127),(R Z6522 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3980,(R Z7640 u94 94),(R u79 Z331 79)⟩,⟨Z1260,(R Z5002 u100 100),Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z5991,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z6694,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4212 u20 20) u84 84),Z7812,(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5223 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2390,Z6112,Z2390,Z2390⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨Z690,Z4632,Z690,Z690⟩,⟨(R Z1655 u94 94),(R Z5532 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6252 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7023,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3763,(R Z7253 u82 82),Z163⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨(R Z2024 u104 104),Z5828,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2906 u104 104),Z6556,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u88 Z393 88),Z4034,(R Z7688 u94 94),(R u88 Z393 88)⟩,⟨Z1294,(R (R Z5060 u20 20) u84 84),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6024,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3089,(R Z6720 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z576,(R Z4332 u100 100),Z576,Z576⟩,⟨Z1443,(R (R Z5247 u20 20) u84 84),Z1443,Z1443⟩,⟨(R Z2504 u104 104),Z6155,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),Z6862,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4704,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1770,Z5583,Z1770,Z1770⟩,⟨(R Z2670 u20 20),Z6292,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3465,(R Z7051 u82 82),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7096 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z727 15),Z4714,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,Z5605,Z1787,Z1787⟩,⟨(R Z2694 u100 100),Z6316,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z178,Z3771,(R Z7261 u82 82),Z178⟩,⟨(R Z966 u84 84),(R Z4864 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5836,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u49 Z2926 49),Z6563,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4046,(R Z7695 u94 94),(R u1 Z411 1)⟩,⟨Z1299,(R (R Z5068 u20 20) u84 84),Z1299,Z1299⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6031,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3096 u44 44),Z6732,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4364,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,(R (R Z5257 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6163,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6878,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z7129,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4748,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z6444,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,(R Z7349 u94 94),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4900,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z2047 40),Z5890,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2987,Z6599,Z2987,Z2987⟩⟩,⟨⟨Z470,Z4112,Z7733,Z470⟩,⟨(R Z1337 u94 94),Z5135,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2338,Z6066,Z2338,Z2338⟩,⟨Z3119,(R Z6752 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z621 15),Z4468,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R (R Z5288 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u113 Z2536 113),(R Z6196 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z6909 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7167,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),(R (R Z4776 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5747,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2800 u102 102),Z6492,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z287 86),Z3880,(R Z7587 u94 94),(R u86 Z287 86)⟩,⟨(R u88 Z1218 88),(R (R Z4936 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5962 u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3007 106),Z6659,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4176,Z7773,(R u106 Z498 106)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R u38 Z2363 38),Z6095,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5463,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6228 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R Z6986 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7229 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4836,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u38 Z1942 38),(R Z5779 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2860,Z6534,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z4000,Z7648,(R u79 Z343 79)⟩,⟨Z1282,(R Z5017 u100 100),Z1282,Z1282⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6702,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4234 u20 20) u84 84),Z7838,(R u79 Z539 79)⟩,⟨(R Z1416 u20 20),(R (R Z5231 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6126 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z6847,Z3214,Z3214⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5543 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6262,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7032,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7108,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),Z4724,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z5628,Z1809,Z1809⟩,⟨(R (R Z2698 u84 84) u100 100),Z6344,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3794,(R Z7279 u82 82),(R (R Z191 u84 84) u100 100)⟩,⟨Z1038,Z4877,Z1038,Z1038⟩,⟨(R u40 Z2035 40),Z5856,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4064,(R Z7708 u94 94),(R u1 Z423 1)⟩,⟨Z1303,(R (R Z5072 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2295,(R Z6036 u82 82),Z2295,Z2295⟩,⟨(R u108 Z3105 108),(R Z6737 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4392,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1490,(R (R Z5263 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),Z6882,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7135,Z35⟩,⟨(R u15 Z759 15),Z4756,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1837 40),Z5706,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2745 113),Z6455,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7422,(R u65 Z237 65)⟩,⟨Z1142,(R Z4911 u100 100),Z1142,Z1142⟩,⟨(R u40 Z2055 40),Z5918,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2991 u42 42),Z6614,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4124 u20 20) u84 84),Z7739,(R Z482 u42 42)⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨Z2343,Z6072,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6758 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4492,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1516,(R (R Z5300 u20 20) u84 84),Z1516,Z1516⟩,⟨Z2541,(R Z6202 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z6915 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,Z7171,(R Z87 u82 82)⟩,⟨(R u79 Z791 79),(R (R Z4782 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1930 38),Z5752,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2821 63),(R Z6500 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,Z7619,(R u15 Z308 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4976,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2169 106),Z5968,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,Z6667,Z3013,Z3013⟩⟩,⟨⟨Z502,Z4188,Z7792,Z502⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨Z2377,Z6100,Z2377,Z2377⟩,⟨Z3194,Z6826,Z3194,Z3194⟩⟩,⟨⟨Z679,(R Z4572 u100 100),Z679,Z679⟩,⟨Z1619,(R Z5511 u100 100),Z1619,Z1619⟩,⟨(R u113 Z2575 113),Z6234,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z6993,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R (R Z7238 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R Z889 u22 22),Z4847,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z1978 40),(R Z5785 u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2886,Z6539,Z2886,Z2886⟩⟩,⟨⟨Z353,(R Z4012 u100 100),Z7657,Z353⟩,⟨Z1287,Z5032,Z1287,Z1287⟩,⟨(R Z2212 u44 44),Z6013,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),Z6707,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4242 u20 20) u84 84),Z7842,(R u79 Z551 79)⟩,⟨Z1426,(R (R Z5236 u20 20) u84 84),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6132,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6853,Z3224,Z3224⟩⟩,⟨⟨Z706,Z4680,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5549 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6278,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7040 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7118 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z4734 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R Z5653 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),Z6410,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3817,(R Z7288 u82 82),(R u1 Z199 1)⟩,⟨(R Z1048 u22 22),Z4882,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2039 40),Z5864,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2953 113),Z6580,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4076,(R Z7721 u94 94),(R u65 Z437 65)⟩,⟨Z1307,(R Z5105 u100 100),Z1307,Z1307⟩,⟨Z2312,Z6050,Z2312,Z2312⟩,⟨(R u108 Z3109 108),Z6742,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z605,Z4412,Z605,Z605⟩,⟨(R Z1495 u94 94),(R (R Z5267 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6176 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z6890 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7141,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4762,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z5714 u100 100),Z1911,Z1911⟩,⟨(R u38 Z2770 38),Z6470,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u38 Z256 38),Z3864,Z7450,(R u38 Z256 38)⟩,⟨(R u88 Z1156 88),(R (R Z4925 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),Z5951,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),Z6619,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z486,Z4142,Z7746,Z486⟩,⟨Z1356,(R Z5151 u100 100),Z1356,Z1356⟩,⟨Z2348,Z6085,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6763 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),(R (R Z5306 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2545 49),(R Z6211 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z6970,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7190 u82 82),(R u1 Z91 1)⟩,⟨Z810,(R Z4816 u100 100),Z810,Z810⟩,⟨(R u38 Z1934 38),(R Z5765 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2837 127),(R Z6517 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3922,(R Z7633 u94 94),(R u15 Z317 15)⟩,⟨Z1256,(R Z4981 u100 100),Z1256,Z1256⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5984,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3024 63),Z6690,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z506,(R (R Z4206 u20 20) u84 84),Z7804,Z506⟩,⟨Z1398,(R (R Z5211 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2384,Z6106,Z2384,Z2384⟩,⟨Z3198,(R Z6835 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z685,(R Z4584 u100 100),Z685,Z685⟩,⟨(R Z1631 u24 24),(R Z5522 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6246,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3345,Z7000,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R (R Z7247 u82 82) u94 94),Z150⟩,⟨Z936,Z4853,Z936,Z936⟩,⟨Z2015,Z5823,Z2015,Z2015⟩,⟨(R u88 Z2898 88),Z6548,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z385 88),Z4028,Z7674,(R u88 Z385 88)⟩,⟨Z1291,Z5051,Z1291,Z1291⟩,⟨(R u108 Z2224 108),Z6019,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3080,Z6713,Z3080,Z3080⟩⟩,⟨⟨Z562,(R (R Z4252 u20 20) u84 84),Z7852,Z562⟩,⟨Z1436,(R (R Z5244 u20 20) u84 84),Z1436,Z1436⟩,⟨(R Z2477 u44 44),Z6146,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3228 u94 94),Z6859,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z715,Z4694,Z715,Z715⟩,⟨(R u106 Z1758 106),Z5574,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2661,Z6286,Z2661,Z2661⟩,⟨Z3458,(R Z7044 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R Z7124 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4741 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z5662,Z1821,Z1821⟩,⟨(R u113 Z2727 113),Z6426,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R Z7292 u82 82),(R u1 Z207 1)⟩,⟨Z1075,Z4892,Z1075,Z1075⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5879,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2965,Z6594,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z4098,(R Z7729 u94 94),(R u65 Z452 65)⟩,⟨Z1324,Z5114,Z1324,Z1324⟩,⟨Z2319,(R Z6060 u94 94),Z2319,Z2319⟩,⟨(R u108 Z3114 108),Z6747,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4448,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1501,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6900,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7150,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R (R Z4771 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5729,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2788 86),Z6483,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3875,Z7568,(R u86 Z276 86)⟩,⟨Z1181,(R (R Z4932 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u106 Z2110 106),Z5957,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),Z6624,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4160,Z7766,(R u106 Z492 106)⟩,⟨Z1370,(R Z5155 u100 100),Z1370,Z1370⟩,⟨(R u38 Z2356 38),Z6090,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3165 127),Z6790,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4524,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5310 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6222 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z6979,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z113,Z3704,(R (R Z7216 u82 82) u94 94),Z113⟩,⟨(R u49 (R u1 Z831 1) 49),Z4823,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5775 u100 100),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z2850 127),(R Z6523 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3982 u20 20) u84 84),(R Z7641 u94 94),(R u79 Z334 79)⟩,⟨Z1262,Z5008,Z1262,Z1262⟩,⟨(R u106 Z2180 106),Z5992,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3045 127),Z6695,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4216 u20 20) u84 84) u100 100),Z7813,(R u15 Z519 15)⟩,⟨Z1406,(R (R Z5224 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u106 Z2393 106),Z6118,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3203,Z6840,Z3203,Z3203⟩⟩,⟨⟨Z691,Z4634,Z691,Z691⟩,⟨Z1659,Z5538,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6254,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,(R Z7254 u82 82),(R Z164 u20 20)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R Z2025 u104 104),Z5832,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6558,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z396 88),Z4036,(R Z7689 u94 94),(R u88 Z396 88)⟩,⟨Z1295,(R (R Z5061 u20 20) u84 84),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6026,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3092 u44 44),Z6721,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z577,Z4340,Z577,Z577⟩,⟨(R Z1444 u84 84),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6870,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4708,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1773,Z5584,Z1773,Z1773⟩,⟨(R Z2671 u20 20),(R Z6308 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3467,(R Z7052 u82 82),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7103,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),Z4716,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R Z2695 u84 84),Z6334,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),Z3773,(R Z7262 u82 82),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R Z4865 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5853,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u49 Z2927 49),Z6564,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4048,(R Z7701 u94 94),(R u1 Z414 1)⟩,⟨Z1300,(R (R Z5069 u20 20) u84 84),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6032,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3097 u44 44),Z6733,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4368,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1454,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1454,Z1454⟩,⟨(R u49 Z2516 49),Z6164,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3248 127),Z6879,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7131,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4749,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1830 40),Z5698,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2739 113),Z6446,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z7384,(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4901,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u40 Z2048 40),Z5891,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2988 u42 42),Z6600,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z471,Z4116,Z7735,Z471⟩,⟨(R Z1338 u82 82),Z5137,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2339,Z6067,Z2339,Z2339⟩,⟨Z3124,(R Z6754 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4470,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z5289 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z6198 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z6911 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7168,(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R (R Z4779 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5749,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2806,(R Z6494 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z290 86),Z3881,Z7596,(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4966,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5963 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3008 106),Z6662,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z499,Z4180,Z7784,Z499⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨Z2364,Z6096,Z2364,Z2364⟩,⟨Z3184,Z6820,Z3184,Z3184⟩⟩,⟨⟨Z676,Z4551,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5470 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6230 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),(R Z6989 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z7235 u82 82),(R u65 Z126 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4838,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u38 Z1943 38),(R Z5782 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2870,Z6535,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z344 79),Z4002,Z7649,(R u79 Z344 79)⟩,⟨Z1283,(R Z5018 u100 100),Z1283,Z1283⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6703,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4236 u20 20) u84 84),Z7839,(R u79 Z543 79)⟩,⟨Z1421,(R (R Z5232 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z6848,Z3215,Z3215⟩⟩,⟨⟨Z697,Z4648,Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5546 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7033,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7114,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4728,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,Z5638,Z1810,Z1810⟩,⟨(R (R Z2699 u84 84) u100 100),Z6346,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3799,(R Z7280 u82 82),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1044 u22 22),Z4879,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2036 40),Z5857,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2943 113),Z6570,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4068,(R Z7710 u94 94),(R u1 Z424 1)⟩,⟨Z1304,Z5102,Z1304,Z1304⟩,⟨Z2300,Z6038,Z2300,Z2300⟩,⟨Z3106,Z6738,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z600 108),Z4400,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1491,(R (R Z5264 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z6170 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z6883,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,Z7136,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1873 38),(R Z5709 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2753,Z6456,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7430,(R u65 Z238 65)⟩,⟨Z1148,Z4917,Z1148,Z1148⟩,⟨Z2083,Z5931,Z2083,Z2083⟩,⟨Z2992,Z6615,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u42 42),Z4132,Z7740,(R Z483 u42 42)⟩,⟨Z1343,Z5145,Z1343,Z1343⟩,⟨Z2344,Z6078,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6760 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R (R Z5302 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R Z6203 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R Z6916 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7172,Z88⟩,⟨(R u79 Z792 79),(R (R Z4783 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1931 38),(R Z5762 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2824 63),(R Z6503 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7629,(R u15 Z309 15)⟩,⟨Z1235,Z4977,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5970,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4194 u20 20) u84 84),Z7793,(R u106 Z503 106)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨Z2378,(R Z6102 u82 82),Z2378,Z2378⟩,⟨Z3195,Z6827,Z3195,Z3195⟩⟩,⟨⟨Z681,(R Z4574 u100 100),Z681,Z681⟩,⟨(R Z1627 u24 24),Z5519,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2593 u82 82),Z6236,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3320,Z6997,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R (R Z7244 u82 82) u94 94),(R u65 Z130 65)⟩,⟨Z917,Z4848,Z917,Z917⟩,⟨(R u40 Z1983 40),(R Z5786 u100 100),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u88 Z2889 88),Z6540,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u40 Z360 40),Z4017,Z7658,(R u40 Z360 40)⟩,⟨Z1288,Z5033,Z1288,Z1288⟩,⟨(R Z2214 u44 44),Z6014,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,Z6710,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4244 u20 20) u84 84),Z7849,(R u79 Z555 79)⟩,⟨Z1430,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),Z6854,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z708,Z4684,Z708,Z708⟩,⟨Z1712,(R Z5550 u100 100),Z1712,Z1712⟩,⟨Z2645,Z6280,Z2645,Z2645⟩,⟨Z3451,(R Z7041 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R Z7119 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4737,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),Z5655,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2713 49),Z6412,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R Z7289 u82 82),(R u1 Z200 1)⟩,⟨(R u86 Z1051 86),Z4889,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2040 40),Z5865,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2956 113),Z6588,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R Z7722 u94 94),(R u65 Z440 65)⟩,⟨Z1308,Z5110,Z1308,Z1308⟩,⟨Z2313,Z6052,Z2313,Z2313⟩,⟨(R u108 Z3111 108),Z6744,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4420,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1496 u94 94),(R (R (R Z5269 u20 20) u84 84) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6895,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7146,(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4766,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z5715 u100 100),Z1912,Z1912⟩,⟨(R Z2775 u22 22),Z6472,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u38 Z262 38),Z3866,Z7458,(R u38 Z262 38)⟩,⟨(R u88 Z1158 88),(R (R Z4926 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),Z5954,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2998,Z6620,Z2998,Z2998⟩⟩,⟨⟨Z488,Z4144,Z7763,Z488⟩,⟨Z1364,(R Z5152 u100 100),Z1364,Z1364⟩,⟨(R u38 Z2350 38),Z6086,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3162 127),Z6783,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u22 22),(R (R Z5307 u20 20) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6212 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z6971 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7194 u82 82),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4818,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5766 u100 100),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2840 127),(R Z6518 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3942,(R Z7634 u94 94),(R u15 Z320 15)⟩,⟨Z1257,Z4988,Z1257,Z1257⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5986 u94 94),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3025 63),Z6691,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R (R Z4208 u20 20) u84 84),Z7805,Z512⟩,⟨Z1400,(R (R Z5221 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u106 Z2386 106),Z6108,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,(R Z6836 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z688,(R Z4588 u100 100),Z688,Z688⟩,⟨(R u88 Z1649 88),Z5528,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z6248,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z7012,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7248 u82 82),Z159⟩,⟨(R Z940 u20 20),Z4855,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,Z5824,Z2016,Z2016⟩,⟨(R u88 Z2900 88),Z6554,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z390,Z4030,Z7683,Z390⟩,⟨Z1292,Z5054,Z1292,Z1292⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3082,(R Z6714 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R Z1441 u84 84),(R (R Z5245 u20 20) u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u108 Z2492 108),Z6153,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3229 u94 94),Z6860,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),Z4696,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5577,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2664,Z6288,Z2664,Z2664⟩,⟨Z3460,(R Z7049 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,(R Z7125 u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z749 79),Z4743,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z5666 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2731 113),Z6434,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7331,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4893,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5883,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2966,Z6595,Z2966,Z2966⟩⟩,⟨⟨Z455,Z4100,(R Z7730 u94 94),Z455⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨Z2326,Z6062,Z2326,Z2326⟩,⟨Z3115,(R Z6748 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u108 Z611 108),Z4452,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1503,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z6905 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7159,(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R (R Z4772 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5731,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u86 Z2792 86),Z6486,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3876,Z7574,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4933 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,Z5958,Z2135,Z2135⟩,⟨Z3004,Z6626,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z495 106),Z4168,Z7767,(R u106 Z495 106)⟩,⟨Z1371,(R Z5156 u100 100),Z1371,Z1371⟩,⟨(R u38 Z2357 38),Z6091,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3166 127),Z6791,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4538,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5311 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6223 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z6980,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R Z7226 u82 82),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4824,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5776 u100 100),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z2852 127),(R Z6526 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3984 u20 20) u84 84),(R Z7642 u94 94),(R u79 Z335 79)⟩,⟨Z1264,Z5009,Z1264,Z1264⟩,⟨(R u106 Z2181 106),Z5994,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),Z6696,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4224 u20 20) u84 84),Z7814,(R u15 Z524 15)⟩,⟨Z1407,(R (R (R Z5225 u20 20) u84 84) u100 100),Z1407,Z1407⟩,⟨(R Z2398 u102 102),Z6122,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3208,Z6844,Z3208,Z3208⟩⟩,⟨⟨Z693,Z4636,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5539,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z7025,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R Z7255 u82 82),(R Z165 u20 20)⟩,⟨Z962,(R Z4860 u100 100),Z962,Z962⟩,⟨(R Z2027 u104 104),Z5833,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),Z6559,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4038,(R Z7691 u94 94),(R Z401 u104 104)⟩,⟨Z1296,(R (R Z5062 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u108 Z2274 108),Z6027,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3093,Z6725,Z3093,Z3093⟩⟩,⟨⟨Z579,Z4348,Z579,Z579⟩,⟨(R Z1445 u84 84),(R (R Z5253 u20 20) u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2510 49),Z6158,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z6871,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4709,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1774,Z5585,Z1774,Z1774⟩,⟨(R Z2673 u20 20),Z6310,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3488,(R Z7057 u94 94),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,Z7106,(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4718,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,Z5607,Z1789,Z1789⟩,⟨(R (R Z2696 u84 84) u100 100),Z6336,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z189 u100 100),Z3774,(R Z7268 u82 82),(R Z189 u100 100)⟩,⟨Z969,(R Z4866 u100 100),Z969,Z969⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5854,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u49 Z2930 49),Z6566,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4052,(R Z7702 u94 94),(R u1 Z415 1)⟩,⟨Z1301,(R (R Z5070 u20 20) u84 84),Z1301,Z1301⟩,⟨(R u108 Z2287 108),(R Z6034 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3099,Z6735,Z3099,Z3099⟩⟩,⟨⟨(R Z590 u44 44),Z4380,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R (R Z5260 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u49 Z2517 49),Z6166,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3249 127),Z6880,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7133,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R (R Z4751 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1831 40),Z5702,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2743 113),(R Z6450 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z7386,(R u65 Z232 65)⟩,⟨Z1129,(R (R Z4904 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u40 Z2049 40),Z5907,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2989 u42 42),Z6605,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z480,Z4120,Z7737,Z480⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5138 u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2341,Z6068,Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R Z6755 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4472,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1512,(R (R Z5298 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2539 113),(R Z6199 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3267 63),(R Z6913 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7169,(R u65 Z68 65)⟩,⟨(R u79 Z789 79),(R (R Z4780 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5750,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u63 Z2814 63),(R Z6495 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3882,Z7604,(R Z295 u102 102)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4968,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2167 106),(R Z5964 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3010 106),Z6663,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4184,Z7785,(R u106 Z500 106)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z6098,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3188,Z6821,Z3188,Z3188⟩⟩,⟨⟨Z677,(R Z4560 u100 100),Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5509,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6231 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3316,(R Z6990 u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7236 u82 82),(R u65 Z127 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4843,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1944 38),(R Z5783 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u40 Z2871 40),Z6536,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4006,Z7650,(R u79 Z346 79)⟩,⟨Z1285,(R Z5019 u100 100),Z1285,Z1285⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z6704,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4238 u20 20) u84 84),Z7840,(R u79 Z544 79)⟩,⟨Z1423,(R (R Z5234 u20 20) u84 84),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,Z6850,Z3217,Z3217⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5547 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6270,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7034,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7116,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4732,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z5643,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6402,Z2700,Z2700⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3810,(R Z7281 u82 82),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1045 u22 22),Z4880,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2037 40),Z5859,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4070,(R Z7719 u94 94),(R u1 Z426 1)⟩,⟨Z1305,Z5103,Z1305,Z1305⟩,⟨Z2301,Z6040,Z2301,Z2301⟩,⟨(R u108 Z3107 108),Z6739,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4404,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1492,(R (R Z5265 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z6172 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R Z6884 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7137,(R u1 Z37 1)⟩,⟨(R u15 Z761 15),(R Z4758 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1879 38),(R Z5711 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2761 38),Z6458,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R Z7434 u94 94),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R (R Z4923 u20 20) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2095,Z5943,Z2095,Z2095⟩,⟨(R u106 Z2994 106),Z6616,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4136,Z7744,(R Z484 u42 42)⟩,⟨Z1349,Z5147,Z1349,Z1349⟩,⟨Z2345,Z6079,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6761 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1521 u22 22),(R (R Z5303 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2543 49),(R Z6204 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z6920,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7176 u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z793 79),Z4813,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1932 38),(R Z5763 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),(R Z6510 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3886,Z7631,(R u15 Z314 15)⟩,⟨Z1236,Z4978,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5978,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3019 63),Z6670,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4196 u20 20) u84 84),Z7794,(R u106 Z504 106)⟩,⟨Z1395,Z5191,Z1395,Z1395⟩,⟨(R u106 Z2380 106),(R Z6103 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3196,(R Z6829 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z682,(R Z4576 u100 100),Z682,Z682⟩,⟨Z1629,Z5520,Z1629,Z1629⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3324,Z6998,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R (R Z7245 u82 82) u94 94),Z139⟩,⟨Z934,(R Z4849 u100 100),Z934,Z934⟩,⟨Z1989,(R Z5787 u100 100),Z1989,Z1989⟩,⟨(R u88 Z2892 88),Z6546,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u40 Z366 40),Z4018,Z7663,(R u40 Z366 40)⟩,⟨Z1289,Z5042,Z1289,Z1289⟩,⟨(R u108 Z2217 108),Z6015,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z6711,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4248 u20 20) u84 84),Z7850,(R u79 Z556 79)⟩,⟨Z1432,(R (R Z5239 u20 20) u84 84),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6138,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u94 94),Z6855,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z710,Z4688,Z710,Z710⟩,⟨(R u38 Z1724 38),Z5562,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2647,Z6282,Z2647,Z2647⟩,⟨Z3452,(R (R Z7042 u82 82) u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z7120 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4738,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨(R u49 Z2718 49),Z6414,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R Z7290 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z4890,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5870,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2958 113),Z6590,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4084 u100 100),(R Z7727 u94 94),(R u65 Z446 65)⟩,⟨Z1317,Z5111,Z1317,Z1317⟩,⟨Z2314,Z6054,Z2314,Z2314⟩,⟨Z3112,Z6745,Z3112,Z3112⟩⟩,⟨⟨(R u108 Z607 108),(R Z4432 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1497 u94 94),(R (R (R Z5271 u20 20) u84 84) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6897,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7148,(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z4767,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R Z5716 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,Z6478,Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z3868,Z7484,(R Z268 u22 22)⟩,⟨(R u88 Z1161 88),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),Z5955,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3001 106),Z6622,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4146,Z7764,(R u106 Z489 106)⟩,⟨Z1366,(R Z5153 u100 100),Z1366,Z1366⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6784,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4512,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,(R (R Z5308 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6218 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),Z6972,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R Z7198 u82 82),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4820,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5767 u100 100),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2846 127),(R Z6519 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3976,(R Z7639 u94 94),(R u79 Z328 79)⟩,⟨Z1259,Z4989,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5990,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3035 63),Z6692,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4210 u20 20) u84 84),Z7807,(R u15 Z513 15)⟩,⟨Z1401,(R (R Z5222 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u106 Z2387 106),Z6110,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,(R Z6838 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u88 Z1650 88),Z5531,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),(R Z6250 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7014,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z7249 u82 82),(R Z162 u20 20)⟩,⟨(R Z941 u20 20),Z4856,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2019,Z5825,Z2019,Z2019⟩,⟨(R u88 Z2903 88),Z6555,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z391 88),Z4032,Z7684,(R u88 Z391 88)⟩,⟨Z1293,(R (R Z5059 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6023,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3086,Z6719,Z3086,Z3086⟩⟩,⟨⟨Z567,Z4324,Z567,Z567⟩,⟨(R Z1442 u84 84),(R (R Z5246 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u108 Z2493 108),Z6154,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3233 63),Z6861,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,Z4700,Z719,Z719⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨(R Z2669 u20 20),Z6290,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,(R Z7050 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7126 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4745,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1824 40),(R Z5668 u100 100),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2732 113),Z6438,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7333,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4894,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5886 u82 82),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2976,Z6596,Z2976,Z2976⟩⟩,⟨⟨Z459,Z4104,(R Z7731 u94 94),Z459⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5128 u100 100),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2329,Z6063,Z2329,Z2329⟩,⟨(R u108 Z3116 108),(R Z6749 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z612,Z4456,Z612,Z612⟩,⟨Z1504,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6194 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7160,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R (R Z4773 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z5738,Z1923,Z1923⟩,⟨(R u86 Z2794 86),Z6487,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z284,Z3878,Z7576,Z284⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4934 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5959,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3005 106),Z6627,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z496,Z4172,Z7768,Z496⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨Z2358,Z6092,Z2358,Z2358⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4544,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5312 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6226 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),(R Z6982 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R (R Z7227 u82 82) u94 94),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4825,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5777 u100 100),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2855,(R Z6530 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3992,Z7643,(R u79 Z340 79)⟩,⟨Z1265,Z5010,Z1265,Z1265⟩,⟨(R u106 Z2182 106),Z5995,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),Z6698,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4231 u20 20) u84 84),Z7816,(R u15 Z530 15)⟩,⟨Z1410,(R (R Z5229 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,⟨Z3209,Z6845,Z3209,Z3209⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5540,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z7026,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3767,(R Z7256 u82 82),(R Z167 u20 20)⟩,⟨(R Z964 u84 84),(R Z4862 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2028 u104 104),Z5834,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6560,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4040,(R Z7693 u94 94),Z406⟩,⟨Z1297,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1297,Z1297⟩,⟨(R u108 Z2278 108),Z6028,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),Z6727,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z586,Z4356,Z586,Z586⟩,⟨(R Z1446 u84 84),(R (R Z5254 u20 20) u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2511 49),Z6159,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z6872,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4710,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1785,Z5587,Z1785,Z1785⟩,⟨Z2678,Z6312,Z2678,Z2678⟩,⟨Z3489,Z7064,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29480 ok29480)
