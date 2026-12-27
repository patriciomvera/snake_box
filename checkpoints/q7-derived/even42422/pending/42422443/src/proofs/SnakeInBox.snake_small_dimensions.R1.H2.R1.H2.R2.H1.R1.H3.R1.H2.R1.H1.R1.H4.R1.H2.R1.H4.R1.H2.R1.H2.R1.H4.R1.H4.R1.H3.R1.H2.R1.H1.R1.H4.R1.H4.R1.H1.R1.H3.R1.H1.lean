import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s32949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 990902975072010314) (lf 57349)) (node (lf 86441664369572614215221262) (lf 15033983072) (lf 1044956066809086000) (lf 86441664369572614215221262)) (node (lf 131405532684431) (lf 123156577386554) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 105012487913480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9739988966106397196292) (lf 3375457) (lf 945830694041813000) (lf 9739988966106397196292)) (node (lf 101166412513416) (lf 7895990169053459496976) (lf 101166412513416) (lf 101166412513416)) (node (lf 16443416725) (lf 7896134300734210031662) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 105013293219860) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 89619861864464) (lf 1062930883168043028) (lf 13892968591)) (node (lf 134152768077972) (lf 1008889885857382424) (lf 134152768077972) (lf 134152768077972)) (node (lf 53332555767837) (lf 16107044928) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 1004418176765280294) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 136350717468792) (lf 1062970465587003428) (lf 5838921751)) (node (lf 1663171) (lf 95661806960668) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 9150593980134220103758) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 1098983324385181746) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3522881) (lf 134155384815696) (lf 1335431)) (node (lf 2214830105) (lf 1008922877850550356) (lf 945857082321141816) (lf 2214830105)) (node (lf 47834460741651) (lf 1376380) (lf 47834460741651) (lf 47834460741651)) (node (lf 7449960495) (lf 1004384090159480844) (lf 7449960495) (lf 7449960495))) (node (node (lf 11342585993) (lf 3342697) (lf 8707854069482969071624) (lf 11342585993)) (node (lf 15906201741) (lf 9664151568) (lf 15906201741) (lf 15906201741)) (node (lf 14430036119) (lf 12214288438) (lf 14430036119) (lf 14430036119)) (node (lf 16712114419) (lf 122606686879780) (lf 16712114419) (lf 16712114419))) (node (node (lf 82209907429036952849072136) (lf 783709901133471768) (lf 1098959680724140052) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 783709902341521432) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 1117010363385823296) (lf 778319) (lf 778319)) (node (lf 14020102025499227553884) (lf 1004411579963850794) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330320810210796666888) (lf 1116988373153112110) (lf 990883183661285414) (lf 10330320810210796666888)) (node (lf 12027664488512300269574) (lf 116553870213148) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 1080981566635507798) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 1098983324787834936) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 1062972122370768988) (lf 2483200005)) (node (lf 352291) (lf 7600743184681767469072) (lf 1062957271447371844) (lf 352291)) (node (lf 133605361344659) (lf 819750793585803310) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129856946257) (lf 909832137485139980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476885643) (lf 3309941) (lf 828739301008605196) (lf 11476885643)) (node (lf 1071961176664260750) (lf 116557896908816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843353) (lf 8855392018564662329398) (lf 1843353) (lf 1843353)) (node (lf 16712130743) (lf 122609103093796) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 107212585271320) (lf 111055640854564) (lf 10134659219)) (node (lf 101717107875993) (lf 963853888912883736) (lf 101717107875993) (lf 101717107875993)) (node (lf 843877) (lf 13825441870) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 108858027065392) (lf 2056415) (lf 2056415))) (node (node (lf 12416458905) (lf 1080971125167358006) (lf 909828284765110320) (lf 12416458905)) (node (lf 1908933) (lf 963883575726948380) (lf 1908933) (lf 1908933)) (node (lf 16175145191) (lf 122609103093823) (lf 16175145191) (lf 16175145191)) (node (lf 3440927) (lf 1044942872669577284) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 666607514862911496) (lf 4764852231)) (node (lf 96218610196615) (lf 783718703803252752) (lf 1098993765584617552) (lf 96218610196615)) (node (lf 64327135043605) (lf 95665833590830) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 1004396185324437524) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973575) (lf 3408255) (lf 990868890010124300) (lf 1140973575)) (node (lf 11289920815357025861650) (lf 9150539902853831098384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139035) (lf 8322023482) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872496543863466164280) (lf 134155384815652) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 11275624506) (lf 990899676335603748) (lf 10182728842672787832836)) (node (lf 1564855) (lf 8043744270026546003992) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 131956428636256) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 134153237332016) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 136350381572160) (lf 990900775847247920) (lf 85837127537679366701088780)) (node (lf 981897982089117834) (lf 11678318638) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 860280996443275272) (lf 7449976939) (lf 7449976939)) (node (lf 3260715) (lf 990900782491205702) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 1044957722653294666) (lf 90119)) (node (lf 1564833) (lf 16107724912) (lf 1099008059235991600) (lf 1564833)) (node (lf 1071978770998018190) (lf 116559507521600) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1639371844329750628) (lf 990896930509520904) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1188963496839159812) (lf 3490145) (lf 1098953083654111240) (lf 1188963496839159812)) (node (lf 1044936279962468488) (lf 783705508321542160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9003002017000365523092) (lf 8855392014166615818286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 990896931314827284) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 927831143100301328) (lf 8117396136133673811988) (lf 26939175854093)) (node (lf 65424767508531) (lf 783718704340123672) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839366271999406669852) (lf 1008919572671742016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846315739) (lf 1044957720237375526) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 95668450885678) (lf 1099008059235991588) (lf 12282159251)) (node (lf 1459212463387459588) (lf 1008901980485435420) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638241477) (lf 963886876812034132) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 1004411580903374904) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1044950575089516626) (lf 1597579)) (node (lf 2214797329) (lf 1117012567442522202) (lf 1098979471933440056) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 1008922876038611028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 860278797688422412) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3244397) (lf 7231790286609372577804) (lf 2885787659)) (node (lf 26941189349415) (lf 1008885487811117072) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761493) (lf 1008906378532094006) (lf 1761493) (lf 1761493)) (node (lf 16443547861) (lf 6375735332) (lf 16443547861) (lf 16443547861))) (node (node (lf 720655664502898824) (lf 83567178965016) (lf 8707908119275567382548) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 8855220865286147522584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1080987063388209216) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 990896932791222314) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 100066497396790) (lf 93463857463338) (lf 10330428900450345582600)) (node (lf 15503843527) (lf 131948912050204) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 9150666044325327929434) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 909834889686761540) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 1062977062656868447) (lf 10000343173)) (node (lf 1466531) (lf 9150269686876188377104) (lf 9002956971651933814852) (lf 1466531)) (node (lf 8929206032956583854226) (lf 7896026214343152943150) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722695729) (lf 1044940126306500620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 3449251) (lf 990868890009862156) (lf 1155085)) (node (lf 62126769446959) (lf 131951059927056) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398278219) (lf 8855401025763917086774) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 115461539381284) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 10939269148) (lf 127550328537124) (lf 12013723795)) (node (lf 1116994424628641944) (lf 83571205734424) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942183) (lf 131955623329876) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 5369225264) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 1335354) (lf 1062950674377408560) (lf 6107144219)) (node (lf 127556637982856) (lf 1117009263874179100) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638257833) (lf 127558314950719) (lf 15638257833) (lf 15638257833)) (node (lf 3178789) (lf 1062972120760156228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9002677715489687502856) (lf 9597689991)) (node (lf 127004935774343) (lf 11275468816) (lf 1099005860212703312) (lf 127004935774343)) (node (lf 16443416787) (lf 963865983540789294) (lf 16443416787) (lf 16443416787)) (node (lf 140753663541480) (lf 860285395295158292) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723147) (lf 13086515228) (lf 81367081975828) (lf 5301723147)) (node (lf 133602945163411) (lf 8855446040869469945872) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 15033172026) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130793) (lf 860285396503117862) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268876947) (lf 1597608) (lf 909835981346619428) (lf 10268876947)) (node (lf 11806208975238511067168) (lf 1008889887736987672) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990851) (lf 16107143280) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 1004410480989077554) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164982626875768844) (lf 8322048064) (lf 111056043720752) (lf 10478164982626875768844)) (node (lf 1695823) (lf 1116988376374771758) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 860288693024784392) (lf 7449960491) (lf 7449960491)) (node (lf 3457327) (lf 1044943972181205062) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1098989372571549770) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 1597564) (lf 9003056040948131495986) (lf 1564827)) (node (lf 62127843434513) (lf 11275305024) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 1044909887320743944) (lf 16175177963) (lf 16175177963))) (node (node (lf 11342520455) (lf 3195235) (lf 8560117987306438590472) (lf 11342520455)) (node (lf 10994520702000933650442) (lf 7600878292670588829712) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 65426780905495) (lf 8265123225404600696878) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1044916484390510612) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 1008895936393117712) (lf 8117450179329202356244) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 927833892416241688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123160135155924) (lf 981901273039798336) (lf 123160135155924) (lf 123160135155924)) (node (lf 68727732084829) (lf 1099000915765919782) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429905047) (lf 13087653934) (lf 91264834207782) (lf 14429905047)) (node (lf 15369674949) (lf 12214255644) (lf 15369674949) (lf 15369674949)) (node (lf 1099008067021611204) (lf 9150593983432754987092) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 945860937456959544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1062964968028889170) (lf 1089541)) (node (lf 6509830161) (lf 136352529088632) (lf 8707908139066776682552) (lf 6509830161)) (node (lf 133605092925651) (lf 117659019477078) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 76972189679628) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3285391) (lf 882782497342259212) (lf 5033385995)) (node (lf 61026184060943) (lf 927820693310537744) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761433) (lf 116560447045686) (lf 1761433) (lf 1761433)) (node (lf 8121147447) (lf 107758515421220) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662154376) (lf 10200834072) (lf 93461709930532) (lf 87970662154376)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695248) (lf 131949717749824) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 1044957720505810986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893321) (lf 13087719478) (lf 882798990822244394) (lf 10268893321)) (node (lf 127008023109831) (lf 14227767324) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 1117024657305698416) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 122608700489796) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1099005867393450088) (lf 13221666949)) (node (lf 1315106069256880132) (lf 79169132396560) (lf 9003074065242245660740) (lf 1315106069256880132)) (node (lf 64327672045651) (lf 95661807058990) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926084153393) (lf 1062926485121916940) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 7231952416195958210572) (lf 1206973497100812292)) (node (lf 1369155863667154990) (lf 7896134284241535614992) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 51133398212635) (lf 9150666024534118629430) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440393833) (lf 122610311200804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 113262784528412) (lf 1098976173398310948) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 119856968712216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 123159664394326) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 115455096930352) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 548928) (lf 107757508788272) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 1080983764853276700) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835899561) (lf 630578720997998600) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 909835989198389318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 74772159692808) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 1116985076229275664) (lf 9003056064037875679324) (lf 8486322024707362447522)) (node (lf 134704470319301) (lf 113261375242286) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255348851) (lf 882786897200971796) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 107212047613968) (lf 990873288056274964) (lf 9731956875)) (node (lf 16443187379) (lf 1080943083728535568) (lf 16443187379) (lf 16443187379)) (node (lf 1810525) (lf 1117005965339246650) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 882810541465698342) (lf 16712114361) (lf 16712114361))) (node (node (lf 14295408773) (lf 116559507521603) (lf 115454224498724) (lf 14295408773)) (node (lf 96718788228421268019740704) (lf 100066832859164) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315726437) (lf 8265096221399022469198) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1004413779524010034) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 14227767331) (lf 115454224498736) (lf 778273)) (node (lf 44535523106831) (lf 954863187835650102) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 882780300131205128) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 1062972120894373958) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 120959097602128) (lf 1335429)) (node (lf 1564815) (lf 1080977171206242382) (lf 8707746009480191049784) (lf 1564815)) (node (lf 12396716473473078771728) (lf 14631108698) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211047) (lf 1098983321566609416) (lf 7584211047) (lf 7584211047))) (node (node (lf 92919001325701) (lf 3178857) (lf 945830694042075144) (lf 92919001325701)) (node (lf 15772016811) (lf 8855256889685120040976) (lf 15772016811) (lf 15772016811)) (node (lf 14430134471) (lf 9150666020136072118318) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867093) (lf 1062972117538930708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 89619862355984) (lf 945837291111841812) (lf 44533509398537)) (node (lf 101717107957911) (lf 1116985076766146584) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 116556554731584) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 860288695306485802) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 1080959575597277230) (lf 828753596270444582) (lf 31337759301653)) (node (lf 56630687948871) (lf 475164) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1117009264142909524) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 1044940129259290680) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 1044956066809110620) (lf 4630585349)) (node (lf 15100813457) (lf 6715299469142098378768) (lf 909834882237677636) (lf 15100813457)) (node (lf 133604958691475) (lf 123156577615968) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040714415) (lf 882782499154460684) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3506545) (lf 1098955282677268492) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1080943082922835984) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040021) (lf 131953610063926) (lf 2040021) (lf 2040021)) (node (lf 7986667575) (lf 122608834625572) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 981891931351760920) (lf 97859890708516) (lf 5570207763)) (node (lf 1405189058732695576) (lf 1008889885857628184) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12987084341976450596896) (lf 119860592590926) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 105015306240048) (lf 2105567) (lf 2105567))) (node (node (lf 10268876937) (lf 963877534855512118) (lf 97861903990832) (lf 10268876937)) (node (lf 13356277897) (lf 16107044892) (lf 13356277897) (lf 13356277897)) (node (lf 1621357445551800420) (lf 105014501302310) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490077) (lf 990899682979577924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 630578717843881992) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 1008885487810871312) (lf 9003002008747719229510) (lf 10847144912193109418018)) (node (lf 64327135158293) (lf 963865983540740142) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991998988336) (lf 122605478903828) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940485) (lf 3506557) (lf 7453367388276404027404) (lf 9731940485)) (node (lf 32439284424723) (lf 7896161305839299887120) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 116553870213178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 129755190755364) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46730922074131) (lf 136350381572124) (lf 1062950674377408548) (lf 46730922074131)) (node (lf 532543) (lf 10201563160) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 123159932829786) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 122610311200816) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069837) (lf 123158389325888) (lf 1062957271447273520) (lf 51129237069837)) (node (lf 99740291233317385788735498) (lf 136347764326428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145129) (lf 105012487553032) (lf 16175145129) (lf 16175145129)) (node (lf 3227943) (lf 122608834707526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 882780298319101960) (lf 13356032135)) (node (lf 101716168335497) (lf 783705504295010320) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443482325) (lf 131953073193006) (lf 16443482325) (lf 16443482325)) (node (lf 7986896947) (lf 1004411578487455764) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 81369229557780) (lf 11745222795)) (node (lf 1515669) (lf 819738698689249304) (lf 1515669) (lf 1515669)) (node (lf 68725718605909) (lf 14227767360) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 909832139229970470) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 123156577935456) (lf 134148203872292) (lf 3691192343)) (node (lf 614467) (lf 117659019165724) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 963883578277150798) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 1004423675128807474) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 14362894422) (lf 134148203872304) (lf 188431)) (node (lf 100949364644899552838074382) (lf 100066833432630) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1004411577682149384) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 111063492853834) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 1004423676739420234) (lf 90117)) (node (lf 1319067) (lf 16107044899) (lf 1098999263142838320) (lf 1319067)) (node (lf 1071978770998051014) (lf 131952670539834) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 945860934235734024) (lf 1941613) (lf 1941613))) (node (node (lf 1188959098322862084) (lf 3408225) (lf 990866690986606600) (lf 1188959098322862084)) (node (lf 127555698237606) (lf 8264925050528321617936) (lf 127555698237606) (lf 127555698237606)) (node (lf 134705007206597) (lf 8265069182209072152622) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846332147) (lf 122605479264276) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 107212047908880) (lf 1098959680723877908) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1080947480969052184) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 16643981376) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 990896932522786854) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 11275624572) (lf 1098999263142838308) (lf 10268893331)) (node (lf 1728707) (lf 11677319196) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1008919574550937678) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 882810542673657912) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3547567) (lf 990907379560972370) (lf 1597575)) (node (lf 2214830097) (lf 1080981571400237142) (lf 990893079265935416) (lf 2214830097)) (node (lf 63228026216531) (lf 954876381975183438) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449927727) (lf 105012755988492) (lf 7449927727) (lf 7449927727))) (node (node (lf 11342651529) (lf 3391851) (lf 9003001974662858768392) (lf 11342651529)) (node (lf 1941645) (lf 927820693310488592) (lf 1941645) (lf 1941645)) (node (lf 135804116164807) (lf 12214337590) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 105014769303588) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 783709902542848024) (lf 8117513229723985657876) (lf 79724190736521)) (node (lf 135801968418983) (lf 95667712540696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 117656066375744) (lf 1843423) (lf 1843423)) (node (lf 14020102025498824900700) (lf 909832139498405930) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10330428900450345598996) (lf 95668451377198) (lf 1062940778772955174) (lf 10330428900450345598996)) (node (lf 12027736546106338197510) (lf 117653516058652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 8855446081551400173658) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 891820491177246788) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 1098999268176199772) (lf 4630683653)) (node (lf 417827) (lf 7822104113566684741648) (lf 1098986069003206724) (lf 417827)) (node (lf 8929206034056162730178) (lf 819750793988456494) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856913489) (lf 909804096918732812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624369291) (lf 3252619) (lf 882782497342357516) (lf 13624369291)) (node (lf 1071961176664227982) (lf 117657408552976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2039961) (lf 9150539923744552026166) (lf 2039961) (lf 2039961)) (node (lf 16577880279) (lf 12818448420) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 11275624476) (lf 5369102372) (lf 10403094675)) (node (lf 136901614297257) (lf 1008889885857677336) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 117661971955796) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 122608834625584) (lf 2056383) (lf 2056383))) (node (node (lf 12416393353) (lf 1116999922186387510) (lf 101160438923312) (lf 12416393353)) (node (lf 1613961) (lf 1117005965339246620) (lf 1613961) (lf 1613961)) (node (lf 132506789404841) (lf 122609640030271) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473695) (lf 1044957722250641476) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 7231790284410349322248) (lf 2617434119)) (node (lf 127005338443943) (lf 819747500822282256) (lf 1044956066809086032) (lf 127005338443943)) (node (lf 12544308434414017740820) (lf 11677466670) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153054011731837160) (lf 105013292957716) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154255887) (lf 3441023) (lf 1062926485121794060) (lf 3154255887)) (node (lf 12282388627) (lf 954842294161932304) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 13825065018) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259417144) (lf 860280998456541222) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980732527781374738436) (lf 13087604794) (lf 1044942872669356068) (lf 83418980732527781374738436)) (node (lf 1564847) (lf 8265123213309972791320) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 136354475212896) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 134148203995184) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875818004) (lf 136347495456832) (lf 1044943972181000240) (lf 10478164982626875818004)) (node (lf 1053955576127045770) (lf 954858789789138990) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 105012487651336) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 990900776048754758) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 1062960575552520266) (lf 155655)) (node (lf 1826977) (lf 16643981379) (lf 9002893911361545863218) (lf 1826977)) (node (lf 8781650092016033906830) (lf 123156577386560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639378441600868458) (lf 990866691188293640) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 84122371432583) (lf 3514795) (lf 9002812823478508863496) (lf 84122371432583)) (node (lf 127555698237576) (lf 819734300911386640) (lf 127555698237576) (lf 127555698237576)) (node (lf 1761367) (lf 9150539919346505515054) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 990873288258060308) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 927848735286345744) (lf 9002839851673342902292) (lf 26939175854089)) (node (lf 30239992635415) (lf 819747501359153176) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890978005) (lf 1117005965339246656) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846250203) (lf 1062954526560845862) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 95662008434734) (lf 828753594659766310) (lf 14429642899)) (node (lf 1459221259480481796) (lf 1080959575597105180) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443613413) (lf 8265123246295321624660) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 1004413779926663224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1044950569250971730) (lf 1335443)) (node (lf 4362346521) (lf 1080987066810892384) (lf 8117513249515194957880) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 1080980470076670036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194343) (lf 1004393985764278284) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3309933) (lf 8117234002149041668108) (lf 5033271307)) (node (lf 26941189349391) (lf 1080943082922786832) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843415) (lf 1080963973643763766) (lf 1843415) (lf 1843415)) (node (lf 1117027414004498644) (lf 105015306240036) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79724123619464) (lf 89620398735384) (lf 9003056024455457079316) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 9150368770466037219352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1117015860944044096) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 1004423674591936554) (lf 1007711) (lf 1007711))) (node (node (lf 84122774184073) (lf 100060054945846) (lf 990885382684278826) (lf 84122774184073)) (node (lf 13893165191) (lf 136347495432220) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 9150666047623862812768) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 909834883244310596) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 1062977070374420584) (lf 13221568645)) (node (lf 160531180961796) (lf 684626316519211024) (lf 9003002007648207601732) (lf 160531180961796)) (node (lf 8929206034056095482002) (lf 8264961095818015064110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186193) (lf 1044912086343999500) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 15944059559941) (lf 3506553) (lf 1044912086343614476) (lf 15944059559941)) (node (lf 62125695688721) (lf 136349106503696) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626206978131) (lf 8265123229802647207990) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577650871) (lf 115455096930340) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 13086752796) (lf 129749620228132) (lf 14161207443)) (node (lf 32439015923739) (lf 113259898847256) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 136353669906516) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 12818448432) (lf 1958111) (lf 1958111))) (node (node (lf 3959644171) (lf 1597498) (lf 1098979471933243440) (lf 3959644171)) (node (lf 58829979639883) (lf 1080981565829988380) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145189) (lf 127556167467103) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 1098986074036666436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 74770012209160) (lf 10134560903)) (node (lf 100617059360903) (lf 954855489643642896) (lf 1099008059235991632) (lf 100617059360903)) (node (lf 14295916693) (lf 1008901980485582894) (lf 14295916693) (lf 14295916693)) (node (lf 140753663525096) (lf 1004400583371014164) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154239495) (lf 1335363) (lf 882786895388770324) (lf 3154239495)) (node (lf 1089971177395601554) (lf 9150593946049359642640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 16107044922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130745) (lf 1004400584578973734) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295408787) (lf 113262785265742) (lf 108857020432420) (lf 14295408787)) (node (lf 11806492703664705568816) (lf 9150666008041444212760) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990819) (lf 16644014200) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 891817741525762098) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 13087244352) (lf 990902974870536240) (lf 270363)) (node (lf 44535523139655) (lf 95668786921518) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255266891) (lf 828737104602660872) (lf 8255266891) (lf 8255266891)) (node (lf 3522863) (lf 1044957722384859206) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1099000918181838922) (lf 1106053)) (node (lf 1237135) (lf 954876376337989667) (lf 882806687403638840) (lf 1237135)) (node (lf 62128917192721) (lf 13825802318) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 1044957718224109576) (lf 16175177957) (lf 16175177957))) (node (node (lf 84122371432581) (lf 3228003) (lf 882780299124572168) (lf 84122371432581)) (node (lf 10994736881380318601250) (lf 7822239221555506102288) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12618104422856248672326) (lf 8855446057362144362542) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9224480056519836713138) (lf 1044957719029415956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26940249612301) (lf 1008913528579162128) (lf 8707745989688981749780) (lf 26940249612301)) (node (lf 93696104730989123407855638) (lf 954855490180513816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034196186) (lf 1008922871206674496) (lf 15034196186) (lf 15034196186)) (node (lf 70926889558125) (lf 105014769352746) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7896026202252887867526) (lf 927848737299611694) (lf 1044926379994775590) (lf 7896026202252887867526)) (node (lf 14295801989) (lf 1080963973643681820) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 1008922873085821012) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1004418177973239864) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3211591) (lf 1098993770618060882) (lf 872488965)) (node (lf 6510092321) (lf 684626310076760080) (lf 891820483728162884) (lf 6510092321)) (node (lf 118211795902611) (lf 1008926174573494362) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 860285394758287372) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3375473) (lf 909804095509135372) (lf 5033517067)) (node (lf 61026049777679) (lf 954842291477413904) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868569) (lf 117659958689846) (lf 16711868569) (lf 16711868569)) (node (lf 7986896951) (lf 122608700391460) (lf 7986896951) (lf 7986896951))) (node (node (lf 1204243) (lf 10939990040) (lf 93463857414180) (lf 1204243)) (node (lf 66524816023607) (lf 8855256894083166552088) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600452128) (lf 136347764326464) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 1062954526829281322) (lf 2105595) (lf 2105595))) (node (node (lf 12416393367) (lf 927848737836482614) (lf 9002893906963499352106) (lf 12416393367)) (node (lf 8486466157489704943750) (lf 14362001436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 122605479125012) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 945863686705791044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3244369) (lf 1099008064269221996) (lf 882786900221427845)) (node (lf 1368103) (lf 9663905808) (lf 945864778902536262) (lf 1368103)) (node (lf 51132995624981) (lf 11677417518) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129454063665) (lf 1098983321835044876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206980094170578948) (lf 3375485) (lf 828739302619283468) (lf 1206980094170578948)) (node (lf 1369155862660497424) (lf 8043708236831480463376) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 67626072694859) (lf 1080963974449463350) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393785) (lf 127556167467044) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7748434236364146507923) (lf 117660831105052) (lf 882806686598234148) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 123155503644696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 131955757547606) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 122609640030256) (lf 8658067577) (lf 8658067577))) (node (node (lf 119857170497674) (lf 1597504) (lf 945863679390810160) (lf 119857170497674)) (node (lf 12175256455500754599946) (lf 1080987063388209180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638241449) (lf 860268901815189512) (lf 15638241449) (lf 15638241449)) (node (lf 3326245) (lf 909835982755938374) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 990866690986508296) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 92368641425424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117112149942421) (lf 116559910174766) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679251) (lf 1004410478975811604) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 107213659176976) (lf 1098959680723779604) (lf 9731956871)) (node (lf 1466517) (lf 1116971880747565072) (lf 1466517) (lf 1466517)) (node (lf 53332555817045) (lf 1117009263874179130) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018089) (lf 1004410480183771174) (lf 17249018089) (lf 17249018089))) (node (node (lf 954846693886673028) (lf 116561320149076) (lf 120952453726244) (lf 954846693886673028)) (node (lf 1597507) (lf 11274813468) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 9150539936938691559502) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 105015306485810) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 14228414548) (lf 120952453726256) (lf 221207)) (node (lf 61028197556295) (lf 1008906383364194358) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 1004410478170505224) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 1098987173548294214) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 122610311200848) (lf 1597573)) (node (lf 1826959) (lf 1080977173353726030) (lf 9002893914660080746552) (lf 1826959)) (node (lf 1513271053890756624) (lf 15033761888) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211023) (lf 1098953083654496264) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268778629) (lf 3211625) (lf 990866690986868744) (lf 10268778629)) (node (lf 1053937981793255562) (lf 9150404794865009737744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16577650899) (lf 1080959576402952238) (lf 16577650899) (lf 16577650899)) (node (lf 112434676557187077582389332) (lf 1098983322371915796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82208726765350394861289480) (lf 107212048400400) (lf 990873288056635412) (lf 82208726765350394861289480)) (node (lf 135802102669491) (lf 92369178296344) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 981902372551442496) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 882810541734133802) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143619751945) (lf 1080971124630487086) (lf 882796791798988838) (lf 18143619751945)) (node (lf 47834057990151) (lf 131948912001052) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 8265123247394833252438) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 1044957721445335096) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1044957723861254236) (lf 1409392645)) (node (lf 123156108083344) (lf 684626312090026000) (lf 9002920942854914785348) (lf 123156108083344)) (node (lf 133605361377491) (lf 1117024660258488432) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 891817738975625228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3539313) (lf 6789149493632830849036) (lf 13624254603)) (node (lf 131403384971431) (lf 1116971880478670864) (lf 131403384971431) (lf 131403384971431)) (node (lf 1745049) (lf 136351656640566) (lf 1745049) (lf 1745049)) (node (lf 16712130803) (lf 111055640977444) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570224147) (lf 1080953530968047640) (lf 101158828245028) (lf 5570224147)) (node (lf 12416639145) (lf 10201071640) (lf 12416639145) (lf 12416639145)) (node (lf 17248821469) (lf 123159127523406) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 105015708942384) (lf 2105535) (lf 2105535))) (node (node (lf 12416393365) (lf 1008906383028650038) (lf 1098976173398310960) (lf 12416393365)) (node (lf 1908935) (lf 16643981340) (lf 1908935) (lf 1908935)) (node (lf 1621361843598311524) (lf 122608700391487) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522845) (lf 990899676537126980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 6789032397843495747592) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 1080943082922541072) (lf 990902974870585418) (lf 10847144907794593103878)) (node (lf 64327672045637) (lf 1008901980485533742) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991730552880) (lf 860278798225293332) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79174300680324) (lf 3539325) (lf 882782498147827724) (lf 79174300680324)) (node (lf 63225878470707) (lf 8043735258429244735504) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 123151745286202) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 129749620613156) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944596496389) (lf 136352529055772) (lf 1098979471933243428) (lf 15944596496389)) (node (lf 516155) (lf 7896134288639582126104) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 131956025983066) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 127556167467056) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521677) (lf 131952334995520) (lf 1098986069003108400) (lf 51129505521677)) (node (lf 129207314800843) (lf 819750800967778350) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016041) (lf 74773166325768) (lf 16712016041) (lf 16712016041)) (node (lf 3309863) (lf 945864786217418822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 891787497708060680) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 95667175669776) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832803989) (lf 136351119769646) (lf 14832803989) (lf 14832803989)) (node (lf 8255332435) (lf 909832138022010900) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 945837291111579668) (lf 13892706443)) (node (lf 2007225) (lf 83567178907672) (lf 2007225) (lf 2007225)) (node (lf 51133398294557) (lf 14362001472) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 1004413778718703654) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 123158389915744) (lf 990907372917112868) (lf 5838675991)) (node (lf 680003) (lf 123156577386524) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 8265123242996786741326) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1044940128856637490) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 14631067738) (lf 990907372917112880) (lf 778263)) (node (lf 131405532717255) (lf 11274813498) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 909832137216704520) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 122609103142986) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 1044946177043005514) (lf 155653)) (node (lf 1319063) (lf 16107462768) (lf 1062977062656868400) (lf 1319063)) (node (lf 999912930287337614) (lf 1376320) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727060930661) (lf 945830694914506760) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1188963496369373188) (lf 3440993) (lf 1044909887320358920) (lf 1188963496369373188)) (node (lf 127554691580040) (lf 8855220860888101011472) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510330671253) (lf 9150512897748741242926) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 945860935041040404) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 10939924496) (lf 7231952420594004721684) (lf 1187857)) (node (lf 31339772796967) (lf 1116976278524887064) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 1015872) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255266907) (lf 1004423674323501094) (lf 8255266907) (lf 8255266907))) (node (node (lf 10268893319) (lf 13087604860) (lf 1062977062656868388) (lf 10268893319)) (node (lf 1613893) (lf 927837185984806940) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8043744303011894837332) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1004410481391730744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3178821) (lf 990907373118521426) (lf 1204363)) (node (lf 4362346525) (lf 1008926174237950042) (lf 1044936275599687736) (lf 4362346525)) (node (lf 50033618214931) (lf 963883581229940814) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 76972189581324) (lf 7449731119) (lf 7449731119))) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 8707908112678497615880) (lf 6198790635083801870468)) (node (lf 15839084684) (lf 954842291477364752) (lf 15839084684) (lf 15839084684)) (node (lf 9076798001593970114710) (lf 927841584031465526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 4228251684) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520417976457) (lf 878297595049787416) (lf 9002956945263654748180) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 7600842268271616311320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1080983764853276736) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 105014769614890) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 107214061666350) (lf 828755793683021866) (lf 10330428896601853558792)) (node (lf 12027736550504384708614) (lf 119852807749660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 9150593986731289870426) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 891820484734795844) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 1099000919389798492) (lf 4630814725)) (node (lf 1368227) (lf 8264825971336519286800) (lf 8117513256112264724548) (lf 1368227)) (node (lf 8043744303020015894674) (lf 100067235512366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913457) (lf 990868890211549196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 3375481) (lf 891789696731316236) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 119856431841296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117015867253227672) (lf 8043744286519220420662) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577880247) (lf 6375997476) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 107214597963804) (lf 115454224236580) (lf 12013707411)) (node (lf 12416524441) (lf 1080947480969347096) (lf 12416524441) (lf 12416524441)) (node (lf 942181) (lf 119860995244116) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 111063492804656) (lf 2023663) (lf 2023663))) (node (node (lf 6789122479188201341064) (lf 100066497888310) (lf 990893079265738800) (lf 6789122479188201341064)) (node (lf 15637979273) (lf 981901273039798300) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 122610311200831) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 1062957277017636932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 666607517010395144) (lf 4764917767)) (node (lf 100616656707719) (lf 92368640884752) (lf 1062970465587003472) (lf 100616656707719)) (node (lf 14832804051) (lf 927837185984954414) (lf 14832804051) (lf 14832804051)) (node (lf 132507124990184) (lf 81370236190740) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301739535) (lf 3506559) (lf 9003001976861882023948) (lf 5301739535)) (node (lf 16308953267) (lf 8855401004873196158992) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 14227767354) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710125199416) (lf 105014500917286) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182981044251920580612) (lf 11275624512) (lf 1062957271447273508) (lf 10182981044251920580612)) (node (lf 35737953509409) (lf 981868289972715544) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925315) (lf 15033401440) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 882810542271004722) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875817996) (lf 136352529055808) (lf 1062958370958917680) (lf 10478164982626875817996)) (node (lf 1053962173196812426) (lf 1008901985317683246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 74773166424072) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 1004423676470984774) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 1062960569982378058) (lf 155659)) (node (lf 1269911) (lf 16644595832) (lf 9002902918560800620594) (lf 1269911)) (node (lf 62128917192783) (lf 131952670539840) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639378441399517284) (lf 1004423672310235144) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92918464454791) (lf 3539297) (lf 7231952413996934955016) (lf 92918464454791)) (node (lf 1400875) (lf 819734301314039824) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 954858786836348974) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 1004423673115541524) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 954870333050617872) (lf 882786896194338836) (lf 18143082815497)) (node (lf 65424633258023) (lf 92369177804824) (lf 65424633258023) (lf 65424633258023)) (node (lf 123160135155924) (lf 113258019799104) (lf 123160135155924) (lf 123160135155924)) (node (lf 138004951548122) (lf 1062972118746890278) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 12282159239) (lf 107214061174830) (lf 882796790993518630) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 1116988373152940060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 8855419056655101018196) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 105015709139000) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1044957723190165586) (lf 1597587)) (node (lf 6509830169) (lf 1080987068958376032) (lf 8560280143281303289912) (lf 6509830169)) (node (lf 102158438020456222074355730) (lf 1117009267095699540) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194319) (lf 860280996711710732) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885804043) (lf 3342701) (lf 76969035464716) (lf 2885804043)) (node (lf 26941189316623) (lf 1116971880478621712) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101255833) (lf 100063880151094) (lf 15101255833) (lf 15101255833)) (node (lf 2023543) (lf 105015708942372) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170764) (lf 83567380529176) (lf 91262686642212) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 783709906368053272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313297) (lf 123153624596544) (lf 70925010313297) (lf 70925010313297)) (node (lf 974959) (lf 1044940128319766570) (lf 974959) (lf 974959))) (node (node (lf 10268893333) (lf 107214598045750) (lf 1044928579018031146) (lf 10268893333)) (node (lf 15503909063) (lf 8322023452) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1080987064193646688) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 1004413780731969604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 1099005865245966440) (lf 10000375941)) (node (lf 160535408844834) (lf 92368640638992) (lf 8707908145663846449220) (lf 160535408844834)) (node (lf 1744981) (lf 8855256906177794457646) (lf 1744981) (lf 1744981)) (node (lf 70926084186161) (lf 1044957718492545036) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 1062926485121531916) (lf 9887580933094851559428)) (node (lf 62126769446929) (lf 9664692240) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398278171) (lf 8855446061760190873654) (lf 51133398278171) (lf 51133398278171)) (node (lf 9150697582724241866934) (lf 122609640030244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 1335324) (lf 134148203610148) (lf 12013756563)) (node (lf 67623924949035) (lf 116558433779736) (lf 67623924949035) (lf 67623924949035)) (node (lf 876579) (lf 14228095060) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 6375997488) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 123156241842234) (lf 891820483057057840) (lf 6107389979)) (node (lf 50033081278475) (lf 117656066375708) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789388457) (lf 129755190755423) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 1098986069003329604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 828737101985251336) (lf 11208302727)) (node (lf 127005875364007) (lf 1008898685172187152) (lf 9003002015344788996178) (lf 127005875364007)) (node (lf 121510330785989) (lf 1116988373153087534) (lf 121510330785989) (lf 121510330785989)) (node (lf 1990771) (lf 860288693830090772) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 878285499884830736) (lf 909808493555646484) (lf 5301723143)) (node (lf 1515699) (lf 1008885489690476560) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029609626) (lf 16643981370) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018101) (lf 860288695038050342) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268876933) (lf 116559507521571) (lf 990900775847247908) (lf 10268876933)) (node (lf 11806492703664705568800) (lf 1080947481775046680) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 7896161339924160348238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303889133792) (lf 1004411580500721714) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 270359) (lf 13825761358) (lf 1044946171204288560) (lf 270359)) (node (lf 61028331806795) (lf 100066832941110) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 1004403881100640264) (lf 7181262891) (lf 7181262891)) (node (lf 3178801) (lf 1062958376529264710) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 115461539381328) (lf 1138821)) (node (lf 1564823) (lf 954876383787122766) (lf 7748515317645549535288) (lf 1564823)) (node (lf 1513271053890756686) (lf 14228455508) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 131957302051044) (lf 1062954524547579912) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 92918464454789) (lf 3309923) (lf 8117450172732132589576) (lf 92918464454789)) (node (lf 10994736874783047434250) (lf 7896026197850478526480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 9150593962542034059310) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 1062954525352886292) (lf 2007157) (lf 2007157))) (node (node (lf 44532435656717) (lf 1080953530431176720) (lf 9002893894868871446548) (lf 44532435656717)) (node (lf 93696104730989123407757334) (lf 1008898685709058072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832845012) (lf 1080980466318344256) (lf 14832845012) (lf 14832845012)) (node (lf 70926889558109) (lf 93464864096298) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1062940778772693030) (lf 1253401)) (node (lf 1026937276495052932) (lf 1116992771199516700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 9150666041026793046100) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 990896933730746424) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1099000918718709842) (lf 1409359877)) (node (lf 10805780625) (lf 756688309945827344) (lf 8707755023276515573828) (lf 10805780625)) (node (lf 133605361361107) (lf 1080987067146436704) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 860288693293219852) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3457393) (lf 76971182948364) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 963849490866372624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843413) (lf 119858981978166) (lf 1843413) (lf 1843413)) (node (lf 7986798679) (lf 108864469516324) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 10201096216) (lf 990885382684229668) (lf 1812111379)) (node (lf 66524279136281) (lf 83567179153432) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 116562057658446) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 1062942977796333610) (lf 2105591) (lf 2105591))) (node (node (lf 88520954912905) (lf 954863187500105782) (lf 990885382684540970) (lf 88520954912905)) (node (lf 1630405) (lf 14630469660) (lf 1630405) (lf 1630405)) (node (lf 13282196226605860044900) (lf 12818571300) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 945863680263340100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3260753) (lf 5460866824533992112136) (lf 1105927)) (node (lf 56628540137479) (lf 954842291477118992) (lf 990900775847329862) (lf 56628540137479)) (node (lf 64327135158341) (lf 927837185984905262) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926083956785) (lf 105013292859412) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1206980094371930116) (lf 3391869) (lf 8560117989505461846028) (lf 1206980094371930116)) (node (lf 1369155863667154960) (lf 8265069165716397735952) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 50033349713947) (lf 524346) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440295481) (lf 127550328922148) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 119859854393372) (lf 101160438923300) (lf 1220629)) (node (lf 11585104751532957843482) (lf 131951596797976) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 136353804124246) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 120959097602096) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 113260637044800) (lf 990899676335603760) (lf 15944730714125)) (node (lf 12175328513094792527882) (lf 1117024657037197340) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712081641) (lf 666607518017028104) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 1004413780866187334) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 6789149491433807593480) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 6715398548333900709904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134704470319253) (lf 117659421818926) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679219) (lf 891817739512496148) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 828743699055116308) (lf 11745239183)) (node (lf 2007219) (lf 92369177509912) (lf 2007219) (lf 2007219)) (node (lf 68725987057755) (lf 1117024657037197370) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 891817740720455718) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 117659019796566) (lf 127550328799268) (lf 1237015)) (node (lf 565315) (lf 1376284) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 954876379022393422) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 945860937054306354) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 14228676692) (lf 127550328799280) (lf 221199)) (node (lf 100949364644900102929465358) (lf 1080963977402253366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 891817738707189768) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 1098987168514957382) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 127556167467088) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1008922871206674467) (lf 891813886658396216) (lf 8191210140627507527822)) (node (lf 1728595) (lf 16107503728) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1099000913752653832) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342520453) (lf 3228009) (lf 1044909887320621064) (lf 11342520453)) (node (lf 1400973) (lf 819734305340571664) (lf 1400973) (lf 1400973)) (node (lf 14430134423) (lf 1116988373421981742) (lf 14430134423) (lf 14430134423)) (node (lf 13724918087124272316500) (lf 1099000914557960212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907356971112272592904) (lf 107212584484888) (lf 1044916484390387732) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 6715398552731947221016) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1008923970718318656) (lf 778331) (lf 778331)) (node (lf 14020102025499227619436) (lf 882798991828877354) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31337759285257) (lf 1116988373152940067) (lf 9002893904764476096550) (lf 31337759285257)) (node (lf 56630687883271) (lf 524316) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449927751) (lf 8855419057754612645974) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 1062954527768805432) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 1062970471157170268) (lf 2483134469)) (node (lf 303139) (lf 684626312492679184) (lf 990899676335702084) (lf 303139)) (node (lf 120410953375891) (lf 131952670638192) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 891789698409218060) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3195253) (lf 7231871351402665394188) (lf 11476787339)) (node (lf 855780147877691534) (lf 79173159223312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711852185) (lf 12214829110) (lf 16711852185) (lf 16711852185)) (node (lf 16712130791) (lf 111063492804644) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 1080971123154092056) (lf 107756703318052) (lf 5570256915)) (node (lf 12416639129) (lf 927825091357048856) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 131955220676686) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 107764957872176) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349897) (lf 1008913531129298998) (lf 882806686598234160) (lf 101715631349897)) (node (lf 1630345) (lf 1015836) (lf 1630345) (lf 1630345)) (node (lf 1621361844068098150) (lf 107764958093380) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359007) (lf 1004423676336767044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 8117197971152999383048) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 1116971880478375952) (lf 990907372917112912) (lf 10847144912192639614982)) (node (lf 51132995510293) (lf 1080959575597203502) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 1004393986301149204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 3359103) (lf 8117450174931155845132) (lf 1171471)) (node (lf 11289668611578869858322) (lf 8265096187314162008080) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439131) (lf 131948912050234) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 134153237332004) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46731190542357) (lf 95668787241006) (lf 107757508788260) (lf 46731190542357)) (node (lf 516151) (lf 927825094444171288) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 136354072559706) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 127550328922160) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 131954482479168) (lf 108857020432432) (lf 51129237020685)) (node (lf 120410416439435) (lf 95668786380846) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579048063144) (lf 860278797419986952) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162411) (lf 945864779774967878) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3277149) (lf 909801896485978120) (lf 1122313)) (node (lf 128104447402121) (lf 7600842263873569800208) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443416773) (lf 11677958190) (lf 16443416773) (lf 16443416773)) (node (lf 8255332403) (lf 909808494965243924) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 89619861815312) (lf 990873288056373268) (lf 11745222791)) (node (lf 16443187349) (lf 10200776728) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605853) (lf 14630469696) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 105014501179430) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 131952670957680) (lf 1098993765584617508) (lf 3691175955)) (node (lf 1614019) (lf 131952670539804) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8855419053356566134862) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1044957721042681906) (lf 3293443) (lf 3293443))) (node (node (lf 516111) (lf 14631329882) (lf 1044950569250865200) (lf 516111)) (node (lf 113813078204559) (lf 1376314) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 909801897895477256) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 945866978798223434) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 1044946171204460618) (lf 286725)) (node (lf 1319055) (lf 16107044931) (lf 1099005860212703280) (lf 1319055)) (node (lf 1071978770998050958) (lf 113260972589120) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314408036) (lf 1004418174752014344) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1188963496839159814) (lf 3473761) (lf 1062924286098276360) (lf 1188963496839159814)) (node (lf 1044936279962468488) (lf 9150368766067990708240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470204565) (lf 927837189072076846) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1004418175557320724) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 13087408144) (lf 828743700665794580) (lf 9346855575561)) (node (lf 31339772796951) (lf 83571205439512) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861204) (lf 954876376337989696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255135803) (lf 1044940128051331110) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 95661806960675) (lf 1099005860212703268) (lf 12282175639)) (node (lf 1459221260487139394) (lf 954858784151683100) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443580645) (lf 8265105231896812109908) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 891817741928415288) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1004423677276291154) (lf 1335435)) (node (lf 6509830173) (lf 1008926176385433690) (lf 1062950674377605176) (lf 6509830173)) (node (lf 102158438020456222141603906) (lf 1117005968560816206) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 110620845065368920025317422) (lf 122604942032908) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1138699) (lf 3195245) (lf 666609713080860684) (lf 1138699)) (node (lf 1433647) (lf 981863889644240912) (lf 1433647) (lf 1433647)) (node (lf 15101255893) (lf 954863182198341686) (lf 15101255893) (lf 15101255893)) (node (lf 16712114389) (lf 12818186276) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 878301993096364056) (lf 9003001981259928535060) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 8264925054926368129048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1117012562409111616) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 945860936517435434) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 100059853537315) (lf 882798990016774186) (lf 10330428900450345598984)) (node (lf 14430101703) (lf 123151745286172) (lf 14430101703) (lf 14430101703)) (node (lf 15638257831) (lf 1008926171620704346) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 1004411581708681284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 1062977068226936936) (lf 9463472261)) (node (lf 1400995) (lf 8855121781696298680336) (lf 8560235113882099269700) (lf 1400995)) (node (lf 8929188018558074372242) (lf 7822239238048180518958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 1004423672578670604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 76971183046668) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 123154966773776) (lf 35737416622097) (lf 35737416622097)) (node (lf 1794139) (lf 8265105215404137693238) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 14965932068) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 13086703644) (lf 120952453464100) (lf 14161191059)) (node (lf 16711622825) (lf 1116976278525181976) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 123159530176596) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 111057050353712) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 10939269178) (lf 1044936275599491120) (lf 3959660571)) (node (lf 1908873) (lf 1080980466318344220) (lf 1908873) (lf 1908873)) (node (lf 136904835915945) (lf 120959097626716) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 1062957271447494724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 8117233999950018412552) (lf 4765048839)) (node (lf 127005875314855) (lf 92368640933904) (lf 1098999263142838352) (lf 127005875314855)) (node (lf 14295916741) (lf 954858784151830574) (lf 14295916741) (lf 14295916741)) (node (lf 140753663541484) (lf 122605479002132) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154239499) (lf 3539327) (lf 765693303332306964) (lf 3154239499)) (node (lf 16308920467) (lf 963849493416689680) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675210) (lf 14362001466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130805) (lf 122606686961702) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182981046450943836164) (lf 1376419) (lf 1098986069003108388) (lf 10182981046450943836164)) (node (lf 70922862534705) (lf 8855446045267516456984) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 136355548954736) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 882803389875388466) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164980977407000588) (lf 10939760704) (lf 1098987168514752560) (lf 10478164980977407000588)) (node (lf 8634058124478159274122) (lf 1080959579355742254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 860285394489851912) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 1044943978019749958) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 1062972121162809418) (lf 286739)) (node (lf 1269903) (lf 1335420) (lf 1098976173398556722) (lf 1269903)) (node (lf 53331750412305) (lf 136350717116480) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639378441600868452) (lf 1044940126038065160) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731907719) (lf 3162467) (lf 828737103596027912) (lf 9731907719)) (node (lf 32438747488267) (lf 100065222246416) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834326425623) (lf 8855401021365870575662) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 1044940126843371540) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175837705) (lf 963877532305375248) (lf 7748515297854340235284) (lf 26939175837705)) (node (lf 65424633159703) (lf 11275534360) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160135155924) (lf 963886874261880896) (lf 123160135155924) (lf 123160135155924)) (node (lf 68727732084845) (lf 1098983323579875366) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 11678277678) (lf 891803990382477350) (lf 14429642887)) (node (lf 11953940565910645915652) (lf 100059853537308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 8855446078252865290324) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 101161445752888) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1062964973599031378) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 1117024659922944112) (lf 9003002001051137835064) (lf 4362346513)) (node (lf 120410953392339) (lf 116559507849300) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 105012756086796) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3211631) (lf 828739301008506892) (lf 2885902347)) (node (lf 61026184060967) (lf 9664200720) (lf 61026184060967) (lf 61026184060967)) (node (lf 2040023) (lf 113261912113206) (lf 2040023) (lf 2040023)) (node (lf 8121147479) (lf 107764957872164) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170760) (lf 107212584779800) (lf 91264834125860) (lf 87970662170760)) (node (lf 1515577) (lf 819738699360550936) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 1117024657037197376) (lf 53332555735073) (lf 53332555735073)) (node (lf 974943) (lf 1044928579018416170) (lf 974943) (lf 974943))) (node (node (lf 101715094462601) (lf 12215148598) (lf 801734197529428010) (lf 101715094462601)) (node (lf 14430036103) (lf 13825064988) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1117015861212676192) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 107764957970500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1099005860212703327) (lf 13221601413)) (node (lf 1315106069256880132) (lf 783705503086903312) (lf 9003056050843736145988) (lf 1315106069256880132)) (node (lf 51132995625029) (lf 819750798014988334) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722499121) (lf 1062954524816015372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 1098955282677366796) (lf 9887580933094851559428)) (node (lf 1369129474381430800) (lf 7822347307946563190800) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 67626206978123) (lf 1008906380411404342) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 120952655151140) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1597468) (lf 909824986230177828) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 117657945423896) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106994141370981130044981282) (lf 119861129461846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 115461539381296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 1335360) (lf 909834881834975280) (lf 14698111123)) (node (lf 58829174300683) (lf 1008926169741606940) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712016101) (lf 860264503768612872) (lf 16712016101) (lf 16712016101)) (node (lf 3260709) (lf 1099000917779185732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 882780298319003656) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 1080956279210246160) (lf 8707908158857985982556) (lf 6715398561535624495238)) (node (lf 121510330785941) (lf 95665833639982) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986913395) (lf 882810540257738772) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 89619861569552) (lf 81369229459476) (lf 5301985295)) (node (lf 12416606357) (lf 9150666003643397701648) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956382669815962) (lf 1008919572671742010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 1004403883113906214) (lf 16712114409) (lf 16712114409))) (node (node (lf 14295441557) (lf 116559508168788) (lf 1098989367538040868) (lf 14295441557)) (node (lf 11806492703664705503264) (lf 95668786282524) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1876069) (lf 8043735292514105196622) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 909832140035276850) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 13826023502) (lf 1098989367538040880) (lf 270351)) (node (lf 61028331806791) (lf 12215189558) (lf 61028331806791) (lf 61028331806791)) (node (lf 109412288176133265261412394) (lf 882810539452432392) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211569) (lf 1062958370959122502) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 122609640030288) (lf 1204357)) (node (lf 1826967) (lf 1008919577168183374) (lf 8117450199120411656248) (lf 1826967)) (node (lf 1513262256791076880) (lf 14362673238) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1957999) (lf 1062924286098661384) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 3342691) (lf 8707745983091911983112) (lf 9731907717)) (node (lf 11745452171) (lf 8264961079325340647440) (lf 11745452171) (lf 11745452171)) (node (lf 12618104422856248573974) (lf 1008901982364893230) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867123) (lf 1062930883168428052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44533509398541) (lf 1080971122617221136) (lf 9002902902068126203924) (lf 44533509398541)) (node (lf 101717107957927) (lf 1080956279747117080) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034196180) (lf 1117009263874179136) (lf 15034196180) (lf 15034196180)) (node (lf 70926889492573) (lf 860285396771553322) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13745439023113) (lf 1080959575597105187) (lf 1098969576328527910) (lf 13745439023113)) (node (lf 1630279) (lf 4295442460) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1080980467123880020) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 1004423675531460664) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 1044956072647655516) (lf 2483101701)) (node (lf 15100813465) (lf 6420151563962208682000) (lf 9002902928456405270596) (lf 15100813465)) (node (lf 120410819158163) (lf 1117015864165466208) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 882810539720867852) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3482023) (lf 990868890009763852) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 1008885487811166224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711950549) (lf 123157516910646) (lf 16711950549) (lf 16711950549)) (node (lf 7986798647) (lf 108858027065380) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 13087473688) (lf 1098971775351734308) (lf 3422724115)) (node (lf 66524816023577) (lf 10201022488) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 117661569302606) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 1098983323848310826) (lf 2105583) (lf 2105583))) (node (node (lf 10805780629) (lf 963870386754863158) (lf 882803388063301680) (lf 10805780629)) (node (lf 15637995717) (lf 15033171996) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860044900) (lf 122606687084582) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473693) (lf 1004418178778546244) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 630578717038575624) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 981863889643995152) (lf 8707854103567829532742) (lf 10846928735012479320070)) (node (lf 46734814781461) (lf 954858784151781422) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991999184976) (lf 81370236092436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940491) (lf 3416479) (lf 7305793435686459179020) (lf 9731940491)) (node (lf 1466419) (lf 9150512881256066826256) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 113254932676666) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 127558314950692) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496403) (lf 123158389325852) (lf 990893079265738788) (lf 15944596496403)) (node (lf 1564735) (lf 136349643374616) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 14362312790) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 120952655151152) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237069845) (lf 123156241842240) (lf 1044942872669356080) (lf 51129237069845)) (node (lf 12175328519691862294538) (lf 131949717749788) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803241) (lf 1004384089891045384) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 108864469598278) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 828737101985349640) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 783705503892357136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832804037) (lf 123156980039726) (lf 14832804037) (lf 14832804037)) (node (lf 7986896979) (lf 891794096455729172) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892722831) (lf 878297594512916496) (lf 882786895388868628) (lf 13892722831)) (node (lf 16443138197) (lf 783709901133414424) (lf 16443138197) (lf 16443138197)) (node (lf 53332555816989) (lf 13825065024) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712016057) (lf 1004411579695415334) (lf 16712016057) (lf 16712016057))) (node (node (lf 1677910035) (lf 117660831776854) (lf 129749620490276) (lf 1677910035)) (node (lf 581699) (lf 116559507521564) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 8265105228598277226574) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 990896933328093234) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 14362632278) (lf 129749620490288) (lf 778267)) (node (lf 100949364644900102929432590) (lf 1116992774421282870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 891787499385962504) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 1099000917913403462) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 127558314950736) (lf 1204359)) (node (lf 1318945) (lf 1008922875703066708) (lf 8117459206319666413624) (lf 1318945)) (node (lf 50033618231379) (lf 16644374648) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960527) (lf 860268902083624972) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268844169) (lf 3309929) (lf 1062924286098538504) (lf 10268844169)) (node (lf 1941675) (lf 79169132642320) (lf 1941675) (lf 1941675)) (node (lf 16577650887) (lf 100059853570102) (lf 16577650887) (lf 16577650887)) (node (lf 13724936101522781798484) (lf 105014500835364) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849072140) (lf 92369916723224) (lf 1062930883168305172) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 783709901938868248) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1080981565829988416) (lf 778327) (lf 778327)) (node (lf 14020102025499227619420) (lf 891817740988891178) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84626873552489231146975240) (lf 1116988376039227438) (lf 891803991053746214) (lf 84626873552489231146975240)) (node (lf 12027736550504854511682) (lf 113254932676636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 9150566962934502342742) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1062950674377728056) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 1062970465587028060) (lf 4630618117)) (node (lf 319523) (lf 83572547584016) (lf 1044942872669454404) (lf 319523)) (node (lf 133605092909203) (lf 136350717149304) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 1004411577950584844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3277173) (lf 7231889365801174908940) (lf 13624270987)) (node (lf 1071961176664260774) (lf 113259361976336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2040033) (lf 7822347328837284118582) (lf 2040033) (lf 2040033)) (node (lf 16712130775) (lf 111057050353700) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1116999920173121560) (lf 108856349163556) (lf 5570453523)) (node (lf 16711622839) (lf 954846689523925016) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 136353267253326) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 107758515421232) (lf 2056431) (lf 2056431))) (node (node (lf 10805780617) (lf 1080963977066709046) (lf 891813885987192880) (lf 10805780617)) (node (lf 15637995657) (lf 954876376337989660) (lf 15637995657) (lf 15637995657)) (node (lf 1621361844068098148) (lf 122608834625599) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408159) (lf 1044942878508122180) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 666607514057605128) (lf 2617368583)) (node (lf 100617059377319) (lf 79173158928400) (lf 1044950569250865232) (lf 100617059377319)) (node (lf 64327672045589) (lf 1116988373153038382) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303419347177) (lf 860280997248581652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973579) (lf 3383707) (lf 9002893890470824935436) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 8855391997673941401616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 136347495432250) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515448) (lf 134148203995172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46730922074117) (lf 107214598897718) (lf 945863679390810148) (lf 46730922074117)) (node (lf 516143) (lf 8855392002071987912728) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 14630748250) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 129749620613168) (lf 8658034753) (lf 8658034753))) (node (node (lf 10477894764999764770828) (lf 136347495432227) (lf 945864778902454320) (lf 10477894764999764770828)) (node (lf 1053962173398212802) (lf 95668786429998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 1004393985495842824) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 1004418178912763974) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 74772159791112) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 7822203192758487072784) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295802005) (lf 7822347324439237607470) (lf 14295802005) (lf 14295802005)) (node (lf 7718199347) (lf 1004413777510744084) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 107212047859728) (lf 1044916484390125588) (lf 13892706439)) (node (lf 2007189) (lf 981868287690506264) (lf 2007189) (lf 2007189)) (node (lf 68725987057749) (lf 15033172032) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 945860936248999974) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838659603) (lf 131954482937968) (lf 1044956066809085988) (lf 5838659603)) (node (lf 1630403) (lf 95661404307484) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9150566958536455831630) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1062954527366152242) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 15033720928) (lf 1098993765584617520) (lf 778255)) (node (lf 131405532717199) (lf 116559507521594) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 1004413776705437704) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 1004418179181199434) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p32949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c498853938eca4b6a97bc38125ed4c163489304a5cb0e0497252bd86ea4af29c8c57d04a14b9e1c092e6a5a70ddc96952bb809e4aea971c52525c54a8e1b192a2857f0d8c15f42c586c60b12205c52908154e3e1c0905689cf1494273538d86fa0e521f3c38107cd0f861c083e087bf0e041ef44058a521012201c529080510262948408864f0d84193432b86c20caa196c3610659110e1c1844284eb091413a4271848a09c213bc24504ed112e1c1844a888b0e0c222426f848a09ba252c52709490c961b0832486530d8419442eb84920baa14dc24705350ece1bf83b287c70e041f143e587020f92224c383089113be29284ee89d7149427544e98a4a13a2276c52509d914fe291853ea6df0dfc9b7533787064cda41ec3611079183e122860e890f0144243538b8c5e19a29c4c12f00e209ca9c3c8850f5723243d542c184de09d42d582c0a70b0af407e80f501491efe3df8200a70713fc9a6538180860e329bfc80310df222c4374801919220029bec62f0cc54dee11a812ea6f31a749bbc38d105a23029bac13726894dce3d188c0a6e316341ca536f80f216bc1d9536d81fa03e4017438d86ea0e329b5c51b0eca14d29b4d35d0cc1111e1c18446a6cf14049a65365844a4d8e0e381e2a48b1164922524788c2116492347bb90461eea9a6c23326994d860e68707083e135a9afc235038914e628d8538a6bb18ac314856ca6b70d840c38324a6b3146c3ae85350db64d5e44288c79192231a9aac51b044e140429a5353a6a62c341998b0aa6a70cdc19a8beca6a3169c2ee526d82622092925d1272496115c936534586ea010c0b293150719111e348844696334d1458c534fa3b6440c22b91fe888f0544223534d8a361d9429a92dd06dd4d2e1c085ff0ad94d26101820d03894d1e2f280a90a9e0a5444b87e5902a1f929a2cc0f06622fda9a1c20b042e07129a0c14708914cfe00d802301494cf600f80a4a677149c29184c4a67301b413a53378a4a149c22153358b5a16ac3a742df84860b7a999c2cb18d94cc61c18147088d4cbe1c18446a65b166402e85bb010a47be44f878b90fe1e2a8f3d1e723de0fac8fc529d848a169c13847e7a53a1f9a995c0e3056d0b0e1b182c2a65315d42dd4291848202a41485327857e4c9631b86330ad90e261ba8388a64715d41c65321a64241dc08890c0a643045c08c905aa63f356c6b484f51ac14c763aa871ea63700fc1c7c57b071d20b643f882ca63304e4020845925664ab40b247a390fe1e8a98bc37503ba4af496a9315905e1e9640a87a48e1b156c2ae870ca4ff16bc93f53138eb20db2988c51b0ec2104c29b530f86ea15ec1c5530d82222b1a985c7dd0f914c261bf85290a4e0eca983c23925d51fd605982948263233c3fa412b8262081c0955251a60e16042be9250a60f45942bc9166a4d74c1c920857f24d54c1e2bc857b24854c160a8844a86270d74189530380720e2c04093018f0a209a96dc35925b54bfe01c838aa5fb0dfc0398101076546be1208243235d4bee18b927ea5f300bc94282e906514bde05d83e0a5eb104c2068abea5e7205c978c8df0fcd4bbe104821902514bb644187b391ae1eca975c0f5025d4ba62fc863a84e7091413952e781760f8a93fc24524fd101e2948101080d4b9605d83e4a5c71c2421a84eaa5c303d409552df8a3608cc96d853725bb207c444c88b11114b6e1198370a5b301340a0802ea5af13246a752d588c204dc0b352d38b3e019c1d252d193ba4b3e04192cd8f961e164688784a59718bc33352c980ba065404252c791521f32962c03302220342961c71908be1a7a128c23d007a0942960c5e30c114afe2f286089153230c454477b8ef622fc34f483d8d960644194424f907a233c41241b5807e09042c1824e835706d40d5821ca57b15fc0218461071d4aee2b4855507294ae632f865d0e9d4ade22c92b58272059a959c58104a14ac611382010a6a1ef446f8880a55f059c956c7cf0f4322c43d052ab89b2080443a88d70f7d4aa60bd86af034e1b8c953c7ad1116232a952c207040a0b0c3a2832aa54718bc161477f86ba05e435883150dc61ffc46f88c48cd70e043bf460f8b4e09ec18e807504e9182e30785430c15199633287370cd51dfe2ff80c507c51dd62b987850f161dd43bf88bd113e1a7494cc5490b75050e2a385b88283050c0a0821c8fab166c00385bb25321f52203c639080d4a861b182c0a53f14a4203483990fe20e294ec8df116520c6467883c8ee31dc44184007800e00042cd825aa53720c494cc8cf1131121e1be84868fbb233c3ee5297906620fa430c77b10c14a562cc83a2a52716ec44dc77511351fe63bd87f890671dd441947d78fae23443fb5291908a1f8a947c8d10fad121e2c7848707290af61b182bc908b1dfc422528d8fae23443ef528b919e1f52944c8870f3322dc3cc52878316063c0175285831a06240174183830a060c017528381c60b1c09052818cce1614334527f80f209d293ec80911be234a1b7c35906dd02360468095005d48c6329864f246149ee2b986d90d35277611e824e931b49e44ee89030596263293cd27913360b1c48b527985920b3447b527780e201d410e527585920b345435057809e0e5282ad05720aa00cc01b90a6a0ab415c82f803d20a9415e01a803b0082415a939c23306d9) (ReplayFast.packedGroup 6 0x4ec60e7821c82434ec40905457841e4a7aa24c7350e6e5122a2ac7b91021236e0e3870311b60792a29c7ab0f7951463dd871ea89f0a5c950544d86b620243c0835302ea0b5c194544b841e13b2a23c25f057e0af43a29446a893097c161944784260caa9d6c101275951163c9882ea88716eca20c89b104d50fe15092caa87b013c9b8543b809201a40175439a7424e52a1bc20f025d1ede3d5881b06e10786110815d03521edc0f05387844e05749c39354a86b03c409643ab87561022a19c36f03ca50c63dc881ea85f50341c647c38f321f0a459c8b30cb14e1e9c381a8a85b1e4c456468b8d161d3aa15c9dd284e4ca2a14c5bb284f226c3e554258eb20dbaa11c2230c46508628187570a6d507e0e3870306a950763ac836f28371c84a0cc8b11031505e12f832b04264a8aa0ac89510d6125a9e8c0dd03ea4f42a09c539270e069aa08c07d04a60a12299c1c703ca1ecc4418532a81f2774a06c7d3105d502e9788794a813084c0e24095812a0364095540786da4edc0d3540581de0fdaa01c253062950060ae81a2a7ff0a8c09553fd8c2615b29fdc0d901ae00ba9fcc4ef09da10bc28b53f78d72060424b46238e06071c1ad85030eae089c28d8881110620243d988b106aa0d4c0f181e50e421c7c95880a90bca19d409b8609114a1f74098888f052a0b7c35b862311254eee20982cd27754fd60c383288c3304c444782df0d6e186444953f3858e038c9e253f1809a036a9e2c36f278a047a9f7c0f3025d4fae30e82c927d54fb60509306a7d74f3c45d8658a7d31ed43d581a291b71c843ddc7bb11b54f9e050812aa7cb176433253e3851a0a929f0c18706554f7e04f937aa7bb01b413953db8f72200a9ecc3bf025d4e8e9d18536a7af169c139460d8afa4e44963860ca623089c98853d5874e10129e9c15d03c54f461aa828d25414f3e11293c6a79b4f049e5c81f2793222429c53c78ec60dba9e2c79b103d4f0e07a92a0a7831d941b75311a6224efe97681e4a77b03d49d753bb8eca0dbc96e85368cb722d432d53b9838e079245dc82111751ede3d987a883f31ed43db87ab0f32046c0fc81a0a76f1eb440f53b583921c0420f84d69173222445c53b388c245729d8c8490f294ebe31792a0a75b18e495053ab8c4a0ada9d4c28d0192180c152479d82421e7432d53a790c220aa9d2d39527471c849d0c8b111054e7e9448120a73b207c444936aa73720b43e25399912622029b0c781110101a6034806b04394d4e2c285dca6a3080444b479d8f3a22ea9a3c62d08114cae00e80a4a64f15fc9bc53238b0a4d4298cc62d0cc14c5e0728120a62744f42bf914ca6071d5c97fc50327294be622a90f6a5bf20443ab850311124e5296ac0f905794b4631782bea5870d54409888ca5670a341aa52b18e3e15e439052a584824d1a94ac36125f14a0e28d92b085830914160527386c64c9a58cc3752605239e01b92d08a6b1d7429a48e58af24b0a471c35925bd1dfe19a877e91c314749b048df80724c8a1cac381072923761af932a91af4d4c58c48d586b24c4a468c23d26310e3e1ba838e919f0dd497f48c980864c5a3fac5ed0fe9230e10492a4917f0ddc94a48b780824aca445c04325a921fe2bb89dc85bb090c16e424b847a092a1b8c35906e10ad61af82b485270904149429584820a521ecc37907b1213611792828a6f146c29b439f86ee0e7a1d2c37707490c561ae831484bb08fc12e4259847e096212dc23f04b5095e11f8256856f0d7c15b43d586f20f52188c35d06210d461ad835085730d7c15c424d847a0932170c24305c1208e1ac927286db0d641b6436b86b20daa1b4c35906d10e2e1ba838a870f0dd41c3442986f610a21d0c37707410e8e1bb83a2884f0dec213442d86f610b226cc51d09b10fd629083f48f83208c3e0482190462082409c8231025201641188048fd7208c3f547af90461eba3cec8230f39080644582008f73222c3dc4815911621323cdc88b0f351eb644587ac8023205400847d3902a1f4a3c9c8150f251e3640a878c8ffb20543fe477d90fe1df242bc87f10ad1e4643f8790916b22dc45a484b916e212a3f4c8b70fd12196464886490d7232443545ef91ae17ba458c8d711a921d646b88749017235c405489391be224a3c0c8df0f0121ce46f887290cf237c433484991be2122404c8df10111ffe46f87fe915f22c445f487d916221f2403c8b1100d21ee461887a90a7230c4294841918621023f8c8c30fe11e3e461878e8c4f2344313485191a221423f7c8d10fdd223e467888e8edf233c3b7485b919e216a398c8e70e61228e4708730912f2394398489591c61cc2449c8dd0e61189e45786268bdf228c2f7454f9126153a448c8910a9d223e447854e8f8f225c2a747c5912a153a100c7c504011f0e3e182008f831f1c10047bd8f8208023c0c7bd040100463c080108efb1df400847798ef200423bbc77700211dce3b980108edf1dbc008539780a212149c6434f86b60d3a1a9c35b06a50d561ad835489af147426b44938a3e124a24ac51f0929125e28f849687f314841fc43f78a420fda1e9c37907a50f5e1bc83d687a30de41e8442b86f610aa9cac51b0a6914c628d85308a67146c299537186fa4dc29b5c23326d54ce61229338a0af0df482b534b848e4d2a9a0c38326814bee2d792faa623)) (q (ReplayFast.packedGroup 6 0x3b8c1c694ea9dc733647728f0f05f62cfc7718f03089a117477894ff8b1e5372772cee31e063a7c0738f070aee336402089dd0f9e22bc3e887a32a265394472845f1e1627a40b34ee39dc63a7c0738f070aee336402089dd0f9208f4a7f8ee51e1e5394a888ef1009e4dc478583b51df23bd41bb8599111d54467728f0f29fe3b8c2788e9f01ce3c1c2bb8cd9008227743e887a32a265454230951b02c93b9677180e71e0e1d3439d82fb05463c2c3318ee50506192460654ff9d3e039c783857719b201044ee87d1105a113423b950e9dc7548c77894ff08ee549ca918ef11c523a7c0738f070aee336402089dd0fa2544c11e951126e23b8c02580a91bba0ed477a837700ba1df2a7fd5271c523a7c0738f070aee336402089dd0fa21e4478181dd053e53fc77155279e16039c783874d0e763bf433086471a01548e74f80e71e0e15dc66c804113ba1f4441692bd1e1e0bec1418c04aa2f11841c6551581ce3c1c74f857719b201044ee87d10f46544c0b38b7308c20a0c17d8f0eaa230d8c2fb9371002a0a6aa83c58f2a2d336672d82f919b1538640187ad034536e60dd834899b30bfc0738f071dda1cec3a48f0f0df21b641418c0e967f039c6ee8155042a082477682872a0d27a60ee82a31c51039e74f94e11d3e2cfc02089dd0fa254447878cd92a4634643d18e9f0082544c0b38165044208f46dc835706c20d8c3538d3313d233846568c6f292e071c0bc8803040203ac073877c99b3544478795232a2a3364a92c2f51dd219fc2348efe99b30d8466c8ca705b60bd47745523967e5444a6f8f0eaa4311342c384571dfe547e377951d8d0a1aaaa6fc44d0b0e1bbc35586851dfe115ca6f5515aa223c3c74f8b3f008227743e8882d0f461f2442d81312a2605940b3951505f60bd47768ee905be0cd437784791a2d546e06482211b720d5c1b0836319b2319c65381c702f2079414e87b11dc63b94a8cc2ab0f01545e2419056aa2b2cfca898e9f00821cec1048f030a0613f41c6842b1de23bfc238853f1a255446a728e9f167e01044ee87cf115e1f443d195052a221a7aa72c67529ca3ba2a88cb3f2a260d84a888ca2aa2704e409b8eff2a1a3ba2a88ce9f008216cc34e81650ea61dfaa86c3612a03054434882eaa9df17d430a54e586c219b433982eb02a23bfa59fce9f1cb60bfc7878581167e3c2c74f8ee5049a1f344548ef90c12193c77e4b3fa9ca0bcc77482ff1e1e19d474f858105f23bb44ee87cf115e201c59f869d089a0a8c19c819529de01240b981472a1a3bfaa77cee50502540259fd4e505fe3c3c59f869905f23bb41b08cad066a3044a778b48967f0bfc78782f91dda3a7c2c089dd0fa220b459f847f2a1f0e347784b3f86c2329c19a8c0929de2cfaa72d4e51d3d543622a94de9df3179477c8ee2a9fb53f4068550b9a5e0cd465555098fd61cc2a83c1c5033a2c32a82c46129bd540e199833126e705949b9869caa0338a410c82091bba049c0878a66a9ff02a40694ef986c6177c2f1829b018a3be2a7ec78f0f9953ee04481111df94ab60b292ad10fd53e62cc94f780ba0e92a7ac04129e7059495689dca9e3166499454ef83720a02a76c499266153ae77894e98b1e11f4a6e54e7877a4ca42cc8ef4a9cb0114a6f54e393ba1a7445787cea9c3160ca6fc3c11de15376025938ca9b719d434e54d98fa21e2c04482c71dc94dfe9bf8496a9af0d841b194d580da09baa36c61d28d9534e1ad8703112553463ff8816a78b1d8c11782cd2789533e4108730a99b0114a07d40f070d532e1238245057d532621f84a4a98f1d9c2eb86628d171a3c34554c58e061c82a61c2e702a61a14180544f805e4db4a2754c18082092aa5fc76b297b08e429f54bba5420b0c14c82630ad952e639a87450cc552de357817b092d52d604292cda59a2772a59c05b007202149808388a9631abc0bd875d045a068c3d387ad10ce232c24b86e3072e52be2d983c8a8cb1d5ca3254ad81e203cc01740938126022c01754ab838e1c0c1a954a98d920cb2a53c6b903020c52a52c50303c9528e0bd86af09295286400880ca93f202c451549d8a72525c402888ca90b2024a42549ba50a00bc1718328a5b302e412392d8a933089c0e484f7277f4efc9ca414f866a053a961c1c7044e508438192c2a92f0cd40bc86b106294d6611385010d324d62a4ac35b0e06186c449549383221292a48c4f5160d523e38093a2a91b08b40d3548b8d5e1b7a0a7c1792901052e0a7814b043952260bd9480a90f2d642818afca90b30845fe941f16e9520e0bc817b196552063ae9413845a504a1d5c0ff0c5a0eaaa3fcd73081e2b82a3ecabb081e342aa3dc40d1a7d51e631c8101081151660c09458a8ef0d54a21c80b10314bcea21838a856b4bcc15a53c184664f029b0cacb1ac6104c6b348b3912622ca3e1c1810d72080440183128f6b1f0c08f41df8a3605ec9b085388217071c1ad82230216077c084810f0f7a1eac0cf410b8f6a1ec43d587810216067aa3ac05b04b951ce39f84eaa8b718e4a2d5471857a51be109832ca8db0b2c32c53e9a7d207a2a2ad45503c551ae6b18503177551a60c48324a8cf13fc1169465a72a4e8438f5463900a1cc2642c0e501c632129d1c757274551869b682c2a8bf0e0c1c084e8a8bb185c9e8545b82020b0aa2cc6b90625) (ReplayFast.packedGroup 6 0x166412180370bca27743e48771111e0e9433f848b265e40ca700c36105d60d8c14d8e011ed63aac7bd8f171efe0ddc2cc823d006e17944ee87c90ee2223c1d286731edd38061b1829b0e9a08647008efd1da6411c79680370bca102480e89dd07c61f24802883107d602cc1ea4efd86ee19d412183630536166477e8771111e379c45f8f3307d2178c1f18f229dfb1f2444c85b91c123b6474fc6471d85382601b887e9bcf16641bb8de69c030d8c14d8fe71fae3ad47f68f1f0c8e00dc2f2887f1bf71f3445486089bcf1dc444788bf0bda17941f483e32015378670c8e151bea383c6ec8de11bce17941bb8599047a19d444787c904990ac6a1385b8839b0f04073821504120d841b183c3039a12ec9c6801300a209bc1a281c4839b0ac41e18e0f1c021d3439d81cd271a013c9778dcf1bc619a432981171591073615880e71de20f0c6fa82190e9a102423384771dfa12e425484b51c06382474f8dfb039a4b5a7b9c5ed07a93c96009938c9e170b34783c2cb18c5338e5ab8cb5aa1e32ea657c01727191d0e557870794f60b2456442b181ce3bc43a6821906c20d8c20482b11d3e3bf49c68013002a09dc2ad83e28563039c77882190e9a10241e093f3091601f43a1821106c20d8c158938d0026005400b803100a2013c13b92ef0ab615742c9829b05d64cbc78384ef1e1602ac1bc870700ba541474091af203a40547618f251ee604e400885770bda19fc3e347079fae3f6c0888ac1083e2b12158c3c101ce3bc41b0846708ee12ec77e84b9096a1c1c0e68fe11fb613245a88d5d196a05eca4b86af26fd07360738ef104321d342048361039a33f45a88d591aba34e465a875f0456525c1f593c9100507360738ef104321d3420482b103991c1e7fc900500fa1d3410c873b041219a40978f450232194c56442b187d640620e6c51f06ae0d841b18cf71a76338c6578c711a7e2d2c116875d039a1c1c35c81810666525c40187ff1002080440b889505620dc280cd019099240529f9c0e729be01f4778874d04320d8c1e084bb096213042618409271a33ec63a8d371aa23554027875d04664bbc56194eb081e4fcaa6fc07d01ce3bc43a6821906c20d8ca6f938d0026005400b803100a2013c1e0827708124bbc2ad855d07c60a6c1758f0729f612aca75550f86620cd4681550582220fac55f54eb8e9a1cec1b1866929d629ec5638ac925ea2abc1648f4aa9f72b0ca75c10f02223d2aa6fc0e71de208543a48467094a2d3c1b0821501ce3bc43a48467094a32cc0bc8cfb0456339c77e8d4f039a0d8c63a874d04320d5c25c84091aaa34dca6f9496a9cf157417554e590c220daa14c577285221faa6fc80329b314840778200a71f20cc3b94a3994720ccc51e52ad826e4ab27e8c67f111d3dbe245932f1ee93c2e73d8fd11e4637ec75e8f6f06ee0904054805d026e3c0ca604f079c92387c71d8e331c82373c7118e2d06ee090c09b805d016621fc781c77d0fa13bf63a1821108ce11dc2754ef186c20d8c774c5af00f209da772c041033a4ab274fc36106c60f7c1f0855b003a09da72dc5f525c9039e0738e5b1d3e3bc40288ee508fe4e32772ce9f1de23bf43a6873b0b12163478386611e16191c6b48ee51e06039c72d87191dd14a6600e80da9d3f3b9478180e71cb63a7c22d8ee89d3f3a7c787c0450b06503a772ce9f1dca3bc477cc583167d3b9677e80e71cb6121402893711e163b9478386471df24e5c2b78e9f1dff18244568ef58fa60932776c7c90fa21f34418879111520f5406884110c113ba617f8f0e9dcb16249cb4e298b320e7a59fc04513d327743e8882d0715039e77e89e901ce3c3c2308ef1167e16347858ef91dca541478387cd11523a7c2c08ddd8c8e1822661c4db25c92cfe4f480e71e1e11847788ee50fa21e2c2268e9f0082415ca6e8e291bba0ed477a8efd00ba044404140e793d21134a898e9f0082055410a87430e7608241088b3f01ce3c0c22e8ef10b1e537477287d10f4605840ee850109f638a417d938f038a13b429f8b6281cf330c17d80e69987163c2c58ef11e163b943e8882d1d3e010498740e79dca1f2c44d8b3f13d211346618ef108ae3bfc34295210d563c1c36794e701cd3b8e05985ed07ad039e74f804102aa039c10a820906c637740e2828729b22c22661cee50fa21e2c59f89e9089a3a7c020950729ba38a4a7d8ddc967f0bec77680e7066e27a4a898e9f1dca1f243e594df0262226c7838ee90aee4a624f4d5131d3e010407383611dca1f243e887cf02621e8c457816702ca2cfc7718f0f29ca0beca928eed06620cdc66186a513d15396a898ee50f9204c43e788af1d3e01043e887a302ce059459f8ee31e1e3ba607382fb05ea3bb4774833105bd3b8e073822529ca1a7c34e8759066e0db4776881b05da2004774949705bd27a67718ddd167e3a7c02089e91e063b943e8882d08f25374a874ee39d3e0104a898ee2967f3a7c2c185771de20f0478349e99d3e010459f8f0f0b02277459f8f0f29ca3a7ca8980410fa21f3c3d188af02ce23944f48f0a967f544c74f8041167e3774771cee50fa21e8c0b2819d1dc53b96a608e9e9dc70bec7764b3f9d3e0104a748ef10b062cfc66cc7d113b92cfe74f8583008220b41c640e79d3e039c783857719b201044ee87d1105a3b9478782fb167e))) (q (q (ReplayFast.packedGroup 6 0x3f9e1b08363253a09ec7c1836106c64a7413d8f3b04fa37a475680450b4e09dc02a858313ba1f443c5808302323e327e8c469265d392601c882f104e1e3444d8085066a4ca2707c78d0109379e01c878d105e0e2a44ec78b1e4500c60e680310fcf1f9c2bb85751d5d1f9e7df85831da500c60e680e71de2227401887e71f7e3f9c0228fd11bce383c02e89dd0fa21e2c0418f5b01ce379c707810f054639227e8cf99008a3bc47f3873b0e9227743e8878b1fa2383c02e80851c2a06547478ff305fe1be27f9cf9906c20a2c46b4fd186c20d8c03682770aa2156c30a8df58e9a1cec33447e781ce0734018889d0e761d2495f86cf28561be42c587e706c20d8c02289dd1ed61f2c44d8df500fa4dd42c9828b04e137d6778836106c63fcc6fa85b700da18f47e8542b81ce1b3c1b08363068e09c42c9937506c6039c1b0834704e215443f35375808a50aa95fc0e7039a00c444e9375257e539a425c84b10d9539e12687cb1136039c77881cd1f4616642dd87d10f16039c7788fa30db23e0c6f38def006e01740418f3d021e537e1518e36a6eb039c0e68031113a4dd422694cd039a3f2c2c587e781ce3bc40e68fa30b3208f4301836106c609343e487d10f961f743b8878b113616ec2dc863d0eb618542ad85f50bee09dc7d48f1b00aa01b43fa83a31bde18741f580370fce020a9bac0e7039a00c49ba88a10fa6277402280411f960bfc737537581ce073477893751f4616642dc80e7039a22747e5863d28db162c35585630c294dd607381cd257f2cfc0184e9f8aa23a7a8d7c361028a0baa823d2a703451f9e165946d0fce23727f6c2cd0596319a7e8c2771d3f156c30a4031913a3abc74f8ed31fa200c47788eb50b32411c76e858b0d56158c7f65047913a3abc74f8ed31fa200c47788eb5208e3ab46f383c8a08f1b64a78502f85fe3b72018c89f105a40bc72a80311dba162c8234031870e115476481470716233c0188dd9037205ca823c36106c60bf4355855d04e209dc036828aa05f010c1c6845708c23b2476e86852053162c3554fd19de23ad41b08363089a3f446ec806d04ee15442ad9029113e20b41c350298b323fb62dc863d0c293f462cc805d089a0dd446f88250ee20e8c413889b105e1e3401c80830b7210447614e9f9de23ad4769836106c61b3c7f68de7068e376413782711d3e00e400e801f0ab615747558fd1089a1a9c1c68edd203b20ac33a88af0d393f461b1829b1d46090c02e859906ea233c412877107460e941f4848b07c64cbc75e8ec90bda3f427f6c6cf1de23ad4769874d0e760d843a483631d5a1be42c58fed1bb201b413b855b0cd218527f6c039265a067417f8e549fb711849ba4f6b808a3dac4ee4f2380ba021270ac041033a52d2700c10f0105379e13c94d6913b22747788de71f463efc7578fc50b3238046f7803729be2772700cef11f461664a6b82791e7a3e0c32486d9049a509c2db4de7913a3bc46f38e01167e3ad2700d01d1c023b640228f231c2a535c13c8f9d13ba1b647b5c7cb113653c2700d01d0cea2cfc7b58dd9007236d42cc824306ea0d5c7008ebd1fae3a8c2f2888f104a4c3a7b5c6950e9a1cec3a4836329ae09e43318ea71d5a1be432486d9193234bc05082c715dd379e44e8de71da63dec022950d1ff240a26f3cef11bce3ad47b58fed008a54347ed845513ba1f44416838e9bcf4afca868de71db240bc0228ff988aa503a6f3d50d0b320dd41b08363167e3b2433984551bce09dc2ad855d05d600940a2829b1caa3a8c02182410bca4e6c1c64de786ea0d841b18055003a007c03682eb1bb2158c46f829b104a3a8c1208de69d3f0d841b1826f04e2007ca73489d86c2227482392bf1d3e007c03682eb0d0e3f2c70c8edd00723fe44ee4e9fa57e3a7c8d754df8f96226c2dc86491e794fce02e819d01093a7e1b0836304ee157417581452a1a3a7c76c902f1d2a011443f8457285d3a7e1b0836304ee157417581450b26543478f8ec91caa115c021838d104e226c74f85b8a57f3bc47b28f6b1d563dfc022887f0b321f2c44d85b90c923ce28d7cfcb05ea3d92823d04d05ea3dea44ec89d1f7e407659f8ed2a03302e414d4fe18152034244ec36106c63f8444e8ff3167e3f2c6f78fc529ae09e40368f3d1f0609dc32485510aba09343e487cb0262226c2db86cf0d56113423484811f6639bc33f813f00824ab419a82dea02b1dc4802c82507153fce778836106c6164c2cc827700da37d244ecef11d6a3b642cc8ea70c9216e444e88a91fe64b0475e4ff39fae4afc7514fe19de23f847d18eb51e3f011478f838a9fc30d5c7f08eaf1b6a3b647008ff31d79380601c859900ba0ddc12185e30716209441788270ee2223c3c68e009fe700e46da859900ba0ddc12183571fae3a8c2f28ff3113e1f142dc85bb0cfe19f433c875b0c7e225c437838b104a20bc3b8878d074a528c0424ff98fa23fce41688ce9fc3166402e80371e4621fc3e487d10f961dc43c5889b117e020c2dc84111f5d3f5e1b18f6f8bfe031414d4f23808a233c78fc82f1dfb1f4c43f4e01913622fc1d2867f0cfa19e404285b90b76186ca51875b1bc321bc44b41cd81ce3bc41b08363039a15442b785530aaa16242c7858d04ee015400e801f00da0a6c1758de1072238047f9904d1f023b748298f3706ee) (ReplayFast.packedGroup 6 0x3dec3318f2685273c3c72f829317ea117422d844f1d1e3a6c7788e8497eb3c3c72f829317ea115c2308e19208640dc77890229c33118422b81371cbe160c0228375006208fc3a6821913ba1f240988e6d209a40cc18095131c32016c3b780b32022136c66192f70ac6110c24c84089cdb115c018825306c20d8c17d8e6d055239d47cc8283060a2f6a73ac46108ae04dc01885872856546c7c886ab060a19b416f4e6d9eb650ac7a74bf59d1e3a245fa8e9b006239ec2cf83bb1ce92fd62c1804500620bec15189dd1cda3a5473187c9060a179415487dd2516533414a42938062166c5fa8eab1d120a4c7368e7b05f63a6a73dc583008a0dd4018823f0cea11544ee8e850f92223c2ef85ed198639ea149c0310b36160c022830513ba1f24945813104ba002c16f867505253aae018859b0b06011422d8e9b05f639b418289dd0f924a2c755825897eb04dc22e84610527160c02289dd0f9204c494587dd0fa60dd414947c7844a50ca149c0310b3616cc11f874d0e760a8c3318bf51e5a0bec8298f610bca0aa43e3829305b60962796c74d0e7616cc331803104a60d8c7ce8f3b1e4f0a0c154864917cd2fd6018825306c20cbc182828305ba09645f68b7117ea0d2c15482250ec650ca72fc29d0062094c3a6873b06c2397c22b84611e4e3cdc17d942b05463c647968f331e26198c14183050c922fd29bbc2df05c20c141a581e52862235280cc13f203146be2c1951ea03319fc2154edda9b2225a764c0a705353aae1548e629cab1d7c36f83711b6b208446642ad80620d5c15682af26a11f963af837085cf095c75782e71d5a3aac76482f905f6395476e86750afe010c1ba8e231b6a00c4151829d1db23a8c75385e5055246bc47287e5105e0e323f2c13700620d5c3d287e50ffa3fcc0b3816505260b7c0e3822102f240628d7c04326ed40663c087b103c93fce11f80ad00be0042764c2f905f639542308edc9bb3154c2b186aa85cf0b9c7114b0b833a2c2a468c2590a920b7a173cea71d863aac01883050e9a1cec1b082a31db2199c3278cb884af2344a7d88d12a1a3b2433995211c463abc22a8257235e39541b082eb02660b9c34e804305da3ab46ec87a102ce54540b24dd990564af23f9c515096a144a173c04308aa4dda12bc25705463b6212bc2571fe60b9a12bc25705cf0bcc72a425782aa158c80c8ea305ce15a4a868ec9049200c4129821504120d8c1768ead1d4e0aa43f98257008e37640e28281033a2c223f9d0191d46179405382952a4e1f8a12bc03120323a8c154804308aa19cc017805501b6549c08287db0fe6095ca8182ceaa4f20b495e5525a516096aa91c19d2689548646895210afe3abaa90c8d129f70bd476e48d191a2160c2c094faaa2b0884a8a551f808a2772a8dc4570dde40caa8bc017004a036aa5ac05b29695336004825691a3234402282f32a1a533474282f51ff23a6aa66c8d1008a54344ee87d1105a545ca66845705ea40caa8ac6952a1a0b5c1b08335066e327c65381c7091213c40f287b110120d4ca5586710d3d544e13f836103861bdc1a4551180b64afa468c2f31c6e39bc468829d1e3523460188f3d008254347d989dd0f9e22bc3e887a30f92216c3ee8139047e1d3410c82a90fea3ea4a7d84590ce6234495b869d0d3e10a421581c90d5e05ec263870109fa136443b886b25ee125c1cb8408a0330d8c80c550f88aa3e42a82c6d90d3953ee17a8fcaa9e33c6ca75c2a91e79539e26483d6a52f166402e85b9010610441d1502f8b323f9e32385b89d031664720c6530b7138b605985ed07d60f52701ce03007200cc71b4e039bde00fc6e74dd39c5a3f5c7204b218b3216e258cd29707a91e2616582cd16410736342932e81cf04e495b869f09fa10aa018c0e706c20d8c0e68031253a09f458c87891ba6380c02280391bb1380e817858313ba1f44416878b06c20d8c2d3827700aa380c042836106c64a7413e82ff1c31380e0ca836106c6169c13b801f00260e3422681729ba71e2458c82ff1f951e2658c8fe706c20d8c2d3827700aa4a7413e87891d5e37bc7378037033a02143c287cb04951e261b08363253a09f413d85a704ee007c02a87890b0601147018dd31cc627743e8878b1d01380e022858313ba1f44416838d08ae380c1b0950d05d61a1c8194e038b06115c2268e151c0650ae1808ef18b0e547a3c4c36106c64a7413e8ef11d6a376472a8edd007206742c38f230f121e847f98165089a115ca8f8ec89fe704dc09c8eab2a1a3b2258ccfe706c20d8c2d38277003a0154009929d04fa3bc458c942b0afe3fcc75a8dd91caa00e40ce84611e464c041c64ff38afe01144ee87d10f16539c7f9819d1cc63a0604181191d01539e2bf804513ba1f443c580851fe7374c2308ff2a8573abc6f78f3d1cde160401b819d13ba1f443c5942b00fd2c661b083630b4e09dc00e805500264a7413e8b191d5e37bc79e8581006e27743e8878b010650ae082810f01b638da9bac0a901563c6c7eb8fa89fe715fc9ba4b198afe0d841b185a704ee007c00e805500264a7413e8b191fe6036c08292bf26eb53346ec52bf80724afa7f9c57f1fe63a9c6ec8e230072043c95fc38d2602020a7f9c57f29992c662268ff30afe05cc0ca92bf1d4e3764711810f16314afe2bf8b3e9fe70864104812f01b5)) (q (ReplayFast.packedGroup 6 0xdb20afc1c91f860e549ab903b02be119c816901f0a4a14a497b900909921dda0afc1c91f860e549ab903b02be41443a587390a4614a480f943d2096198438c8d931aea10346cb535788ee3c9a3bbc5250a521ddc69c439583923f0c1e181c91f860e5480494311c2611dc81d8e4d0436082c23f8e9303ba407c094811114a51de64308778872b0e540e48fc3203e1dde1f583b51fd50e567098e4d0436082c294901f0252044455f415f86fa41440b185270a4a11349ab8e9302be11640ac902d260a4cdc22294e71efa155495d8017076a0f0c8258243072a393480f8feb1c2640241bb805d01560fac3bb88411c314d5e2269051292240b42288fb8a637149c292852915a2107c56941c9a0a2072422694328393072426bc0451dad0726828857f071a20ac45781c90ce61a740b181c909ae055420e8385032a1b3c99d9441091121de9ab86e289af41440e486732a4215fc1c6882b115e058c0ca8e9310ee1b3c34f84d72a4e40ea43bd051039219cca90857f071a20ac457869b09ae3a4c81d85230a4a204e23d850c89af132438c931b20110726a9090510afe0e3441588af104a04c441781631b92149c28c8525205a0e0c9828f7d0392546c74941c98cea1e942bf8375111604dc34f869d0442072433e82e105be13f426b817910ee21e440088130f82525c7f9941eaa4341442bf838d105622bc41787a5104a04c41ba81631b92149c2929521205a0e0c9828f7d048619d4a94903b2a363a4c44581370d3a08840eb82df2a56140c34f552b8a46149c28c85250a52366c6bd8181294603b443587bcaa531194793552788f64ceaa90d0510afe0e34412885b0ce610ac09c8e9320320bcc7be551b88d63dfaa8ac06f2611544e02d876ea867118422a94331d25540e1f58d3896cb1dec415416396ca149c2928163205a3dfc22293371f023a4c00b81330aaa4144793903b08be4e347e194cd8afe4d120b1c1631f733c9c81d41639f7241440b194cc9f733c9c81d816320121324a7d8453089e3ee474954fb8a4a3512a78c3051ef92d9625d8b64a9d704441f58ad2a9cf149c292844d08c211647e1902d26e2005c22254cd88a24024a49c7411cd952462398f7e82c7058c81685270a4a14a41f083df004a158c22541638a4a14a40b192f71c99058e76b803d1e66412c2be85ff1e62058c66cc79119b117fe2928529018a17fc1f34163807a058c7498fe12922384c088901ea92306e45b25475889e1446288903a82c7058c98dcf332095058ea3a81631f864c6ca48847728615246828903b0e322ef298dc47d2861058e01d813906f6115c0b1931aa8eb077481d94418a46149428954339efe40b25b2c52516ca148c28954318a4a14a41f083df002a154c9c6542b881a2d52076c0e901da1dbaa0cc8c70dc54dde30d80e526a14b6ea0c871ca0a74bdc80450378a4e149479b502386520cac172901184ce15b25b2d03b0a462d945a98fd189ea2d625b2c52516a12bfe57f8fd116c6140c5b24fd189ee13f45b44163a62a058a15ac76525b603bc31282b49f73121c7e1481d87be40223c7c5230a4e35423c3c78f0f0d196e32d881c9f67506438f4f9d828e112a7bfc5270a4a3dfa7c0c685266d3dfe0a384449e6f0e0c9824e2b9c7e4dbc7154f338a4a14a4796c5f507bd3c9e29185250a193c5e3ab87228cfb19f438182e09dfb09141414eed8a3613fc34c853526ae1b7a57fcaff29222c02755c34106553a6ea2085b89d2b052c7e84e8980ce096a5c3c5a7170d3a1605594e69cf702ac2f18eec9ceb10a400583a49cdf0f0414548478bda02a41eb88470fa62772736c41d09e2139c2648d449cd317d41f14e5f8ae240bc729d42713b9035608880d49c770a6c1524e338156034270fc1c1036608726eec5e31bb9386605585e307a9218e77e8862991b166402e83a297eb10aca7288be970f0c5c13a48d18b3651d23ecc5990b751866365949285b7096c16987f10fb10ab626d934085270b9c1568583008a0a4c226940e85a30db46da86de855b0a4c22682e704ae00c47b28e371cde0b6c182830b061a3e0c46882a31f8a386402082571eca04dc71b829d1e3627743e887a302ce059411087cd0fe21f3c45787c9026217946de8031047e0d5c1b1867505c21a7c472834b069a1c4c9bb81e51e7a0ab44c587b10c320b42468c5811c310b6e020813700622e1c12c429385ce095c01882931eca38dc737829d008204dc78d82db29d609623ebc5810cea27742a2c2df02621f2212cc8d10f9227742a2854105be1f5c12c48d1a51604c446842db85ce0b6c71b82571eca00c41828f8317ea323470cc2fb1f953236018829d1e3608fc22c845f1f663ee415188b71f8a1f242f287dd25161fd414a8fa90012330c26d825b0ac6110c2cf84991f452fd60188e37170f0a74a7842db9c6e386412b8f65006238dc5fa83051f060a7478d8137047e0d8c62b8c6705f60b6c7e582a3116e3f145c38c8d0f92089438c813126ed386614e8f1b29d600c25fac29d1e3600c41b0836329d6311a149c2e704ae00c40228583052638cc70f81371c322fd471a4e199e1e118417d8e529b9f1e0440b4bf5860a27743e4928b02620b7c2a4825d00b6019c6e783bd1c750a4e01882530e9a1cec1b1829d1e1e0a4c7348f1708ae11847ba8f8105f60a8ca158f7f1e72) (q (ReplayFast.packedGroup 6 0x135629385291e224dbc7fb44238a4e14947ce415f82be0e76a8d902682bf034c0af9003015e41141ce847f1f7a15cc226838d104e226c41287710732371429185270a32149429484230db23e5c0dd84d7077a406c7f283eb169634dc69c8d3b074605ec11681a309aa0184a2944d78a46034c0af80af208a0e7423f80c9089a3ef42b9838d104e226c1cc821b041614a470685b9203604a497a930c884702bc1cc85730b750e7601f847f1f79057e0af803d1da1057e8228f7f204e19cc0578573200602ac211839d09a63ef422a85270a4a14a46a18d451a6a0e3421283cb02be2092269c05126e1108e7bf9027015e1d2c39c85270a4a410480d86610c8e356c6a9841f1a910e7611e8ed08733149c294859b0b320e56782936f1fc9034e0578395073a121c26b80d307323ef20afc83106f2057c1ea4399807e02bc2ba8f81204e02ac1bc85270a4a14a41cc8d431a8a34d44f8838d084610941e5882502bf1dbc44780550736057a1ccc03f015e15d47c0902701561d2c39c852707324104269841f0a12198c6a945098c8e406a269c5e30aea0f5c1f6c83120090e667c090270d2a180c1f683991da10fb6291852709a6107c6a88d570eae1c6c46c888926aa2eca1ccc29f108e3caa069c4d7015614242ba803f07da0e2c417879301a6148c29284fb073114267c087410a4614947db84c91cda356427f8d5e89b322e432c44d79f023ffc8018fad089e0fb629185251a8a351c27a8d4c873b3e04064821b041614947468e7f1d0e13241ce8bc5089e39cca7f8dd71d0604a40888a56873b39fc7468f811d0e13243a08e6d0a4614941ccc5011ab10e5605784811d1a39fc226839510b639642bb803d07121f44416838d1ce611c417a8e87050e39aa1cac7c91cb20e262bb8250850f132480c415f8b264c247f240af89ae3f0c76b8583015e393401f8287089a057c1c4838c82bf0a1c23c815e87130a1c0af839508d240b481d8e93105e1e941c44395850e12040af4389815e393426b8fc3007e0a1c22681dd256902be057901e83af149429492f682c714942948d38815f135c7e1815f050e1204749804308f240ec2268389104a216c4188469205a04e40578163201213241f5842b0a960f420b1c4d71f86057c14384811d26010c23c903b089a0e24057882710a2209442d882f02c613640bd8469205a04e41ba8dc90a3217fc7988241072a075c2a4839d073210ac00884cd015a1f041168229082d075e1ca84d71f86149472d904b0af617fc79885e504821d2c39c8661050e057c234902d09b21204749804308f240ec2268389015e1234415887d104a058c0bd813906ea1a546e485230a3214a440e888f0cf60fb429685091af608840eb80ed0f8114b628c85250a5214b444988c50db6167420684b91afd167625c8da887db149429483ef0c810e5626b8fc30a4a396c825857b0bfe3cc42f282410e961ce4330828702be11a481684d909023a4c0218479207611341c480af091a209c428882b10fa209442d813906ea372428c852907da2074447867b0b3a14b41ca87310c8319046be459d8a46146429285071b461c5c320873087db12342a4859d073210ac26587310a5a192c20a40af905e20940b184d902f60a1c0af8479207611a481685270a523fac9b78f09047e0fb4264881d20121ad40578871092d0fb629485271fd64dbc784823f105621f4412885b106220bc0b184d902f6135c7e1815f050e1204749804308f240ec234902d02720dd42268dc90a3210ac2a5867b0cee125c438886f015e40241e883d701da0fb405888970f8214b41108508815f14a4293936f1e1208fc0b184d902f6135c7e1815f050e1204749804308d240b409c83751b9214642ff8f31077a3fcc709819b00b61f040578010903b1364143815f08f240ec234902d09ae3f0c1ba85250992108c80485ff1cb63cc482585e50af6223a26cc5250a5213648294787918e2252288c22d0f820e5226cc15f050e11e481d8469205a149c29292d689af0a1c23e815e879b1e1c0414287850e3f0c0af83cd090e3a4a1e6c2871f86057c0b181950a46149ca7f84c51c261bc40ce8f9a850f057c7c0902d0a461494a3a83cd09ae0a1a1e6c5831dad0a1e0af8f81205a0a1c09c813f1d260bdc7be4287850e53ea1cac3ef0a5a1cc2143c38d104a0a1c1e68feb02be3e0481685230a4a13641ca84cd0a210e56143839507d6407a1cac163045a216c3b8815f1f0240b41bd8dc90a3240242ff8f31048203b41ca84290a920e9440e867b00ca4aaa40ec52709ea36221cac37b08460e5226cc38d104a0a1c1e68feb02be3e04816837b0a4a14a4509901f09b21dbc053881d07c2402240ec15f1f0240b42648fb889b3057c7c0902d0a52149c6b6848d0846058c0bd8a13045a0dec6e4851900c20e7444785df103a1f04100888d10f213642648a1d272913663828dc90a32402426c85ff0a5a3cc42f48896903b149429484d5103928763b28d068eef019c2cf83a2879b057c291852702c6065426286f11f36085c3a3852926de0ef4784832b1c26407c0ce805b257e3a4c20782f729e232fa143c15f0a46149c0b18195098a1bc47c0902d06f614942948d8b1b0e35c450e842508460e547f5936f077a0a1c61443958a4a14a41cd83990ede223c05383cd0bbe0f9c80441c99b9e) (ReplayFast.packedGroup 6 0x3a849b78eb8819f08cc3b2939d06e1003ea20800e8023148c29284830a19003e05785270a3214a4069800f1d1a39fc6d98e9d06f202ac2b980111ce600fc22d838d104a20bc413928b10621e343c9889b00b2033c1eb854d0bce17ac0748e7926de0ef472e8dd700b604343b79329010a09740be86d10db21b5c38b81a281d33a747468e7308b615cc01f838d104a20c405580cf07a60fac74140cf80b2116c2b9803f071a20ac45788250ee20de46d985270a32149426484cf1d0e0e0c9828e6b048619d4a6d86d10dae223c2f383cb112e21bc0678493092a01941d140cf8a46149c2948d7709ee2f0202cc5270a52166c2cc8e5d26de39e2008c0af00223a1c2648e830192086c10585250a520ed41e18e791bae04a4a75401186fa02ac1bc85270a4a4c142338e6b266e1114121855d0aaa04cc00f94dd2612375c73c8e8300660fac02e877310663232007c0d30192086c291820b0a4a14a40af800f2922004423f83b5078604a402c90171fbe381c1f58111159e2b542798ad280b3034c0af800f0022016422890210192086c10583b507863fdc0948e1d01030fac088931a80b3034c0af800f002211fca494011815e404c008808100b21b647c581bb08fe4cea040d01329223ffc2288dc10192086c39c85230a4e082c28c87470a4a14a437c847f03763fec1da83c31faa37fc0948111159e290c56e8adb15b20fc40bd8705099a12342884059a02652447ff84510192086c2918527041614a423f84c51b223fec0dc812928fd0046a488fff202619cc057857308a20dec067847f13e21f1441c878b0022163480787191a9900467fd8dc10192086c29185270416146429294dd076a37fc0948fd50066044456c805d191a123c24683f101022b7456d84cd09961442007c15f01a602bca8d800f06ea15d401f801100b23ffc809844f0ce60e3441280cf111e08f476040cf8a4e14a42cd85991df64dbc7ea4059807e02bc2ba83752a36149c28c85290156041c6e1903500b2116c46f80e9104a20bc4138771251620c43c6879311360f5c1ea810d099e033c7ef936f1e02166c02d88d104b652cc2dd85b90d6218740bc86d709ad033e2cc805d07e6033c1d24107807e113c742824f0719016605785752a3640d4703845b077a0e347ef88251062041c1ea401182be034c007803f015e15d4a8d85230a32149429485470a9600446e18fff206a02ac2f385eb08b60e34412882b115e016470381b9077a3f7c09d806100ca405c1f58d391a762d2c26884f50a5e1e0493d87a7034d04eea8d83bd1fbe1dc47ff88bf020f0fac80b4059aa3601640878f52819f16ec04286d10dae3784a51405988b603a401f8575071a20bc3c9810d104e226c6e18519019e076499492bf0da21b5c02c935081d315d402b81068023152c2a3815f01a6003c01f80af0aea149c28c8529089e0e34412885b02fe370480985091bfe004480c842708560034005813d02c603a477d8115a6de0f22083c107257d043601f81db021a033a074c825251600fc468825b0b3a392407787c28023370401f8575089e0e34413889b104a4a2c3b885470a4e14642948705099a00446468fd526de3bec02d88d104b652cc2dd92bf0b721ac430e81790dae041c0869350802313343828dc1007e15d4227838d104e2144412882f0a9a0dd4291851901d204ec3c78425002203b405481148023149c29484250c9600447ea805b26de3bea08ac61f1b82148c28c8d470972358c36886d7112e228c40a82010bde0fd408a8647083504ee42d854b027610a40bd8d4709762d4a074c61f099a1c1401f8575089e0e3441588af105e1e4c412885b0ee2152c27a869b0da21b5c44988971102205407483f90c82123c38a40e983de03a424b85388c832054100852f07e91426069817f202637040af800f007e02bc2ba844f071a20ac457882510b61dc42a6854b0a8e0dd428c807d0372142438284cd077a3f54320861f0e2a1094246848f01da1c6c27a869b0dae225c100852f1ff51c6e29185191a8e2d4c25c8d630db21b5c0d287178f5e1cc238ac54b0a8e39d2325c42507361dba24bc03f09ee125a320c3bd1faa06e403e8dc10a461464294839f0746123c0308ffb1a762d2c29794530341142601f8575089e0e3441588af104a216c80c8f710d3a1b641778f8a892f103c067417f82be034c007803f015e15d4227838d02fe3b8441787d3007e21fa0bfc54b01a6057c007844f007e02bc2ba838d104a216c264842b084e05fc005883101560f4c41588af092e1a742ba838d105e1e3436c8509032a06ec0428dec8a131b6429185251ab252c45a844978a46149403e81b90d3a1b4436c8d5916a252040d283eb0f4e219c24b400faa3602bc7d68fcf1f6e15cc33984c908a214243258711001e1904759400f89920de47428843108a21843e2800f08551c4629385290b36166435acef326de3e9a325cfad0a4a14a41de8fa72a063ec2320cdbb015e1b4436b803d08a219cc43185e70a3217ac44b886f0992109c215817f092e0e5c1e4459d83b604341e680ce8a133f3ca8d8fb708a219cc05785731b761464759823d0a12151c296c69d252622f2284c451099219cc2b983791d0a210c42288af10c21f1434d8427085616542cb85990e221c540bf9414850f0de4143813f0ef1135e26884cf26a1))))) (q (q (q (ReplayFast.packedGroup 6 0x38243e788af006e0e643eb87cb11361f2409886750aee123c02c85270a3214a434e869f255a108c36b86d1292e19f49b788011e86225432285b8899316cca8d81d88837149c29486b487af16cc0ec85230a4e1494294844d1efe0fcc1eb936f08363e9c227850f1fc9106e2d981d9089a3dfc1f985290a4e0f5c9b7848709aa114422a8fe526ae3e9a1ebc5b303b211347bf83f31dee106c26a845507ad106e2d981d9089a3dfc1f9800f0836148c29284c91de6113c2878f04899311342c79056892f3e9c0088fe4889719fc16f8429294e1ae49bf4399827204dc1cc83f30d22041a211cef702c2120c01b857713ba1f44416838d07af0ed477941ef832a03a20b0c3bd1fb20ef40f78eb91e8601642d982ff03b201040b043998a4e1494099813908960fca0f7c1ef0abe13541eb83bd07310f5e29385250ce619d41f99305020d0e6675c823d09aa15cc0f7855d0ab601642d984970732003c0ec841b08460f5c1f98fd506f6223c2f6829d1e410e661cc8eb8892f1f242b989dd008a125a0f7d5151d7254540f7849787863e9a246c2ff03b10e66020805906733f647a181618aee394c1d141078a4e14a40b040e98a46149c23e86f1098901662cc859b0a46149c2d9805906721c441e184830732003c0ec841b01d206ec23f943d006e131408386cf09190e662cc859b073213542c983390e220ed477b8059091e165c2ca85410a92149c28c8525006a03a44ee87c90fa21f3c3e6813110b61e8c45787f1092e0fc41f98467088a007c13b82a71e863f64329811905a50fc609c845908520594215869d0d3e05ec36b870128290e6619c87110b32166c02c854108fa1bc47c094ff26760fcc2418195027200d41cc81650f421f3c26743998b320ce4388859b08fa016437883b51fb24cec0ca94ff1f020e641f943398b32166c19c83f1089a118422b84d51f020fca24bc303062e3db409b82de87e30ce402183f101d1124e021838d104a04c409b82df292e4d12247c5270a5236fc9b78db687e31504a0743398b32166c02c85410b660764074951b07e201141f98ff909a9076e41488a90c0d05867b6936f1dd501662cd859908ea15040b0903700b2120c0ed8339033a0fcc09c848f0e220ed47ec83991dca03a21ccc3b50b36166424180350a82114c1cc80e92a0e277471f87d102221e2c044448f8272115ca9143f38a4e14a4780936f1fbd0ce60ed81610b660fca0edc59b0b3211d402c848302c240dc2a085930b66135436c8339001e076420d80e903b605bc01b819513ba12343e887cf020e1e2c457943d091e133438884551fbd0ce62cd859908ea135436c87390e8e16cc37c80590906148c2938155006a06749a184c5089a0ce40058775010901660b090370b320ef47ef849700b21324249854107861c44a1784930a82133e4ee80e8899b15042a49504899316642cd844d08ae116438894ff09a9125e0dc81da8927010c1e1871082c3124c02c8161008203a20b0c16101d10ce60ce85990b3615042a4844d2a46059438887a308fa2304a8284d482c3124c02c859b0b3211d42a085930a4e14a44ee87d10f1605849b783bd1bbe067424741618b36166423a854113ba1f2c44d87cf100e1f44416878b0f461f240988493092e01642a485191b7e3db409b82e105be0c1c26484831dca067422681612676071c36785bf0672022470a8763044a03841668dcf06dd13262a083c307161c4224bc2170e8e0ca42cc859b0b264d0c1de8ef701464ce2249c2170e8e0ca42cd85990a82164c2d980e903b606540dc8483006e27743e8878b091e3bdc0428055051609d2247d30900aa0212241c5270a5237e49b78dde83b716cc0aa80e903b6120a246c5990a8227743e887cb105a226c2df8647091a1c441da8fd8891b15041c544838b6603a42cd859908ea15042a487390a46149c3a384d50df21b64262844d08fe1c44022937888eb149c2948f8926de3bba212c2f903b1106e29385291c550fe613c933881d3149c29480e887e70bdc0ec43f18de20fca16dc78d1075076e0ec80af03b60b6c3678577090e1c442dd8ef51141076e16d83f103b202bc243857703b61c447db8ef307e63e1417b8f690cfe04fc18282df0fee1fe494787cf04ba00044ee43f383760fca1f8c5290a4e4dbc1f881d887e7120499d43f1890e120499d81b907910b6e0f780ae83b711d47bf41d9801e02bc7108e5903b63a640ec857705b63c7c73942db88fa50f20ecce9d03b214940078e2103b63a6472d8e7f06f202bc72c8577047a016474182db1122226c73383a38aee390216dc525001e38840ed8e991cb639fc2f682a11cc1076e0078e210a4a14a416d8e59047a0e8c057857703b63a0a1e5c0450715076e1e580591d3a07641bc854f1152224444d86470b6a181c0ed87191ce64d5c74643a3815e39642bb83a30b1e2cfc73943d78a4a14a405d83e68797178c2f28e7f0bfe39821d1ce59001e388405781ef1ce6013c23e938c85b74bdc73f41ef8aee2cfa0edc54f0f8a22a441686070d320e1a0ecc5270a4a19cc33a8e871e6e39aa0bfc77125a505f62348f8082c70aa416d41078a4e14a42cd8599020d057e02d88e6801f003c2ff815f01920a920afcf33001d04f61f58776827733741658c50821b0fac45288311c31041e7f8936f1e1903a62cd859901a7) (ReplayFast.packedGroup 6 0x38fe19d82829c5705e42474e2789da139c0e7932e83d31d940f44e218eba3876116949c8a631d842984e138b3250a2703c045071937fe35883350dc537e63b086570a7137ce07b937a9bdb053410e421b8ab2155c10d4de7806e382402e92ce9bc3069c95386de9bbf06441954ddd8eb61dfa6ebd5250f91373e944811c99b3167c74448638fde1f2c4ee41eb844a23520f4c8630a6d079e01e8cd91fc106a60f381eb03d106960d481ed034907ce0f981e29b93507c381949e9b8711847874dc1a6de4bf415e4dbf8ffe529a6ddc75f1b4536de91892270c9248926d9c07504e936a693681609b4708aca034741845a1d026c9c50310f5364603c82729b134c0404449e980ea27a246fc75f0456237a6c3c22b116935fe68a887b1b1d35f65a2887b16cd35ee0bd8179199134de1168d258d621d1a683cd151a4a13e46984cbf8c924902657ccaf0ca6193c8944cafa23e192488e4c2d8e6e1d1435286f8978b0ef42024ad38d6205e49a8406b80da01ac1964acfa16a043c8384a578eba08b429c4a1d82f2504a509d4d3118927c6946825a93d30c7413a48e393d2193c47149e9a30a194c8bb48e38c9245d246fd49729a20db2460c7370e8a1a942e886f8917b00d483748b9918a23343ff8821062a07b41b648b78ea6188c97f48b586da2296a0c881a90bf08ac42f48958466217a43dd36b10c74b74284485f8eca4f2c2844847a3de020a422c22127d1210e07b8126907321dc29c482381460a2a40ec25f0bcd201e3c88e328ff31ac437147f78072379c04147f581ea0af232bc887116a195a3e2c0ab050d1f0e38194628f5f19d409b82e08f4b3a6c1c54793826e058203fc03700fd0a1e12182868f1f15f477f417d82fa3a523c1d4cb289d1de699294ba83bf08b40ef47758ad24a523b9c5711fcd1d1e3a98eec81ab00cc06a474189ea523a39cc5751ed51c6e11394a48e2f1d5ca3347158ec64faa23ac5a108e91c4602089dc8e0b15d49c046b5807e0e3234ec571205d1a6e2b88ddc8c970d7ca6c464584624eea320c4fb276914d628d85348bdf1d743bf43cb8b060f2a225c18d0895179e0c38eaa8b3b1b0ca64459388d653b22a7c2252849153611394208a5f09043fa4511847a22da284c7651045135e07b934689ab080c107812c89a3304c2078c1a899f02a42f28294899b136c1f244c98aea547a24bc5a10b461d3a247c6b10625123605c80b52541120e3a2873f0d264d7223ac5f10b0a15b2039c0730439112e132832a888b04dc06944258b36096a03fd2cd00fd108e29480f70439106e11581a287f30894117822b14650fce43d885e87e319a4142862b04ed0f9e318856c87af1d9447143cf81ca104430d83f6874b1a1c35543998a4a4ec219cc2390259086e0c181c4842f089c0f2420b844a4ee20f7c75d2915058633a82de81d30774069c041255e2772040c23d116e4c2c3fa4011889a07bc7c081610022034c105808101d23eda040c44d1f0201042bb85230a4e115c703808113ba1bc43e884c50f164b22105c161008215dc4f4844d03de058402085770022016410b87471de6082c4ee87cb11360e643678339065216e47d886870c8e086a1ccc7cb113615dc02c85ba867301b402c85230a4e131405185b91f6209d4323855d043740a47e4420b8a46149c37881c3098907be0b08041002211340aa80d300b2149c292852904163bcc7e784591f6e0e0c9828445266e3da409980250aba19b42b183e71f5a07bc6f9830107f20c0c3eb420b889a118422e8f27208907be2bb823d06ee01744ee87c90ee21dbc44783cf1919058600881611d661184770416182c211347c08ecc81033e4c0aa8e07268602020b0c011089a115c074c4531e4e3ef2040d33b033a1b3c9964011802211342aa93370b1e3c9c1cc4011889a537422680d30a4e14940749057002232bc22240118102381c22c80111c3902060aa9055089a50c410d820b02c2389c7608ecd0252020476341618aee05849668f2282c315dc2268059032a27743e5889b07e216ea074c44d06720e640b084531d9a381c80b803700ba07bc0428195033a03a47c941ef8f061dc464683eb28623ffa0b0c39900b2148c2928ed1204e383480d8577006e01740b087830f1a1dc44508c8d074a16e420f840d1ab10586706805d02c207bc04243998732411422c90268733117c22990348673113429385250a523e042229337004a158c1f3839908be3b8470e9013067240821ccced11c1a406c801833987d6382464681d990721f420b0cf971c1a041e01a93f281a7041c293852901a5041e0b084830e721d1c2d9857706720fcc08384d503b20e641eb842508ea1be414586d918590e663398037073211644ee94f30f9e0654457869d07e31b3c99d41d982c2120c01b857713ba113419c83f3020e1354339842306f6058424180370aee123c02c85190b661f243e887cf0f96216c3d1882d115e226c46f85b90b76106c32286d108fe0fc40ec41078b66041c24644238a4e14a47a1936f1dcd041e19c83f3020e115c229841b076a125a083c39906720fcc0b08483006e15dc7728423020e4ab44ee81970f9204c442d844a8847058424183991dca0bc423a4339867205f426a43398a4e14941c19305020e0584241803700b21324211844d088a4cdc00f855d26120ce2211c1610906)) (q (ReplayFast.packedGroup 6 0xb24115822515ed079610589b70caa0792105c64d03cb082c6818b5f0ff2232c3dc8b9d03ca21140e38b34908b1ac43fc817911962114437815d092a343a105c2c906da206c40f88c70f72271c80b820b18bd218e39f89b512b235f4431822b20c925664ac921d2239229609587370e9a1d2c39f84970c76159c2b283bb1e2225249fd85fb25d203247ea83c10b66041410f823912b226d4431c8631afa229480f8d67263e21ec6668dad1b1e3e745e948a59afa49ac7fc92271a6e0aa48d88b3f2265218e6be844d086635ec431901f1ace1d7c1b68cc91149218e6be926b1ff2489c43189c502be36ea4dac4ed086e145a4accc49095210f44ac89b5136e1d6c80f82c906da206c4638e410dc2311c34c8c4e9893131421b8959136a1d6c4db901f05920db440d88c7138f390437186af189126de8bb909e936b1cfc30b8ff32096405c7249009203d2566327864d223a225481d8bab2932349a4a4c0f300f51106140812b1e220eec2e987370e9a1d2c39f84970b664f943a2863101ee3ec4202807b043e08e41c092e508820ba41964441865e032439f874505f60bb44a4856d27f611043494949940a25643ad8949136a12a44db4949938e275c4a489e72347071c72e49599fe627849208958a2ef49ac8bb815f23454a4e02e88e6a51b33448258b3396660ccc5a24cd199a2542a6c3c75f1b0d4a2601b92cf049549ee03a8fde99931abc3588cc8a4db3fcc80b8d931b6149061648d9319394876119921ca44f3fe46be9231045a489a918cd2911be3332913c8950eba52746554d7d96ce521c6be521d844e08b457d51298896526a88fc75b0ff2232c9e4911d99fe0b2463b506f8bf60a6a807d00f174d4196694822d1689414e079818d00f5412e8258b6aa02715448095051850a0a2c19d8fde96bf328c1648c4496072d145af8b6d16663fec5815017a02e2eaa825cb4705922caa81ad0351675411e5aa903585922c8a5b3cb67206a2d0a81dc75d1cf2221446387f9194540d61648b2690c70b543f787cb24d6218c4e2851113ba443401c9064936f1d7c1b6881b118e1fe437186af136d271689790712a2245724dac75f06da206c46387f90dc226d434c89c485d309242b682e927f53c461028f10a05f2d0c1108ba6a05b2e04a028b9ea043091c1524cc78d5e331a80fcd0119fe103467b43f18e8a04ac06c80d707e237cc2b287370e9a1d2c39f9019092e18ec2b38235025e03cc80f83412935407e11a812f01e63f7c1a28280a0330d141455017971a0b245ea500fa01e2f4a809c5530c75403e1648b8887e34f9411a874d0e7e1d2c39b874525720a2c1a083f0a0131d9443d949909e213b46ae5005a11e489c909921d1fff01743fbc57b0fed3fee3588eec8acb157c2b24ff18e9a1cfc3a587371fe13f7e3a6873f0e961cdc7ef4ff99b5622546974ff78bf20f8a7f9cdab1a560b2464a4ff185160a141a08fde9fd71d343a58fe7816e02d410e44d189a229a27efd33504ed3dc60c18f71005d3f663578efa9a4b29e46378c431a4a319a7eac203286d3f3e01281729f9311e423284829e1b08147864fc3866e07ca7dcd27d29893ede0ba832c9f6303dc050812e9cbb140c72e871a9a4b08c46924d379926326c6448d3718993eb625a8ade9f4f411c3714f9d8ea608840ae86991e413e6e29094d29f2f0884a004f93866a0cdc6554f8b8b661fe27c4c33519453e163fd8e4c935b24bc19a89ac90ef39e435788769eff091c122824928e13df639f874505ca1a4c23583009ee305a40e24f6d848a0a027b5c33d1d813da621d86929ea717641454f438462103c29c4eed844a23546da8eec9e630f1c0954f27840a14fa0f9c15d0456141446a881b103e1eac3dc81f29e4305e43588e849e3f0cec7634f1786520c9c0c682729e23084c0974f0d842604b2784c2d708613c1620786230a713c0620794228acb159431d47fb845a146c358817906ba1d6c2819395110a22043d5880129a6224c0d1848f292e1bf40ab803505c2016c041878b0ff53bfe1228249064d07ce0f981a29df7534c3818ef791a61c7a77ac5a10bb93bce050828a87cf18d41f34eef85ea1be2776c7530d321b7a775c74d0e9605040b94ee186763b82773c8c70dca1a54a454ee184be3b82218c73f0e8a10c435186929b7f36fc4624ee5809a05ca770c2e5064d3b5e39b8745068e1a8437c4ecd84920e0c348856c9d8f0b9419446e58d72060439f874510d620043724ec185ca4fd2392c247048a1fd2372c49528b2107416b86928dc31b9439286e09d731abc3714c6d98da31ba759c6990e3d208e1a288229d57027c0954ea189de08342524e9d8f76078a636cc6d0d32319a74dc17b1b453a6638183509d2b50e4a6243f1825e03cc1f84e9380fa504a069c13901a5218e9219179008a218c16a4e89a7ba4e2238bc22d0e8e1a6439487169d0f05740d448c1868e2302742d0470dbd3a0e63b8e7f881e31c273cc75d0a7139d60c8832c9ce713bc23285168563166c15891ae89a314ac2684e6da8723c5a6f9c09f1be539ae0c084949ccf484c59f91549cc350440a74e5da5da4e5216dc05d29f20b6c04147a98ea61ea43d688b111961c7439486de9cb30bac1804e4d82f21d6c0a7948d0ca61eb446587f899a30cdc1988cd090bf0cdc42f4e49845a37e2720c3330ff1) (ReplayFast.packedGroup 6 0x3bf41458283190a011c1339129017602d455783370c7636dc564463b8be22f1431d4adf95be0b2453f4cab8f120cec54c8179065e2d04828807d1b7624ba64ec5f10c2932561188e7898e3103c63882c719ed3136517856c8e0f1c1c1058c4985461992544d43d079110e621c843f098929265448abc8e0f07946268a49041607943838c931dfa1e24116898d0a5603243a6874b0e8a0a2c642807d008e44a405b80b5189208ec73c821d110e05d43cc9481023a0cdc0718c62992707943a14c8585160a0c0368fde8e0f0cec38381e5041629243c4821f1892319a10fc21f059a3252383c33b03ca082c524832f0f122a645a0870720a22ae403e8e4c98db2ae46498a8498cf1d747308e1c949329241058822989b082c0518b411fe12e362078d3e968b2d146814ae597560b1c5c64a4983ca2b945958a4895cb293c0f28a47154e1d5c3168c85045a14ac10580c9168251ac828807d15ca51f45a2c2c718f52b966e78536954f32741638d32949f079456548db8c9e236a43bc4c115dd20e63ae88768b430f1c14045338e8a3bfc39b83291f923c9a0a8c1510891087e6338caa841720e4260820b1072028c140824503ca1764523898d0976174c2d080c90e7e1d14577875d15ca3b040c393f507ce4ba428b82f326920714276821f149e2a9c664901f175233746838532954f0b1c73f8ccc949f2bbc3ae8aaf15122a9c52782c914b52a9ea4c8e5d038e2a9a572cb4104ed29d6523875d14ea08c45a28c4d17521abc5af8503272a221446386db18da1a641658d1494eb1d7457286af14ea2af4559935914a129d653a83331b7e3902666c2cd058e326c5c58ccd18b9313616682c7045e2c74626483983ca20e42ec8d0f1a3f347c7838d0097532ea41658b809a3f0b341638c789a1f2abc3c48a89148e29ec1648a5b1f863eb25afcd31059631ba497c4b5125d2c76358833303d920e610580c903ca1764523878915de08b43ae8b1d16be20e419b8c99199234c466e8ba9199b140c2994cc985962e7463791a318a132662098d0090731d142ec898d1dfe1e2457785d30b6620e45a28191107a3b1c23a83e705ea08ec7f59129009e326480f926b1ccd32661638e8310bd2d7e58e81e50bb21e245238b5f066e0cd46338cd096bf17642d9861716bd2c760f285d90f12291c1058b1d19320cdc5574c998e8a3bfc0f285d9131a174c1e383bb078232641f3847515de401453d8c93203d32663a28ec7032213143518f7c963b17645778789199216cc30b8c9895332a3453aca7515312a6e1638b1c94732a6c51c8cc9866e0cd45464a9b957629241988a9a98cf0b2c621420b8bb2082a509c22f108924be5468abd15663e74528492595762c0c43d8aea8c9b24bc1638924841707941a2833b148e1e2419785b30c2e2d7c25584b504162d143578d870c9a0b2c6218b8118de3e74633420b8f120cbc2d9861704162b9428f86af1b0e2ae45098a9e995f1d7c3ad8ab896bf1e245778c9910722d142548b5f059a0b1c69b4b5f96be349264cc7890416324c55c8a51151a3e1455e4c95858e313253ac2c914e9324e54482c91b26296a647c1c1047531262098b2998f20b1c6804a8995120b24578420b94f22a1453a820b0d6207b2509c2c90eb62af45098b28988f2d14572cae515012f4e1648aae95df2bbc5e94b45988e0b2c1638d1e90731d7411692a90d5e046441c4aef95de0b345a24c4798d20b346474bd3988e2ba2572cab505922b92593cb43058e2c9a5a3cc95058e34aa595cb47058e2caa577cd29058e324a523ca4715de34bc1638c9895df49d49994a4797a62bba3c4ca470f1228f41648a36968b0b2c6354b298dc61fe43578a94948f2d1452382c71651311e54182c9156d2f4e93a8aba96cf006401380da96bf0b2c32645ef8ca617ba5a0c01325312c0e5758af30a0629720f2c0a103c92be639f87451d4128be2e686130cc9279657d833315f1249e4d68333124d271e3a98d2c9387279419889c2938b140c74a49b78b1618524dac76306d90306060906e933f4f8c15c49598e0622d6a268816914b28bc4f082c9133d21163af836c8f8751ac6b541e5a7fe07922d4c14702e50c460bc83108acb16a41d94497859231ea1f8c9b509dd07960f293e507e2185c828828505160154079826504a60cbc2b2812f047235f424b92310882146c422835d11be525c3588d310f863372422ccab19a62e4c6c98ccc8acb041447182f9195e0104a6087d10f16020c2b286530c92427a2b2d09d0c9e42920f2d3e5077615940f2827b04a6091409580d7019202542d983f10e8a44a47ef80f3025e087c11c8845251a35f424b92310bde32e2422c8b5114a211481a48a59fe6412c80b876119760cc445248b5916a1d6c4ac8b5f223e1dfc3278b671692521c59a88db15f525660f686b116bd22d67f990170ec24904452cd332346337a2b2c3810aca218e07b8404908b0cd45af4497a4da34ba0f2c28106760792220c75d0ebe34a20f2c12b0e6e1d343a5873f092e4f94220863b0ace15941dd8f1112924fec2fd92e905020cbc0648fd5078216cc1f8810505f60be41768153083a229443184b50a7e12ac27881e51ace2c0c6648d870c9b34c45d48cab1f3a34520f6c75f116907960f281ed0416340c3ad8b5f0d621fe4465886f092a2e741108b408417))) (q (q (ReplayFast.packedGroup 6 0x321414582e5065205d410282130a7e14cc278809d1dd60c0434a872311b2192c3fcc1c719a91ea63fd862d0862038c1af8a2f0442185c3a286e50c0619743f6833b05ca0ca41458175040a084c03e8533034e1ea404e86951dd60c023f6c5210ea6088466a81c70e062b4c65146e5a7ca1fea241c7fb0c5a33da218c7530442185c3a28c5118ca0d6c0e387030a4203945698c4306760b9441e832918d205d4687439784420cdc1638fc311aa206c40b8991131e2024463886b0ea628bc30b83970a4210c4a6986af18ea129c63944318c5618a42b688c710d6315c2538c59199a3b9c1728c40872f1d4c3168c7f18aa129ca558c8105ae3332085ca2f044218b431586290e6e1d1421889e71a1a27ac637856d0a4203941af8ce1038e0e5c3c087b102160cbc19a87ed05ca3b1c102853f0a6613c49e98d18821718b468680e50a42071c1108c6f06be1ef443589eb0c5618a44f3856d0216057468c86a3094e348ca5186e5083a1fb4172848288630884316862b0c521d141ac8337058e268c4d28c870ada14840728845103e31840e38201072f05d40bc8f1f0fd907f61fb82210ff618b4315862903ca185c3a28a2f116a1d4c0fe890114f22ac4481835f01de14842b68a9f038e1c0c5698a8d067621220fec1e50ff60fdc51788b50ea608840bb862b0c52082c3a283371f86235440d881710d6231c45b852103fa1fe41cb856d08620cec172883d199a14cc56c443184420cdc46a881710123f0c3a981e50c2e23d42188a8a91eb088454c48b784420cdc46a88171012206c463886b0ea618b453e890912162a8c63694ab15220b5c19d883d199a2b4245ac7fb145e0fdc110862b0c52079448c8abd123615b419b875f108a206c43588c7116a0cec172883d199a2b9a45acabd15322a72424cec702ea06441008ab50d5e225a218d4d329562a4c35782d708622a523fcc245204223d447e865d18da38fc47c4397844223dc47f81c70e0631b41cb88fa83fb14843a982210c2e07f40778a7911ee23d453b83371f8623549ae870314fe205c44988090d5e52ac7848a8087ef2d1452741df80ce09720bbc17703be2c9c0bb81df116a1fec31689250e8a33fc1148ca906b20cdc1638b8918b6320c0e387030a42235440f8817040205e46258397867651320efc7fb124a05dc316863d0eba48740ef8b2d072e0b1c59e8afb166a24b44948f00872f2bdc4908923163e3c1459241dfa43a24943ae851b04161fec0bb862d0c5618a431e86171342077c1fb80e30ff20cbc19a88b7129638fc6388253130e39e45cb888129a64bc442486af057240b45d1828d072e20f415286190c263b324a5c5d90ff522de5c788b719111fe63fd863d243a0fdc316862b0c52082c30b87450ff20cec77f85d91c7e31c4145825300fa52040ba8ec7130e252c626498781c61d74644888125e20ae414682a50c06271466a47f986be1d7428d87f9172e2e3c5cf87030d624e647a147f98eba32244428881118e22dc63687f919ae16cc2078c66916f26ac4d38623193d0fde5c08987131622dc62841df8a3618b431586290c2e1d146868ce1175a31bc072840f1e860d6c0e381df1102348c97888490f020fdc0ba8179072e1fb4252833b107a377c76682530c26267a4d0c337058e277c6c989a11709277e64389a1881e217a45acd2d058e325a3f6ccad058e313a0bbc9250ff618b40f286170e8a05dc55b8a4515062bb452c8aa915aa0fe419b8cdd038e1c0c29080ef11aa0cec45a4177924a1fec31681e50e8a1d7490e8177147a28cc51b8a3b149629040778703038e140c28d8a851b2505de3ae863d159a26845288a7905aa2ac454f8c890a060d7c3f680ef038e1c0c4409283026251944048c6d02ee0584a5549a1866e364c52949258ff618b431e81e5168e24945728aa7133b26745c6854c933b277c16389a1133a188c62f49df93be278c3118cde924b07945a387fb0c5a1d145438ad701de2ab4579870314ba071c55d87651606487428d8925150b4e541978a39289a22023fdc1e50f122a143fd81e5148e082c7858c9b17a63402657c50527a532263a992fe97a70cec114898d0e8a0cdc1638b8b18ba3f0c64488d5102e2024a558d0705ae055441e8329188e05d428f810a950b07943c487fb149207946558a47195e0cec5e98ab914b62a14555833711aa510c0e3870306b6185c3a294ab283e0b5c155883d0652311c0ba851f1a1f1abc9a84bd383ca2f4a683c74506763bfca55941f05ae0a341938301054a099c35486a30be215b23fdcd1f0ff531b63ff8809292e0aa4a0f492f9f72507a3fdc1e50c2e1fec57787891956291c10f8335153224ba3fdca490f1232ac523821f066a31b47268a990ff6294254cc6b1066a07b42d98179066a36eca0888de843f087c54c4b2d965a0b1c5a44cdd938e2adc56a8aed152e2aa4115852113b31ac4a698817108926564898995058e2762666d4a32916107434a8482938f1d7c4e34ca981ca038c6414c4999520b1c6254b47968e2baa31dc04701b5082e1058c490c7533263818aa8992313b46484877896a50f2383c28b063a0a1231dc1e50c761c1c43b4bd397a629ea5e2cfed178a3452655c22b0442294231dcd1f0c75326e5af82c719352f161638c8895bf2b7c559463b83ca082c3838a4715de1e244c687451956) (ReplayFast.packedGroup 6 0xdc440d88170f5621ac449841b296e528c33d84cb027201745fa4b6f866e1d941199481291a194c3db4b5f9036207c4358889296e3d0c590929b117d2d1e35e86bb0ad92d162ed834705152cd612f82828f3b08bc07287630c3610443ce4b2f859a1c72596c17b0d5e1d7c1b8881b0f5621ac463841b2946116436f4b2b8ec208c42098538964f0cdc9c9408981ee4f6426b4087811200040434b2581ea0ce2537cb1f17ce29bc1638c0c95bf2f1456f4b1f963e0b341648a60963f2f7c1658a669607532c017936d00da0b0a580cc0f14e20b3461d42c5848a0b1257bc22f06dd2b9e290835f0c4a542415b4ae5830e071256cc60b23aa480c23090fc95af10449e24ad589f21a649254ad1a3fa475c22b90fe956b47548fd845721f9188e119862295631cfc39986669553175c3b38668954f160c22b813929e92a8e11e805b15373c0c1254a9596de2df41648b7295231d843ab8d30932f160c4cb480f8c06203a4e3c75d138d2a2e1148caa88831d6c2204a878d8a3b1a542c6c51dc12a0e19a8e2a95031b147b54a7f8d96377a2cec5af1b21062e0c5859c94fb0b245f04a77a39246f4860913b0af629dca06939094ef0e2c1e5803f215d29d677c91bc949f46f477c913a94830f1c3324a3b8bf20f7a51bd14314673c3c8e84a13834e4edc1b4492580da2622325c9250c964d3a4efc9df1839182e305910308b643da305c45f08ba476a2d5c851114e182a298c2ed065913663b084d90a6109c62d582709243248460549eb962e2c341648b088caf1d8432b853693cf119c9c649e5961e30141988bee93c7307c602833317dd0f5e60283d71835277e60d840d182522ee24c81528c9b4f1c45d864c93ab02cc7b9474b8e9a1d2c0a5932e938735246a3840d1a6926b65f18c09059230aa4d5c57f230d269e89b846121cd268e5878c1f066e30124d0c13908ae4d124cfcf0f20f1267623b943c8fc322bc3f049998b0248224cbc57b0aea46124c5c5770afa160c92649898b5609ca4c3d20908c244024a5c59b285124fe23585a8925b4c4c2c0858323b524a63239086924f013423785a8924b4d3c22c846123a5248e339869e87ab093c1ea4921986a0b245f2491b865a0d22481c05b00fd23fe31892e510c523de02d88f58afa239a45bc8cf0072362245ac04308c24c9a348c05d00b6463a0a8c69102a121260209062904715f44ee480f8af649423fdc05d00b6467a3d4c03705b50fde1fb87a88fdb0cdc5a9465b8ec6196c9e747e989ee35123e3c75f038e1f1a32cc15d04420cd479043418cb20d023d4d21d205d07f63af81fd06e1196619b89e483cb19640f24723a2461154888471d8ec60dc2372c333066e2cc232cc927066e26b2326c7630cb1192e97c90fa834308ac0d04623a7964e4a0a2c14502e517ee01e94288bcf08cc2e6c765279914ce2d4869289070cec77f902283230cec77f81911bbe3b1c8084475840a084c0944431852e035c15243f7a43a08ac1128b0087e31c0c0e383519d3a1c821a0cb9506622c1215cc0a105010a6e0e783f0842f51ec6b341e5938624fa085d0131939030608584c1018104ee21a8516818304ec060865d1046042a060c1e5021604ec060874506823bfc4c68ec108ea208a060c1e515de07940858345018216cc05184bb0502094c2588a7481830d1464240bd8e9a1d2c2fd829b018202f410e420b99360b345af413b8216082c3a6874b068a0a942fd829b018202f409d8237043a061c93d81b1050104ee10582a50bf60a6c05e80c11ede0a3408583452042079430b87450862120c1fb813b0c7a18b43118753042e0d6c3818351174e32a46358d09283e1484407880b0fd2228c15c86b104a6179c62443518ea618b439f851b06a2220429984f10a0613d42768ba48a6708c4638853686a31c0c3a986170e8a2024a69941f06a21ac416b93f5171d085e3a9862d0c2e335c5cb8cdb18a2039420782230a0614dc44092f10572094c2ec828282772bbc5d485030276507c0e3881111121ee42a68117042d0fde08581e50e7e185c1ac82c7045e0b343ac85330c5a188c1fb8b8918b6320ca0f87030a422024405881711a6228c42286d30e3e13c427e8c9087ef18b401486170b9a08bc74183f70a062e0a1fbc7030a361d641fb45cd8c5a1d6411783450e9a1d2c3a28b7f18aa140c2078537111a208428483331882061c760821d26ba17340df90188c472d1c4ce8ae48a670b341638aef1332265c5c58c5d0c46507c0e385030a9a204408b87b9042d120e68282c718f910c69f28c9287ef14dc4408883111a534c45888210e3e1b4c28443978d3213fca3241fd9b6a1b82085c1fd02161fec316862b0c52185c3a28a2f165a2cac3a983f70a42039429982230bb24f94301864d072e0d6c38181c709060cec77f944d0ada234c2188ec70e3a1b4c0ba935089072cb43a98617090514ce57d82c715ed120e642832f0862534c3588a9b165d10c640b8a1316750fde59282c716790e5e59a82c7163d07f608581e5147d042e08581fd173a0b1c5c141fd83ca042c5294177a1a6043c847410b83fa0fdc0bb87fb0416042c1cb848313a610c2241c62d0c2e091481089d513121974072835f1c7e1fb2218c7fb02ee0fdc0fe8a2f02160e5c3a982210c5a18ac31487370e8a15b421884830f520cbc37286030cba)) (q (ReplayFast.packedGroup 6 0x12ac6a341b59d623eac79f85210a3a146c3298415109e215c418889f07a2151c1d1411b8aaa3eec758845f1ce2164c7d2859918b61dc444c83a31e7d0316290851b0c8e0fcc20a8fb5109e21543b8887d18b603147d2845f0b2639c2037c3b70ade01bc0da811b1082010c5c0845b070e20943cb885b18dd2e062aa856f207e3a2c1c7884f10a21dc44138c5b070e3f8c22a85932049210608d856f18da0e2c3cbc825104e1dc44288c5b071e40fc8188fef08b61264621438f8a42146c3238414823715bc15688250ee2316c08d42ad87960e1c22d8ece8237046c75b8b810ca63d0208dc56f189a046c1568b890f2e3b2a156c045170231b43298f50823715bc2aa85210a360e3c24c88cf104e214420b81191082310c156845b0235310e28f8c42989b15bc290851b007e31b41c5882710a2105c0888117071e3d42621c8411a850e3e24c8841071d310625a8d9a9083147c28d84b51aa10e3e24c851f077a350c22d8e0a836b01bc1db85550ade06d41c7803f18da0e2c41287711062316c0d58ecb1d6e3afc26d849908ca110a1c7c3b70ade0e3c22a879798de21844158386871f0edc03781b51c4a15542a9856f0a4214747658cc31d7e11941568eb718b620d43b88841104a0f4c001838a855b147c2c984991cae11846a141ff877a38120dac06f0b660edc2c881b509e2310c5c08653023715bc022838b105e1f4c301872b03e207fc393851f0a36382408d879711621c846b284ab1aad06d62b7804518da15541c58c43104a20bc08b88310fa606ac7a385111ea20ab473241ab8a421474627406f876e155403781ab0b0a3134412882f188220c43e981b51c2e376c5fa8045071e37f470284db18be14446ea41b5904e214441288310aa615bc290851b007231b40da8bf5082e044477c8e251d96330c75f4c4d8ade233c70b8ddb008a4c3a620c82b10fa310470b8e0b08b60312620c8250ee215542b785210a3e00e46368c4108b611848128e8b0b2631347f14c41905621f42b781b5018a31a408c8f56836b319c62181191ebd06ae2b78e11035640e422d8c6902323d720d5c56f007231b48158555014e317c748846108ca06aa053c5210a3a136c80388cf104a20c45fa83d3209202ac0598e4b05423cba037c3b7014e180c03785908357147428f851b1b0a12ac6c5406f814e15542b785210a3e06d402a806f18820e1c412882b0ee220c442d887d07422fd463780c51fba3f4c7f182ad0355317e2379340988306d40378055014e148428f845b08c2115462088250ee20e8475b8c611fb931061e5930f1d9e395c765803f0372249c71241b5988206ac02481b903690ab623782ac836b174c05241ab814e148428d8ef91cae4af44138851082a193c75440c58a3a146c62f40a78ade319c0228c6d0796209441788310fa61dc40d58585206231c405385111d2d029e2ac85570a4214740248147005e029c1e9900d0176031472881b51e6931c6290851f00aa01bc1d08fee8357319c1e588250ee220bc3e985210a3e144474881ab00aa01bc1d08fe8835715bc0228c6d2056051c0248dcb0796209441885590aae148428e8519005e029c1e99007018602fc0d5893e98db11546384c6798da3b52620c1051882015403785210a3e146c6218417109e1dc41d08eb6988304142aa85210a3e146c63a846108aa31046218417109e21443b88827261e00041d08eb71cae164c7654c41820a15bc290851b18ce31041c54c75820a15bc6344c71871a4e9c637c51d0a3e19cc2134c67808a319c636c5851db531a6290851b082e20a41c34c67808600fc2ac85570a32372c7258e91024a048c0a093fa830b19cc6de85590aae147428f842d084e04cc09c844d1ce2013401780db02e606140db84228a0f045c79f43f38a3a147c33984510a0e0fcc21345078a3a146c38c84510a0d319605d802e98ab193c79f438f8a3a147c22a867318aa0e3a630c0450aaa154c2b78c611c7a46bc7878e7b089a116c2308fd31fc60ab473b4c618a3a146c62e838f104a20ac418887d17ea3f4c6618fe318bf1c642834c5d88b611847f18e7718b306e44934c55a74e109a5f2c0b501764a7a1dbcbe5076d2fd6290851d0bc60f421dbc3b718aa413a5f2c3b7209e213c3b88c5b1fea2fd41da8fcc876f316470d85210a360edc41a885317ca105a1dbcc591c362fd47e685210a3e0eda62ccbf51f9a31641e2904e98b33164427877117ea3f3462d83b91fe9316e290851f1c51316662a83c7209d315628d852118a9315e41d878d020d313e05583d2876f0edc6274c55882a194c7b14c51828e00ba627cff5189b01741d04c4b8fa63822624c47f09a5310e290851b07963106414841697eb3be476f4be78832214c3e64b818a42146c5c04be582323d8a5e9c67f05bd2f16281864483d308cc0f44ba98d5a1d1418a825305852e9630893fc974718bc5544b9fa4ee09da5cbc58129c52e560e39455283d2e3607e82748d131a34344874e971711448af4b8988b62e1622a917a81f339a433580f925412e061e5882908292dfe2d3827496df08841118a3e964b1d4c381941f24fa1c7a414c85310511a0e34186810e9d19ee07793aa8c874ef43b5943f1649132e3b2823306e2206c46386af0dc6207c4448539165a05ec5b783370d5e1d94119851b06b210343298643019e) (q (ReplayFast.packedGroup 6 0x126421e84e5085e10ec6a383e7071e116c2048e8b1b8e391410380f7261a50ec70541d98a42146c69d851d1ab227fc1e88499087a10bc21d8d4703b20e3c22d804d1d150f4628d83a18952351c22a845b20490e7e0d58005070201bc1db8fbb073e38e41d08fb505460fcc7e343a18a42146c69d851d1ab227fc24c843d085e10ec6a381d9071e0f421cfc3b7000a146c7dd839f1f8e1c646b2439f876e0a7c7588f3f1e3a160408b81e68357147c28d8d51000a000c1db851f097e130467d8c431aaa2d3c19b81ab08be0e3c1e09038871f118422f8fba83571cbc0f881fb0e4e3e9a062c0f7081100161db806f00060e3c26d81ab078e0f0420b85210a3e00147da8e051fba15fc01c805d202a0e82002c3b700060e3c26d841700de06ac1e383c10a3a147c3398415073e20ec41b878d10c231bc2168455000a002c6f880c5010510567d284151bed0e7e290851f073e0e842a0800100ba31b46f841ab882e148428f8fe9205606ac1e18fc10afe11546368c6f000210620d5d02b082e3fa4290851f079238440d5805d18de1066a7283a0882f0ed41de83bb1c223f048158415807215fc636438f871e147428f8d4e87db030c1f243d98e8a0fec25243d3865e0e8e19a883d19950e3e25584a90a2d0ab628d8d46836b00547e741aba72e0f0481584591d21046e2d186c30ad9000e15681b502360edc00181ab0a3a147c1e98fab071e213c42d83a31f6a19cc637842d08b204fc73882f31ecd0e8e24c83a287a7191c3b942ad876a046a0dac11b076a0edc00181ab1f760edc00187190c8e15cc290851b0c0d046e1db80030356191c290851b02360ab47d2411b8006191c03785210a3606d4a6e8415109e1dc462d8df702363ada0dac0030c8e0edc290851b089a119c0da884f08290ab662d883510a610520ffc04f10b106ae3238573071e1dcc42788510ee2209c62d92bd070e4c3c467845b08aa00fc2838427070e115446781ab03fe126415683a38a3a147c26d8d4e835711547ee8c5d1bed061628e851f0a3631046c24003800606140d541d987ce100c20480bb01fe00ba0dac77110b6316c6378fdc830b01bc0da844d287a53741da81851ba238f471281d91c1106160da844d076a01bca6e85210a3606146ed8eb70222316c20b8853106906160da844d00de5374290851b030a316c4208e0902221f4442b8416830b061441d87d31c1237920dac06f0a3e146c0da938d096a12a46a841b587260e8a0d5c00300de0edc0d5903f07a606d442e883318b6164a1e9c44d08be4e340288e96836b0edc637903108ce0e8a0d5c00300de11dc82b94dd1db616ac72881111c2d000e1db85730a3a147c1ec800307a600fc0d58c6d071640348188825036a1dc481f8c5b09b63fbc24c8d4e87a70f6400183b70ae60f4c22a8c6d18de00e442e8e171066316c1de8fee87a739446e685730a3240c40da903f08ca0e8c2308e97009a249c0ca81b9036e06b470b8fe701b6041445b43a38a360e8c62141b58ae613c422d8797070d000e1db8003083217d40da8045007e15cc290851b1d523894329841510a2209c1c382ad08aa330c76541b5876e15cc290851b07162094413877110a2316c20b84150ca60a8c7188f4102220ef46f240038ae6148428d83ed0542000c1c58825104e20c442881b5082a194c78a40038a42147428d8003008a0f4c754883f0ca6214420a43ed8ae606ac290851d07da0e2c467800307a620fc283883318b50fb6290851b104e214420a86531c6106ae01f83ed035510662b982a31c8600fc20c88290715106620c8f468a0f38f41de8dd0884f390c8008ffd1bfa316473e43d987b23f1a20cc5210a36194c08b841887b30a8c71c8f3f030a3ac20dac5210a3a02cc2f683d880df01bc2b78427104606d42c48ea91c12208c32387730a0e013c290851b0f921f443b8885718b610640828859076a3f4a42cc0bb01b5046e32385210a36046c20a47738a42146c5fa841510a220fa303c41510a2215c453889f0c0e151c3b9458980de162421348558ece19822c4c56f104606d41e18de4836b191c290851b078606d46ed81190b1210620dac647036a09343e4877118b621061da8df6836b148428d81b490471634290851b1db63d7c32983c3036a385a3d4c01f02e516ae28f83c3076a385c3d48fee8b270ed47f745078b1a148428d85071db6191c20a8589909e1dc462d83b51d6d141e2c685071ca20f0c6e8803710461f243b88c5b076a38f2283c58d030a3d7c290851b0c8e105442c87d32721109e03785890b1a41243328f5d0a36193c28f8d53095635820c2c5210a36194c1c4811717cd031608c8f3e80df01bc0628eb10b0a3f040c282a31c710616290851b0a0e0e22062c0c500de0edc290851b1f8e109c0c2884f18aa10520c2c5531062216c5fa8fab0176330c97383e51f6a137c0c2442780de109c71c45078fa2215c2838416884f01bc7e385210a36109c20b88590fa64e44758442780de141a062c06f076e03147e085851f8e3eec38c8f3f0a42146c32785ab08290f460268e70818b01bc06283b6836b046420c811b98962162062cfbb0a42147428f851b018a3ed43398451084e217442884150ca63cfa062c5551f7603147e38eb1023606d41e88e39188612647d2838903b3076462d43d18a36396c621842f0747) (ReplayFast.packedGroup 6 0x105c01e89dd0f9e22bc3e887a30f92216c0558377047a371429185190a5210043be94f502ce1a7c5cb806700ca018411081d50f021efc10088811016200c64494970fae3de4a559037204e10a41cd8cee872b03447068e47007a160c4ee87d1105a1ad42268395208a3e048138457078e003a1cac46108aa0e7474640d19c8e00f47ac810f07aa400c05580d1072a0f321eac5250a5217fc79581e70afa3cb482043958a4e14a402d805d07290f2e1ea83ca880304e409b8400882f19d433984019ef240dc81343fd8eae39b21f9c58d29dd0f6602780da87a302a41d8c3b10a8615044f88294876327741d887c90a8e1f7414a43b78aee3824a1387d88763375c4ee43a38a06089ca32438f96564b7459742f189f223820fbc4bf183d07c643a886882a34d743344005844e4efa001c151096a054400280030d2a1cac29081f703e21c9c28f84ab098235e45e08d6d07a62d6a156c1d1071d07ee0238c6482a30014290851b1a75029e3b386aa800b000c15686ed03f605441e887370e661cd428f851b1aa2001435582ad0e6e147c28d81fb1aa2029c24c840901fe054420183dd07b610f40018a0107a2154420b40a78a3607ec00182ad0e6a1ccc39b83d102a21bb428f8d51000a12c4168400593fe280423480a7000a0f6c1d886a90ad90b461db84c483f707ec22684a7188507ee15687690956147c6aa8d430832147c260843a82a305440fd83d90956128a0a8c2ad07b207ec28e851b0a3e366c19787370e6a0e9c25484b1000a2d8c0a883a283f70f6436783d1055a1cdc001872f0a3a07c40fd87270a3e146c1688d9b074e12a420480fb01fe100435542d187b2147c156876b0a3a12ac6ce8d1b07e61b3c1e880030d2a12d416886ab05e2162c7cf43f380061a5439781f10e4e191c32783fc87b30ab41ec851d0a3e146c6cd87691b3d0f6625582ad0006147428d86ed1b490f4615687370e6a000c34a86870d0a0f441ec8769076e0b4639a872f0a3a07c4393851f1a36367c168851f0a3a346c197849706664fd466243d98a360f4428e82ad0e6a1cdc00186850a3e0edc6cd43d187a20ab4399873700061a141ec84eb041e102428f851b074e35421e8c2ad0e661cdc001868507b213ac1f9820f08121da41d3872f0a3e350c6ab8d55176633ec21d83d1150232ca1f9c6a300050f6628f851b07b2354429d82ac814f100c053929e87b30ab400186850e6e1cd41dbc3a7000b001420442ad89ca0edc00183d908f20ab21ecc51d09ca146c1ec84e3076e12a46c543d989c60f641f9849908290f6627183d9041e0ffc216873d093613aa1ecc4e307b21cfc1d3840887b313941db851b1a8e138c28c842f09d6083410883d90e9e127c20444e58956138e1db8c428947130424bc51d0a3e346c19b8b6087a30ccc77643b7876e10641e884c1076e147c6ab80030d2a1cac0fb81f10e4e147c1e98b4e887733ec6ab8fc3169d106628f8bb287a310641dbc3d1076e12ac28e851b095e36921dbc3d109560e9c258844d00061a54397851d03e207ec393851b16c60edc30c8151107a0cec6194401944a289c34a858f0b0e0f24258807d16c6378419a832f199630cc365809d29350f4625583d087fb0dc46da86dc87a310041e8842d0876100c1ed83810d8e1afc36582190a32000c34180f7089a146c81484b107fa27fc2b643fd80061a5439781f103f61c9c28d858f0b0e19841e4936100fa32dc1fe8b5288771cf425180a6885b086410985190e9e0e9c25284e3080510063a283d104261004252843d00061a141c180ff01f612ac31886350006146c20bc9ff0ada00bc2c785870792027460d43d180061a5439781f103f61c9c28d841707a212ac25884af074e1014204838107b60f743a289ff16a6358c21686850ada163c2c383c900fa37841978335183632dc04e9128885b186465b83351e4205745db43fd866a37821e9c50528a232ba1e8d3d507fa113400186950e5e14740f881fb0e4e146c1c084ab096212bc1d383d1144a36945b1840902a20f9c2c78587079201f41e98de0884f161c35544178c6a0ec420443fd80061a54397851d03e207ec393851b0d0a0f4625584b1095e0e9c5b18da50c320ede66583351d0a05745e7439f80a24e321c7c1cf005d029e10783fd09dd01bea0d836c80070edc28e851f0a360e7c1c780031b3612bc6d286991b4d001610984a48007001400183b707a201bc20b8403080a1cfc10784ee80df0f4400280a708060f441c1839f00de146c20c843b13fe0f9a053c38f00060edc1dd83b5077a3f04708857f08b6029c81c44198a3e146c6a844158806101439f944a87e7139c274873f28ad0f461c7839f076e148428f851b1aee360c34c84af1b010e8673d9390871f0e7c002806f1886148428e851b095235c450f8d8b14420e9c1c78af908760f9a1cfc4bf096a12ac1db851f1aaa355c34c8d42871f100c94f84990762083c27781ab8e121c2c2b64005835612ac00241d9892e359a002c1ab000a000c1db851b03b240e41c78fc108b60f421c7c0050006076481c806f076e146c1c7902b08ce351c9c6845f00a23a421c7c51b000a000c0ec903903560edc22883d083b30f0403783810356146c00283b7073e07641c783a087a312a46a3438f8a42146c69d851d1ab20f744ff81ab000a0e0403783b70a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4adc244879f09e24a2c098888f272a109432688810c42534a12dc6770d2e1b7a0e5c80110d608b4a5181cb034605e449941cb845a1d5c28d844d06fa0e0c0aa8035091213c49ca8881111a096c09a816703961e7a326c6b11506193436f41cb86e6251c47489450396544ca4b425b806a11344a3883f128a534c3718a83085e525c1598595026e015c12d81670f461f6a1d1ca110d2a11e44e98937129e0e041c18d930a060e8c19b86fb0e02139c49c493787020e0c4ad850307461bec38084e7145124ce25489b8923b0dfc1c189770c32257a41fc37f07061abc358883e919f189476e48bf866e211245bc4f513f90e8e1d19465045a2472283c61b0a0d229e07b840a913f00b4011802900360ec244ec61d14351ade3608326849f0fac35b824f1c310f4601e83d0913315f46fd89dc910f20cc4c6487d845607f243ac57b119d21ce2bf92be90d3187430d8991106627ba0efc59f03bd2186118876510c214e4443879910c20df41bf85d9079201f4051884d134a25043178aa910be28c2430c40f10b227ba42ec37f0702218a42cc37f070220a242bc29d2785214e05083c890a300b4011802900360f2a427c31f04e9212e28088f09083103c2098a1a907f251430c89528fdf1c0c3f74837906e13f42818a26906f255c27a8954906b4394851810f240520ce31c837f0702040420548298c5a100a320c7010c821d4c34c88731ded201e4038c1a904714145db477d8efa30723dbc7b714d1201e5ba8d9318411fbe281822727451f9e4be895d059225923f1c5f10be61d3a3efc179066a52323dbcc05058e2f823cbcd9314991df660282cd14d11dce43d8a6c8ed34c942b685f72541029e2c58685014d1d765e38d151b1e364c6cb47278be217dc9e1471ba8b63fdc33582be8e17262c4cb91650ae2458a363c6c70ca632fa363d23f0c9e4932361c2cd18111afe5948ac88d6f00fc1c546b58ece0542359c29b0a251aa601f81171fc115662b185588cc3010c1c5465181ee03c41f1464d8cea0b8231ac03f0c0f15d42cd87a48bff18bc06045e994ce0ccc53145d18e6a1d1433445c78b3a49fc9d6883d26dd16e631685648b6f03d416144958ece17549c543f58d5e05ec208861b01ca0fd442584948b57061c6d945938cea00422c4c6cb1ce9156614c92728a8709d494e8071254114a644e87d08a4f136c22442d394e60b346084255866e0b4a0b0c131047e19d409b888f0ede09540b04485890a06d228ec64f125d14662aa86148a0f0b34208864c89cb20242818703038e507ca6994c525621c6c35986b72549138e339813926e5073e0e7843709d1128e2c7938c892f33445b5443b80923142217c35d02f21f02216cb5328562d2a214c0e515ad048611782cd01ca04841e744198d8a0b941964417a79e071ca3b44018e520d4a1eac575257d0f36a508314858b15f416243cb93a6273c01743b1926e24cc01741a5834a08ac3db413f827e2f4a1d0c5f507c90e761158b2c87370b2465c43958b8e17442b64357980a29f460e42d3866a329c34c8cac83af075c81042cf8aea26aa165c58505221852162c03d07410a462ad85530bb909761f583ca83df15842ac85dc83af159c2ac86148393091c162411386c61dac317874e81a30d840c48ded019b1b04194405f85c60c92003c0cd05260be40038fc51d5e15f402f80cd0526095c7b28f1b0bca3cf406880311f060c1412687c905fe1f740988fcb052a00340b040cd80be3c6c0038fc51e7a034426787e30f16032401880cd1bde380c02d8e00819b017c78d80071f8a3cf406884cf0fbe4a3c0188cd91f461fbc1df8fbf0c92044c169405f9d5e3cf414e8e3700be043c6f780cd06c63dbc7d480071f8a178c018939100c61f24324928b1f7e33640f740cd86c63dbc7d480071f8a0a7471b85e31e7a017c1658eaf00c715f46fd939080bf0a7471b83631ede3ea40038fc51d5e4e4401e88070fa1001e79e8031053e3c6c06880071bde016c1518e371c060f4475740079e7a001c14f8031054638dc7579375007a0972003cf3d053e034478d803104a636f41ab8fbf000e0a8c71b8eaf05064dd401e8389065e075c3e487d10f9a018c02f87dd0f221fc41488113059e0b4c0668651044a071c0e44113822e3eba003d4df1e7a00c47df829f01a23c6c0898fa90a5e1f7c3ee928f0f923abc003887e82274dd40648f3d00623efc2cd8dbd043208241b083631fae3c6c0688bdd17b63abc3f3803d10fe1f243e587dd11360a542f4812d17be298458f81130b6e2fac199875f13b109760eb806703df0efc7d141d79e3600c41d880d180620aa478d40af845608bc52240659036231c43587ab066e08cc1c7875d296e05ec75c81ef291a15cc02e8b5e80b32ec46a685031a8d00462cd83050b762264945813104ba002c16f400180023b42007c24101521dba000c00f015e15dc000901b0ca63d62007cef907823ef2000c00f1df23ef40eb900300b216e444c88a10ee21f4c4ee8e09000238341dc8fe5117e0fac80d400f81a2383472383951f7a0ee47f2800f20063ccc82093910f96226c1e280af0d3a406a007c0d11c1a0e547de800f0b0253a4822400f9c8e02ac0688e0d072a3ef41dc8fe506ee00f411e89dd0fa2003c200877d00ce0044a7480652089004600883c5015d003e1e2800e80cb) (ReplayFast.packedGroup 6 0x4b4450c430d859a1732185c557131e072450b86211456186c2908245048e1c94a6582bd1222157c3a280dd1efe26ec4e689d706ba09241228247059a1d8c11791b9235246441a5834d06160c349a84621848a091c968455f8aae263c0e486210abe2442310c557131e07242098411142d157e20689088a0f08bc28341c9820218e40e44557931e0914013871b131e532c1228247057a081c39b85570a7d07c60f888e08aaf263c39294cb048a516c12382bd01ba1d147bf84b5041e1cfc27885568923071c1ad82230a421c0c3aa94c511b2234c40a8201112612441e742038d72080a2abc9ed129a272448289af0a42071c1118557095627da2abc9c906b627cc2b5802b0916060499787c109de21e447089fa8803175498c43138e065072049c4010625022e00d82350aae022c04993fb2869155e00d812b26f603cc9fd4547844e322229cc22125be52aa270c6391fed085e10b8d6289ab006c3b385d526d1107e37386ed0e9d0ff605d93f083b7151c0ed43b188ba115c915436b8b0615d48a442f18eb23ecc1b541cb844e08941118ab6834f145c274412198522ddc6048d93185d040e61586c314d5008e2c286148037006c0818851004608cc1c78763039612e426182f10c7a069c4768121121e49e40bd883311e6242c5a2840d1d250486011801b019e0e3c090437f8afe0e321bec76726f9008e0e589690bb6008c1a3801b03961b3c1be837f238e46f48df873922750486425890c8047072c4b48023174621444b480230242072c25f84b900362654554873f0dc6284445b887a8707176c14140238396130c25f8a2d127a069c4288917004627044b4801b039649e43b288331082287403e8b44834f072c4b485db0fb5008e0e5833f004506863b286228047008c4b4412189aa072a081c1cb097e2802011c1cb004600a60508b4480470ff4011893d06fe0e0c30c8a2302f6214411581cb0036245c0d0807d034e12fc3d58a2d10361d94a099393110e2102011c1cb0d82505c00d802300520df409083b1097e46f442c9213132a040c31089068243028409043b18396175c25f84b915521cfc371850d142220dc00d81cb0d9e0dfc90f91570e7248b2090c1cb0bae0a2a016c6b9083d006e09081cb005a008c014801b09860ec21fec4c303950fbe3b385d70df104864b4812103432d140e541218242072c4288331097e2174050896b123a258c4bd817b0eca06844bf85d5097219944b989850c0613fc1cb41a18eca08ac03e840d0a72221444187ab116206841e387650456072c1be8383097225cc4c284ff27061c0ca3294c50c92491a1c0c74527850bc625781ca824304840e58b4512d104860e58195065e4cfc1e3812105e21b042b48851039612fc25c822b24f226543b38aa90cca1be439f86030d2a1b8c50888b707f90bc609083c7032a4cfc0e5832f05e223ec2af89d317460fba178c33110a104864288121032a4cfc1e381cb065e0dfc1c0855f0d8238fc12982f1080a100c10987371dde0332178c1cb097e12e41788913121a4d9c47842f1832a4cfc03e81cb097e12e4500822b0eca190450a855713260bc442084e08c830394207939f1e85157e99f80230abe09dc1414121832a4cfc1e3807d039612fc367837d1066274c5d183310ad226f44e089b311f6103c3ce812122861ce48e8456984be38fa2abd38310c11386426940b11b913562eb87da895b1b0419541cb8396272a205c6ff0dfa22421cbd4c527424daa0e5c1cb129d0bc6382889d132508463818233072d080e20f81f105e1072e2b4855703961aac506802d06fa006c1c1821104061454508870313fa27d43ef8ad50c8205cc25689f88407080c3818a108423284428289f4840720fc1bf8381070619dc10186ad0e7a1d1427784e7041e13c4108840b09aa138450681cb142227d44f78a090ea61a6429088691df519de1c083830e6614ec2734203907e0d6c50681cb06fe0e041c1820328be13bc278873f042219dc50889f513de1d4c34c8521164a1c7c14688b1278626443128853114618643cf44e18546199a108c1c70396283401680230052006c50889f5120e1d4c34c822307a613041d8420386fe0e0c10684a50422149410184f109c21d3c30b8853941a072c50889f513f21d4c34c851f1fb1080e101853f107f072c37186fb0fbf072c5068a0113ea089c1cb8a108c430dfc1c0840f0c41107e20f8e6a8fb70df41bf88528f3f1ac44d847058c3618944cd46e387020e0c28b84e68dbf4a6c3ec46978aea1c142cc939a8cef0dfc1c088a68c9b0cdc6dd4621880a27ba1f7c2cd13810e8e14682d71d31072e25d81ca86e7094c33d41cb839612d4500425b866e07aa0f2c76b0ccd072e44f8a11039621446c983371419072e01680230052006c1d88a0d045a28443ab852b0a360dfc1c0838303961e9c3d58867110a295c9ca84f1107e20dca2f84e7082a251c106873d12a2534c25283ef296e254a0e5ca1107460dfc1c181cb0c320794116875706fa0dfc1c1883f12a605eca4681a300fa055424484f1272a221446394af0dc5079619b885083970794116875706fa0e0c12d848909e24e5444288c703961f7c4d8425b82aa068c0bc8944839708b43ab851b06e60df41c188010396096c4d881790d622a0c6ff949703461b7c12181370ae6166c02d8155006a)) (q (ReplayFast.packedGroup 6 0x296c5558ae90c462bc2483c4610cea1a5a482ccad066a2d22427c5ad109d240612980310d160c8c3f1856c91ff12a424e850f834e143a00fc01f10d123f639e87330df123ee24c936e91f32b2c5608699159923ce0c9821c91e316640de48ef8aee0f2e1e58b208f4b10641a441bf84f24f720dec5750f4906be0de81af113906c60d881bf043923b66858ca5066a2cf2475c8df065523a615684ea91c3082410c812c91bf1cd43a2866691bb1cfc349884091b35404180449799a22ccc24b437b86ee0dec8ef48b9835613b245bc331066e32ea426c18902a51efe10394088e4305a40b686e28d3f08d407a821c83ab141442640758b06381a038c57311cd018603a80710439003e2bf803f0cea0ddc09b8461257a1ae444588251056088499381d5026222bc3c982e10d3e05e438187530e4224bc458800f00c21efa445c46111164c541bf47238e4622dc892845b221d22de227845122291c8e3919126914f11cc067410182024d1a42ec33b10b901ce1f183e10bfa13aa000c00100e5107e000841e8fc700043f1489f8002387a068c00101a122760008fe68d130004344468380021a0a449c001173d1a2e000868a90970004425414b8002052a034c00100d122460009334910f000495c4141800205023a7c0010e9d0876000821c909b1d4c759452d8ae614b209ac13503aa059a265c3370995211e01f932684fb01b413e93d68fd334fc565840f1ac51bf696392c0871353f41c4459f8b3e223a36fc03728511af60888de689e700dca5a400189e6510400046bb881e301a35cc57f1fb51ab613d8b86827f0c1409f46a5807a2e5a33fc6f71b71189625c84bb0691170e02094288a4b10446b844f599fa13d46824523984213d460c40118cfe004227bcfd116a113ce291852509c711cc6b28d5909fa2eda239c473177a13d45da447389ee140c6af4417882e14043f44417976a13cc5d843cb989622821dfc6bd0d761d1443094c6861703dc9ec840885b308ac54c428f945e20dc0a886670b862182123c6b91cd5058635286a10ad901de55485d71dae20da015c6df29f1009e0ce84e2804311cc2694019941e00640a7816112090066482896700ee091c31685d90cd23bf43b5832f00560084013801913fe0f2c6c9894c848f053c0718249005600840138245003223ac502861d0eaa25341e589c904464f3c38181c7082e0a3c40f881710421e6c978880911ba52ac123851f00061bf44fb884d0462162416c89ae848f1c0c0a7835f04920914a698201048e0efa183c22f1639091e183873080ef01dc1238a0480ef25345078967120a01dc001814f005600840138245003227b431283cb058e1d642ec854f102e27240e394d31c7e0c2c4d743bf8d5a3edc4d7424780ee241420889ec80ef241403b814f02c30b1c0158021004e00641e5407792ce009c2b383e316ce01dc1248245048e431c8c891a92372450c8f480a9007a092c1bc85ed0f924a2c0b091c31dfa0c141df81df23b9058613f82f905f647d487c91f90aee058203bc249048a091c14082f9218e46448d491b9228641fc8f4905521f2016c0548379026e1502039c07700e51fae07f802e8ac315dc01b805d0232211c740442b827210aa03dc5610b4e169403d802e8b7f1fac466434d8ebe0d3419986b1117116f63a287370df111be23793308a8308f454d44718d0a11c499744258b7e15042de41f1a51610943b782a71d9100b60f8802c8d6b028c5a2401b80361ad23b4c01b0ed121e600d94608ab3006c2ac443b803610ea1cac01b072907ee00d81fa8357006c0d5411b8036046a156c01b0559054600d815090d3006c581486780362d1a430c01b1749120e00d84828323006c0c8485d803644a242cc01b1ee10ba600d82e887cf006c1f3478380361e0a429c01b29591de600d877890a3006ca4d484b80364b62420c01b264920fe00d93fa906f006c9ae4833803649ca3efc01b2509060e00d81828fb7006c943408d80360232017c01b005d15b600d856c8127206c40b88011012024a3eac2bb05491e7e0208675172d151609b86750a8910063b384008d6f0924122833f0d6d1e761248245067a4d6a3bac22b14251d8639f8668872f1d641cb4623844e188a39cc75915ed093e2bd824e871f08cc1c7455f8ad6157a167c583059d1c462bb8710815f08cc05741138a46044a02fc18900bd1c6e3b28a908e0b000c7a646ff80063e3a37ec0031d891b8e00d82a7029e4db2361c35d15a519de7c992308c471d5c4e2462191fe03122e6c221195d16ee19b8d8682fb1a140be455f8d8a1dd22abc22119110d4e19888de869b1d7c720430fa75a3702186c53f040a0cb2185c81725e2207c1af80e3045e2374183c30f040108c601b8aa283930eec062414f931e0c2c0a787250abe072420786211229053e185898f029e0914123872529960af43a280dd1efe240447e88f9123223bc381823306ba146c0e3854d0a0622040f488090f020c1c1a9414f846225944c7823129961d147bf89a9131e0c2c1188247048a4b444ed8761061a053a1a5c59b0b761f54729414f848a0a0477e80a300fa24ac0a785db13c10c36122832f068a0d1c49589e1029e295c03e8885050a231c7c54231861608c44c7830d0c4225f412294cb0e8a3dfc4df8895065e0cc414080a3127507260e48245048e) (ReplayFast.packedGroup 6 0x4922002c005143e135c448862d0d16199446f807b01de167452280790b4a2a6413e414d97f62dcc29c8c1081df0cac102830a80f70c5c18c8530800b287c124868b04fa036406b88910fbe2a5c46f832b05c620fc1358a91029a214c03d82e50b9620dc33387510c7a0b94124856d0bbe268c1fb80c90dfe0f0417982f501de001428089ff101e182445588ad105a1f4c1c39105243614448a9400590f62e740028cd481df33fc6b28c77176e34ec674836d01de071c4ac414d81ae092406c87df06c205344754a9784fa0924448831715222a5c171883f0776414a54cc5cb05d12a5e44883170636035c12480d9024a048c4b089f695231a2c332427d85da1a2c12488911e1a04ac46f8665065609f403693bd052e025c428468b85461a2a530c65d0cbe169c4d5414d84920494091806d029a0872345ceab0c2622441248611122a29843458a8d13c21a1c00d468b8c260924308891506c2197432f868b1e1a21842d3832a8d5311841c394450d512a3650f89bc9507302c61b833716292a0653e85091a0a2e743118cd48a1321ec284948694fb354467f8e9b16a5151e8aa8f0f242514262848da3103e05ec4448d571aaa151c5d94a6191220c6418b86130492184448a8530943f287c9f347c799fe2edc67487c71ac511be277846f117105360a6883e912322442ec88910a563bca448c89113b1296e0a6821c948b0a649de48f391e62c4a51ece33285a4b02448c5d5112128a660d8895180927863b386f882c7016c2cd8162912322444ecc9e3100d224633286030ece14ac4488668928727645124891928627f2295c52b13c222442ec80a1050927862958a3d0dee13041a4452b94524f9451e86f7069214ac19784bb18162dec4f08d650a0a04824f0c9e117e630e47fd8c36947b1994514c2a3145128c65a98a2b19fd28a69f38a289367481c8a691971366476a514ca290256070c25f834894533aac5144a2f844a01ba514d3e7145128b65b48b4316721c0c0374a2b9aca2edc0f98d4680df1d640374a29869212e42958a27865e289667f8b7b162a30a40f98c38919f1c0c4674a23999e0b646d74a218eb24b6c46a4a1b83561a4a295c52b1436287e15193e4943b285443d4a1b943604aa27fc4ff1a09286e050852b8a562866197880692a3492c4a892450e4528562958a14942f39cc2894a1580b2140627f85011779284e5868d9315e928466828b3b173a33e43ab9386941f3c445434a0d8baa1992504c253006201b47ea8060912308e4321876b096a12ac4b0889104f209ec9f28fb1025650f408a489184a600c474493d70e662242500c2e310a516ae2d5823500c21a7c139484d81860f82096cf0d025a0cb4078824905c600ba41cc46508f62132116c22d1071233e0e388ce93ff48647879158871300f41c449fd8c5218ac0b085bc93f700c444845458a8a27724fcc2ad09d1031e10680c70fbd148e2918c1a93ef0d843ef802f043a053419649f5855a0fb24f8c0251cd127be3a986af01de2b9a4f6c75727492786614887b1811276e3b385d10036162c37c49d9962a302c1988bf291e730241988bf080d301a447944fb99f2179c6a34417882e35646a384fb176d275e5ba85011829274e61f8b1b182230bc61889cd866e0e724e5c0f70765272602190a689db13b42778465265d27160bd8774938330846028c1f161e305c3a98e9a8c9b05ec32649bf8c5e24924dec9a3100d26ee2bb815e9373156c1d949b3808a181a0c1c7df03060d224d8cb11184e0cdc60349af8482179448346018aa215743554027806a009a2f6c3490c0214c209ec5ed01660fac58c813c9193232400749ab86c215b448a868b1e2d0ad66028c1b18260ad45f049a98b461b324b9c23512e64d7a12ec5ed04b926962ba857123b1266e02190e881d304dc07449938652264c39a8745250126662be8998932b338c45b86e5167522de45b8cb4932724541944991922a4fd24c7c17929c2525a307c2130c1e0b0a4c6d46f2545260e23094cc92f3082410a81c492ef25dc1404807900e301209dc13b0a25258604793ee928725844c189790c46250a4c5cc010e0630e24c2c0f301e225cc3df497f8d160c024bdc57f0b06203c8c449778b4e224a4b9c16d10b125ae0ce8aa685770aec140496985da0be40a9496388760a4c0a5495f82d600ba300c73d0c010fbe1a383ee8c03180448a4193803a064a3b0c689265d1cce399876092bb1b1c60e495b922a1d3a00fc01d003d14c6298832a92af18bc153814f06c61d9c433874e8d771aec53349559842306c5ba92c317f9254e85a8f0f21b5117622e872292a31c8c230924a929f0be4145494d868a1c8200fc013003d14ce17f8532920b2414699494794aa2acc56e8d9315c525162078cf692832b2c51f8aaf06a62a3a49ecab7151a2aec7108a3c92770b6454b49398ed619a249bc47310f524ce254830f079100160e38004925f06ac7b4492b82964cba45bc8b71f11247629e823a9233246422e845f2435246690b8461245d245e22d9108922b1b24362856c922706ac488c2ad09d9127e24f936e8bfb17f43a7490f82c20c02363c8e31df21b1a0c9c0250325236621d88d8921b054c37148bb841e084c37188bb25f917be2f78e208e43081c10987210389242e1048219025d164e36c85730b25128625083c89213))) (q (q (ReplayFast.packedGroup 6 0x14e400d801f058a12fc37b832f0d8e203a321c03f1391151601e8041215110c65638d3b08223582162c539003e0cbc00d86f705890e1e0968f0f071a453480e9138858b12fc1e18779049e2144323880e856b191c127d14b012f3be48ec401f8786007c00d8357003e0be417682fb065e14e400d834906060b141e383bd0ef2025c146824f1ede03c4431833905690b161a48303003e0be417682fb0a72006c185824f9c7621e42ef829100d61de41ba8ef9077a453489c90e9227e090c4834097915a21e403583751df244c489c914b21d226bc89f401f8786025c00f80f5065e14e400d8339101e0f1c36340978786007c1a48303012e023c28082f905da0bec29c892d086221e4017813300d63be41c3914d08c243a2035c92d23b644f48db854521ed007e47582ed069201ac025801e80d7190c18580a510d21d14035401f877a51e438282f905da0bec29c82a510a2007c25a866b182a0b143058ef90ea242b489f824f2281007e17c83bd28f201f400f46e79812225461445af952a2484090871b0b5d17ee8e590f508c246f229cc539003617ec1e386ed12b223844d986e70b7a16dc1ab4533828a14ca4d9c5390bf6006c37689591e1a0f1c14f82c1019a0bd42de93c306ad256600d877d0ddb14e44d9801b12b22384373c6e70dda1f8c4db49b392b20ef41e385fb0a7216f406283c3097e006c4ef8850802315d40084959878614e425f801b0eea21424abc5010fcd249e6a38ac1082635222fdc5fb11d6025c493487b90f6407a493c539067e006c4938357053e4e12493c29f058123ae00d877c908f02ac1c445fb878e17ea352c6a5215a4534423913c8d4b3be486186a523b5149620985248bf717ec29c48cf8cde533a2fdc6cf0c060f0c17d82ed05f20ef42fd48ada29a22ae77c91da91232df461e8c350c46300a445c841058521e641990c3007643da419cef9106521468a18ef923a120ce01f90ac8eeb3074534841318351c9e39386148e4b0cdc61d45398a721c9400d877487e3057428283f08eeb1dd41ab480f977234046b08d931ad10e1e77c8387229a36a489c4539853e203c39283c3077a26f417485390671203e392801b1d3e4f743bac0f5067226f2392c7750786006c4d187248eeb006c3be877485d30ba477c91cd239e46348e8813d234d1dd61e18643003601f44de84b509560be43ba479f8b1213123bcd1d71df245223bac2fb0a324cbc325876999f2352c5a6864d1a851d4677c8ea5229a42b48749139001e44fa00fc32f05f6007c25481210a2e2b62392c77d149d1bfe19b8b108583535c03694d501ea0b0234fcb730c462fea345d1d71e1e452228cc5630a31190e00b933c8b5f4e1c5098b1a861f16742d7830e8a5f14bc9488ee28bf717ec8568ea9227a3a9489c913f21d223248a645fb9df247348eb90c30b3217ea013c459004d190619b8e9a8c5314043b446098086222a09ac03b0269170ea6588788ab3154c2ac41918d9606422d2c5010ef1159628088328a7317d43284227844e4c0a295c3630d3d1406392801889af136c236855307ca00942aa844889a3027404880a1003200ba24ac25313f51246072849087a708841e9445d9dfe214220cc4692a390c5e87a91bd2276370c8e5425d955e251467f417589a2306a00dca410546006a053c59b0b85006e053801b097212fc03e832f144e287450840a7800a006c1e385d106921ccc1e1832f1482184c03e80190c7a0bec4de876b022612d449c81510f6e26fc20c89b302ea01243ba8b4d16b21a645ab40499a06341434c8cf8803f007c4e38d6b0eae358a00fc3f714fa142467b8641155d006e1e18005078e174452086130032007c4f086a10035007e00f8005077a290405389a30f6e0a7c02440a7948200141858e69078e18b449c89bc803f2904317801f053e0afa00fc62f078e19a43a88a410c221ccc30989570ba2044c301807d003e268c5404049a27643048de91bf238646948e080a904b9007e18b93af04260014317801f014a012400b83c70cd2290430883bd0c26174425484a5014e117499c855d1cb1117641e826d1d990c5e14f8a408617005499542c5a27a473c8ec82c521850ba689f9141225a450c09e913083cb475486e8117247902260448c08825b476c8db913d0f3e43da044ca6b058e2f8a002c005047212ac25a8961011224e4332862d0aca04b4544812a825b022433282a3000a028403e84c1095612fc09688d7138104b600280891272190c11c862b01423a2404b85d112c204b2044c0050472258425a84c1097e190ca5f85d90b82172c04483c71d1204bc0958fd51e2203c43f993ff03ca2ac417486291fee13bc2958ecd124e547418042e9800a079446f862905d20cb2077c06b13ed001644880ef0d82001450f830b062e125422e812b1e220cb425c859d1511117618583170546224407786c10ece001450f86691e1a26fc19643178cca0c2e2ea80ef951a08d4448818701de001450f82a3053a199446f93bd065a28249eb407b9a5a34ac3a9807a84fb34142818b9c81df04ac54680ef0c261844448800504fa09140e1935a84fb070c4c840ef951a224479880052972070c9fa408b95fe28b203dc3f7168634746358d2b19b634245d38d2d0d5e05ec1af88ce800b00143458a0c800b2244002824905c6022a03cc45308ba) (ReplayFast.packedGroup 6 0x5a6140814d0b660a840b4816d0b6a0ac4308865f0b0a19740028019098217044d589d8854305342d989790562197c32e80050032170425d82a110c10ac6140814d000a237c9f0830685431fb44bf414d829a12fc2d782890541009e36c8573004d0a864d185af0c6a20dc2d780050c7a0a2415092d10f6e0ac2426cc05183e2c3c25584b5182e0e7460a48378cca16be2ec85d5134616ba419c69914d516be00285af02ee29a23f6c65d084d16be15185d50b5d1d3e85c8ef921bd0c1e5348c1f180a0c1c5f746f1873a355a2e5c0050f6d16be0a6876b000a006414085af11ae172c46f86f10ccd16be0a6876b259616bc00284ab0f6e060e0c18c148d1f043c84a45ed95962abc19b8a3e8b5f12d40a6c14d0b5e17a63b38005003227f433445af8baa05363a7814d0512268a0a6c74f000a00642ec88d7029a17042e5865d0cbe184443089ab122a14e4347898c829b1d3c00288d715060eec46f832b064e084c16b92a3268e0bcc17a843b0b5e1b1c2f4814d0bd91f9e77c90ac8f2f3be48a1474f8e9e1e5c31ac2890c690ac68de918b238e44ec1b582b08c4729b45268a730c4629923cbc2a30e9e19923b9ca6714da1e5c539474f8b6600142ec874f02ee2abc51f8acb015e16ec58e86af151e29fc561474f853a4b4400287b7149d1d263b98a668e1b2464882891722150d061a08b8f15f60cd45d54635800a18f4386863514d11c6e60d8c2116ea188c5fe40c78426031a31ac7490e360444846863520e91c6e82d90d100721c6c85d4749a122044486a471d817e087238dc59b21aa06f4868470da44a484c8cc863521a51bfe23d85168df333fc3f68d628de30c9c172883683b70e2c0ed81bc8d930b1c1998bda8d77227406d45fd8bda28d22f4c5ed066e17a2213c683084d17b658682c7161117a660782c717d116d631785c28b5f10ec35d840f0dfe309a2c8cb55147e10445a5456b8bd229c22a1c99f20d5117620480ff27ad05de9908177238510ee51a8a71066e299a0e9c5a70a85018600e81d300c105060a08ee4873320bc0058e0e870f05c44af438180c24f5a160c3e708050ad638e8371088236aa0f0c0311df23b0c7518eb5027a3af20c1cc05161e305c1ce8c1e82ff14ec3a4851482fb46cc91d919d027a48da0a2caaf082233da096c7e30045023e77c808e824b48f477c91728247350c5a689c519f103462a289dc814b1db43f1408fa48648e48d88081221901b643491c680230f1c008401f825a0e1c787899a80370ab427740118df20044047806d003e12fc25c801b000a255c41f8123024a029406883f7000a03244a1871b142a4e5414e88830fea1ecc54a89eb1d0e26b2052c32f0036001403e829d0fea16ba008c3c300361be40918125003e1b3c02380a50972004437c801b01ae011c047801f014a0ce425c84bf0246049406484af077a0a4c0a2817d0a2e250c4eb91c5156a23ca0a2c0050b7a0b1436340a585f20cbc37c801b003e12fc04784b9095e1bc406b8123024a032414980a5107e258c3258120802305cc0a285a902823d3c01880071eb63ce40088f3a814b15ac4b7892b0c9501b600f801b008e01b40528123024a091441f818301a205fa0c1c01b008e01b4052833f02ff0a74160401f8786007a0a4c361029251a20a5c48b02fd03be78790f6803f006c064807d0df2001404781250246007c077814b0306035c46b82b5152a27ac4ab883f087605ac0a08f91135a001c7c68f99089e078432981c71805060e091812506c6212c2fe414b81de007c00d86f902460494047800506c2050441f85010fce0ad2077c2f9003f1be4002801f01de0d5c00d829d0bf903be077801b0df2007c0478005008e052c06b845d12ae1b2441f93dd00bd052e07786f9011e006c02380d708ba0a741c040ef86921be400d812306c20494002801f12ae011c06b8183043a0ef4047883f073218844268149029620cc14e82fb0b2216d4431870d01de1d142f6470d909e4f74492870d0e9d218e3b684b50a7601e44d645b58b6a4f0c42788dc90670a8c00d46ed8fb60ef425241498292296a00fc6f9003e0ad600d800505461bb200fc34906c21be400d8123024a023c002807d05f60bb415186c7003e20fc0a5886310660ad43bc401f848a162400f48698c8e4722431c3bd0c3120ce6b38d0116aa19346a9401f930225f448f8975003e25923a8c64723ad1d260d5874e8ddb293c4288779049e191c37647239e1e450a37cc01b008e2d04052407992a21c8c22f80788a4f1d2439d86f8899b13342b185268bfb0b043fa44c98aea13222fcc5f90bf910c63a8843089b72b6426d864a901f44bc77c919a8f4b490c77c91788ea34bd4564840f1a791c966098c1d082229a2363d1d1228647e46e190f8817b10142019479040e084c05e4641947e2d542098b52870f24b41c345b58f4a222a2a2c0450a8914e61b0895a803f1d8c320401b803e0f0c1e385390036257219cc6c108b9007e1de83c3078e007c3678539067113262cc803f25e50ce63bc870b0ea20ce441990c3007a44f219cc6c7071620bc41387d3113613242da8599227d007e4d1801f078e1c9429c8db710c6006c1ab80f50672203a431c8eb0e4b007c29c89a30e491d463bc82b510a11c961e18a768ddb2c5c3928c0c8d8f44f470991cc858b03144ef401f8786)) (q (ReplayFast.packedGroup 6 0x26dc28c8115014200642b2801104f2024404e800f13ea13bc085829f0e2e0ffc1f4801104f213bc060809d0e9a028403e891d043a048c22684a908f611944a888c910f20dec12080a907ba004413c891b067601a40998067271e1dda1eed13f1e1e4732091c91d07fe006419782f907ba12ac3a5864b02450f76262850d07ba1f6a277d45b09c1003e1518115002209e42048565001e12d4277810b0182101417480fb20dd13be39f86b309a1003e08a801104f210242b2800f02fb030414f82e8801f04540088279081217c44db80a10aca180c153829f05f20ba4278833b05da1454263800f011f352c5a68cf905b232c2007c08f0006003c0be84ef022e23e2007cef9134e14bc75d90b3229e45bc8b4800f21d9023e3d2808f276643ba204c1150e4610222d1c4f71df2250a204c2f9022a070c0088279053e0afc04e8091014200642b2807d065e0cec17d891f096a12a42d184310806102407d85f513ea084c3f583e5086e25a248fc2bf123e25f425582e91302262e56c8122930314544bfc4db024525f628b8ad90b69254e3f584088b47070c050807d065e168c0a5491f948e082c56f86990ea6291c3c4821f15161ac40bc8de08cd703bc78789a12289134604e84d1052e257a270c66b09c1246620b81248e47070c1a3801083f71fac0fd84048297070c008827923a246448ee91430e4646bc22687c90296131238bc0192a2e07ea307c1c30021028605085c3813e00422d1ca470f122bbca448c468acb0ef408a43af875e33fa077c0ef21d10bbe290949484631a7c142420b8416292208ad3ff0229078609b8230823734342088d30822b045408d86f7004612d42c28e9f0a3253bc64e82cb0bee51b417c801907760b04255827b057e17cc19d89a903c205fc221807915be0ba20f0c1e1000d08b6103853e82370a8c095811502360eec2c282fb05f2006428c94ef0582247a05ecf6f0179046e08d81150dee161425d822d26464d4c77a8a6f0692168c177422d823612a425d811507761bdc197827b003216142d980230a3253bc2ac82c1086208b208dc1150dee0b2c1a2811a865b01e456f411b822a0eec37b8585098a046c13d829f065e0cec17c80530aca2bbc5238789043e2b7c38b82d91231046e00c858505224c8c77a8a6f0692046c177c60f065a0bbc17180530b85079e08881e720d508b65778a47188e08b43c441e79e1e254c0f34873a512457443991789127224c14249798a424dda2b2c5650316257e37182bc92bb25e487e491ba25a3c3c8c648c9a34e3c3c89843ada3e64384087909a822b0eb4260811481d3254449682ed119243dc89e80e9236d232617c82ed115a3be48568ea51d5244e487488c9227d04561d68e9f12be0a7c1d68115050a0cbc176891b14de257248dc2bd057e084c3a284bf123525e6833810f2155045608a89208e2b1c5452949759a9633e45a683531961045614f93ad075a12ac08a49719a0607cc5dd496f86a6334c1668a9c92db36c469982cd15e525965708d17059a36524b1c2cd19f1257e11c8961079212ac4e5812e92bb12fc4264953822241e24a1d1d323b611448ea466b8cd64b52499c0390086417a1d6c29f0759182e3059072917728dc4a9888a8e83329c54982cd19811a7e4a1859c875b0a8c1d6460ba2da0b6c8bf452594462da21d6c12b0759136626c861d17bd1286301871a875f31dc1648d60875b0bec49980190c060cbc17682f900a6182c34f8345050a0d1c19d823b04a6131401883c9094212641d383af075a3ba428b80791176149410e82ad0e811a7e301869e8c170cbc363860b068a0d1c26283c90932192c29240ff880a100c07f89888c1723cc30587731122104c61c8b7b1816262c0e5941c92b72bbc3c48a471c42087a34fc77311220b34169869f1815256624c844692af3be48e644ff912a13fa4a9c10f12a5250e19d8ee881170fdc04549339d3e24cc25d84b91242250a4a8d0ad1e1e430a4a1c28513792486490833b124b3ba41e449218b3a0f2248fc4310d8d24661058abc921b0af410782131219245e5ae8a4b1692141c5b647418fda241c3a08d131b1e0b3456e47418e822d32483cd6f15b634442838d8c91e730bc6148c2b14d630245e28b7691d71b8c95048dda28e3be48ea40bf817e39a2445d0711e1e424a3f5c0fb0fd521a691e8f0f22e51c565648aaf0e2a29ea221c443265e27c4713402d99da35546ae802d197505a674f94ef02d1218e91f925f08aa49a23aecbc7174229542838bbe8a4b13144a3875d074e149241bc2cf0b0215dc92747ed9a32365c6ba850715c50e765d68bd9160e0e745e646f18a0a35ac68286f116b11ea669c8d5b08222b1227bc7a909ee1fb2411cb750a0a30823f6cb8b22cd1ea68c18b8522c11e7e3cf83488b6b16d46a3463580261ea22dacd4919f20e3c56045af882e10c409244f788b6113c8be420397362f5c5e88bcb04062e4a277d0d9217a435c85f813d21b50fb62fa83ec860f2cec27b934c8543001431e8b7712e229ac4b68c29185e508c5ff4169835613ba0a6c14d098605a20b6c9d7183505a60a684c102d20a240a6800500320c1c15086110c2605b44f142a1860e05a414482a102990c1e0b48289100d0ac650a88231ac90a86a5c82a083bf46340ef91cc846f08dc57242a1a7c2278a0b6c91527c1) (q (ReplayFast.packedGroup 6 0x29c42b586b104661d1a1d5c5170c460eac02c816905410eae41184d8818713ac47484e701860eac1f144d995b220d44ae846109b10e5e5528add15660e5c5714625942a28c230acaeb15e60e5c55644739d060b1c12e413b8a2604ec50d43ad875a05a623981688be3174439981130be1042e2c2812d02160d8c5378f4a8bef184c30885d510ce2782186c349061a1e7a2f8c3c90b3a0532005c78b001602122dacd7315c210446ca431f8032042c18f89188b63265422043b7a4aa426c8b983b724c515965a0871686730cfc19c45598a021562284c019000a2812272c7650a1111be3ab84e483e308fc0f841ab835611ba2b0c20d11fd124630d84908a7715fc35441638c92058a297c9db0cc91436124890089ff0ddc34b4033a446426c933926324aa43848b980330db2160499644f98b0a13de2e4856c818f245406344838b920ef424144f5924a0a12277cab30b76290a1bcc2e506f113b686d8ef921691386235895889b31a3c86e4443877a110a241c2790b6111ce08c811720b9110e1dd828a8883455477c9212866b30dc5f98335162910f664c8aae88670fb40c983a08813434478790ae87db0fb438e83a0880f097c53f43ff8aba1b1478b40c7818e120a1f9d23f22ea218c78743e5a2b63be490d43a98b420a0a1cec69916010de648a856d07ce172413383a90b610b3e1679447166a512439e87450bee174c29c432b87820f0c145431f9d3e53bc4894187830e0bae48a8482859f511c12f829705020cac04e87de857f441c91491551b86484a143ca5d0d32297a13aca8b04462c12116c403080a1cdc1164145828a34020f0c4111a7d06965668d05059a35a20c5c2cf08be114488c41158c46289427f83ac816700b4391833f068e0454007858d03161bd437581a5002e0fcc30a85190bee1f8c17580311e26378c7a28e631d4e3ce41bc80b303c1062e016833f068e0064007858d031629ba0d2c6252719062e30a8e9f0a3215645c6862882ff00940a9843707c903fe10789f5080900b600783c100590296203859d01fd01868649201228e420c35e91e08097094c018855d031624bc0308276805b012c25d802c8097003c2c686150bee0fcc025834906c20044016844d022a05fc5378477076a119c25a810b014a43e483f91a923d247c48f9831f063600d434880b3050e46e20bfc58d0c2a17dc64e8361057e0c7c25a80a48097012c091800e81a710c47a5404b805a12d41298031001e1634025831f014b029430a404b805a003c02581150546094c226801908ee119c0bf843112b647d487c90c7228647cc8f8857703ba034a0bfcee90b1a14641f982c08097003c025825f0245012e007804b02470f0c142404b809612d4016404b84c2098c007802d07260d8c007858d0a32185464e876d0c521e0c3f1820f04261b342198968805b012c19e804b005a003c2c6938d00260064301832f0c2a3a7c13a8559182a29bc41183b5098222443a48c1b0216191426c404b805a003c2c6938d002e004c08a832f06923a7c28c82ed009629bc1398589182a4cbc41181cf109a145a025c02d001e50f42c681150c2a17dc17685f30a323a7c64e83f306920d849c6804b002e004c00c8603065e156431493ad109e083c3f1876d076a05fc25584ed08861df409181a518290b4e1698c3c86f70b3c92e8459223500b61a2802c8697496c8b991b524ce020488d4169a1060444864402d801e16349c6804b050a094c0098115065e0cec30a8e9f0a3217dc13b8629275a083c176802d0a323a7c1f980310b1a4e340258017287a006430183b502d222e42248123021612ac4ba81a5834a073c27c87a8839f47ec87e8459240506961ce89170de2057487e402d9d3e163428c8629041e18542fb93ad07e600c49c6804b002e006430183b502d222e4224802d120e1fb43ae870109fa28bc67c402d8c06052c0d2810b0956073c18386990059073e28281cf12810c1e85192592306158493841a5859e1a645ab81a504060574228911a859f4484930845324cd05a630a85f3193a285c29d851509561d840b4420799e2337c67a85071559080e52e8bab17aa141c5e1414b92da245c545896f175a052c65641cf840606fe1668b9c829705744c741238246052a0d2d09922e2494c1db925e82fb340c6b385071a7d052e83f914323ba47cc8dc91e9218e47c401b805d0f89048e8fc91f308a247c208acc49001f0454007827f0c1d042e00c851929de0b0421840e9906e0b3c8b3857322c502a68b58ef92465003e08a81c3022a1c8c08a832f0812003c05480110be226dc03e80c101d212d425582f9131503a608a8011015210240608565001e3a7c0df809d012217c44db873f01420064301810b13ea048c38b84a9089a02840a59361088201f419788dd14fa03a40aa846b09d60c1c0d284f482470cbc2da82f915b1042e08a817d002102a608a81c3081218e4153800f193a15bc2f889b70a321cfc08a80a1065e004413c80a90d9e12fc25c84af0862110c2da880f09ee0d2c43140a9822a0284204800f002209e4268863909c201f419780a9089a12d425481cf086221a4239931f0f861d6c53e40a9822a1024007801104f2134431c87370e8a02a429f8207053e0af2054c115004a004404e80a1003210c426286ed087a2462007c1150e4604540e184090be2) (ReplayFast.packedGroup 6 0x1134016c01b0026000400c8547086228dc4348995059e2bbc3c48a4710be09f2011c253006212ec25a823b0952006c0008013053e0064180802d0bea3a7c011804b05164eb4048809d04ee27d417183210fd60872025c5f507be0f8c01181d100420a2a016c01b060212ec25484b5089a0004221832b0026180c00c802d0912540479b82cf082a10c415f8125146e1c5437c86bf059a09f2016c01b096a00042218465005a100c202873f041e285a016c01b097612d422680010656006c18082530062004c3b68001003210c415f8a370f4a26541678323148e04b436c83f28037004c17d802c802700042ec829f0032004c14580a3013a1744399801b0c5e4ebc35488eb041e084c43094c302d614ca00dc0010bb21ccc2e880130506094c145809d0146024403e86110c26180c00c801b271a012c49c876b02a2185c31685ff1fbe0b9454385330e0a064410283010a7e1a5434284f1149e17b43b48ad100a608bc0308d6b062633b2030c3370ebe1b545ac8efb166d014e6828cfb19ee33546818c630e0627ba025c01b00021764009828b013a184c9c685d10506094c05180910c22006422184c5032209dc7ef860100960b449a380fb11b1006e00085d90e66004c141825300620a2c04e80a301221844151829f00320cac22184b50476006c029862d268e20a407f895304260fb421b84ea80a7094c30886130032012c1758267018e083443092e307bd012e2d88995128211cc527401b80021764009828b014612d411d84a906561134399828304a6027404886110c260a8c00c84790fe61bfc23282ad0602006c0108379132a0afc2048317022e2502010c253006202fc2b580bf07c6009403440138002176430982a3053e006419d834505da0bec2e88733002618bc96893af275a044c07c826304a609e41078861027622e427183ad1281004e17d8001068a0cec17c832f0bb2184c14f8013127212ac25a862d0bfe18a4142807d07860ef4174897f1475004e00085d90e66174417d82ed068a0cec1978613003208ec009886102761a4c21c8021098a12640258285013a0f0c0448625024a13643f4825d128e294c51f8fc31599008600083450032004c43082fb0bb2174439982ed0d2610e4309813b06760cbc14f844d0952119c21a84f509c601f404e8279077a21a40448f2d04ba0ba42728473158d004e000834507ee17642e8833b05f20cbc31e82a30c0618ac24190550462004c26285170c4a122c03083ad0c16251c12587cd0fe20b5450e8615145a29647e18524802700042ec85d10c56120c142826904a600642ae828f0e7608c419d84f5068a08ec399832f0546180c22684a9072611dc23388e90866138c0c28829075a2b2c009825d126e24ec0454013804224f444a8cc9002500860378d050027225429240018026000414f801900420eec16586e90de612fc0854021878e0f042c286110b82197c32e814d03a6298428693af0426264a009c0210026130c0084021802600440ca8021000212ec26084b1078606e4a36851701d20c04223807900b2040c029401380f60084151860309761304009407b80420a8c301807b097212fc009c8f30c46145c009407b8c060a8c00089a302ee188c51a807b096a29aa044c62d12a50086010860309821c6a010c02105ea0004151801900221744399809b137a054449c81130d460ffc044409b8d4214ba010c001053e008404d82f302de134c0dc85c70791026e01084c100021844151829f0c060c0439980fd0136130400c84bb09620f0c28b8447018601e4271839703ca3c3c8c1914722e644d485b853b21e103f69a484bb0962188c28b8447075a13ac2714021803200042fb801101fa0bcc2e88733137a17c40a880210d2503f600080190bee0c0439985d1000200441518019137a12d40a8893902260b94044c27111ae1a5c0bb85fd00f60222029c66b23a9000600082a30986014a059c51702fe1aca029c4c10976070c28b832f067a08cc090801390460eb2000c00105f602ca000c0010baa12e425f87670cd218b415186030a2e05d4008832f022a0a82000c0010782014c00c80010b1a18441a4891505da03f49c6801302a61dac49c830d0c5e26220a9c0fd00a60cbc15180110c4a128207ec4b51379014e0298517127218bc19787b7109901ee5268a7303e6299a029c4770003003c00882a3053e180c00c82f905da0bec029807b000218bc9d788eb041e084c0a98169053e003c96893af01fa213c1a4826d10c21a3421f81130989000603d82fb05f2003c00882a30c0600040b4c4bf0755000603d82fb05da0be400786110c260044151860300320d241b089150002137429c865f0cba221c344870900f2022436388ad11f22ec46a28d4d09fa05a229cc01107561dac490830c89bb0a8c301801902a20eaa000c0190c26184448a83610a2e14543b581510aba1c2449788870d2614e41e484dd0b72247400041518ed6184c43085c102a112861d6877280f712d4250406f87ee27b4037807a8a8f10c42a384310d791b161da84048d7b488c909844f24411aa62e4826305051a5e00888d72276462c8e3907702ee26ea347cb3b16aa0b3451f411d84520472030c06123e519161e3814c8c5309e47ef8f2509e9171e2e3814c8ad70c8410e44d9824a11cc46e423394c629ac5368a6714e6))))) (q (q (q (ReplayFast.packedGroup 6 0x145aa8d011ad22ee47e18d668007000c04040a9847203dc097408191161fec4394071859201c203cccf91a920b24639407198f6311416c8b2280270bb40094055842e0b641cd8c44805f062c1bd4013850a00bc34f80810026145c23b83c880270a14017869f07920a14017869f0256035c1518fd506760cbc0078105016602a400980f1018a3f7c02a84670c4a01e4901908300e2451a078c32f001e0014216901f08ce28745154013850a3f5409582a301ae00bc05980a90d3e03241a3832f00260314a3986208027001480f8013114e138c3e340a98d3e094c1a3833b065e003c002810501820314216901f01e2004c2338625143a02a480785250c9e07cc6bf40f1800a407c007842d020a138c08d40b38d3e041405980c7a28641fc8fa8de723b902ce082869f018e138c1a3832f001e0304062862508ce004a040c2850d3e09147888fd5012a0cec11c80f1025e1544429896913ce0f22017c12b053a035c1518285048a3c447ea8095068e0cec19782a7260e098408a93c3275a00bc3198ff712d202cc14d84e30696048490190fd228e46ac04091ea82434c1c002901f001e10b42718253020a23ec08dc9370152358c3278676822f0b2463e410b82161a2a08ac73f10ad042e1ee854300ba239c1ea913c81fb03cc07b89b90ca103ee24e892a81e33f54449409f8b1252a41d9400f813e242c00740c3819200ce0038ef905cd003e6f9800f01f612c4260809f097608d4002810501860f047ea803301ae036414e943d271a15442a985550436277c2d592e72662069c4098417236a47cc84d926524c6058c8d0403389760ed41e0800f01f612c4260809f046a0654002812901e21efc243839f0aa615541f19331034e277c40984170065030e6f9800f01f612c426184c1013e08d400280fd01ae036414e82a312c2030c0f7885881fb003c04f8235000a049c0eb8984801f12ec007809f1faa06cc11a842301fa0ed41e0832f01f61304002810513be031c41186e681ff277c514400f836608d404f8fd5043a108c2958005001e03ec25884c309823aac14e80c305220e041dd865106ae0ba2061c09f032a001408283c90e160c3c4ef80c310a23be44718c1c81fb130425d851681f74f7c078809f1e2208d44b083451eda25ca07ccbb905922e0a074c9770515031e931909b24aa379c8b940c3a2ba424c481919a817f25ec92840a9a142460492b8de724dd0276a878fa08137485c1d8910881170c9419485ad1d11022600782a480f715fc5b24079a10a481447a914880ef26648a58571229101be58e8cc703d901a68ec8f0f22950186000866480a70dac89e857723ad012e12f945a80471a4495f401b8fce430a009c07309d1000e3d2812508b6117c88640018002004c1958001068e000a009c0010006176c009858b0036003c4db8c9d050617cc1298031083d00861fc8afa8037000400180190026162c03b40138002000c2ed829f00322d141a386b50972024404e82830bee23f42de84af097e110c28c85170476004c2a98021003621444938ad92662168a010c0191222100c2d7401b803227d400d9331036a23a41d0401b8602008422393ad0659004e28b831e8007006c0018013097651b200dc00100360cac011402d88a64852011c0010036110c001858b00260064a368069089a11a423c84b50059000e000801b0886004c00c804b0006028c03790188007014c14f804b275a008c000801b0656004c151860300c2293c456800300f217b40248bbb19da2d5c6b582750eb20fc203cc29f05460004009801b0656008c02593ad00a6110c0308a4f115a006436c877900df1614034c51929de0b02001c8ad125a000c464895100de322c6cc8bc919e6345c6ca86a506be187438193cf0eb2233a030cadf00d20f943a781170bd9014e14f804b275a008c00d80010656004c42887a500d22b7a025c00100360cac009860300a61304025806100f2293c456807b02fa17b203dc6d90d321b4c48b85bb02362af203cc0530982012c03084ab0036000419580130546006403c807b059e125c51c82cd082223b203dc003148e311c105878900d21abc3a983370e9e045c53c8ab914a22a7c30e85051df501e602984c100960184000801b0752094c19580130c0600641f28069059e052c34c8203040e2d5c28281c70e062a2c0ae81f306a2195469740618046000400d83a904a60cac00982a3053e180c3f685b50ea601844648951125a293c456806f8da61b6434584ef078e079a030c00100322b7c5a682cf0e821dfc16c86531a29012e02984ab0982008c00d80010656004c301801910a211043d2804b00d20b3c24b834114720b3448286990a0a081c68584911a41012e00d80130002006402540538002006c221832b00260a8c14f860300a6028c80c85b30862214422084ed01521e940308069129a4a8430b807912120a1c0e5806f1bf21414576406f850e072c484806f0d32195c5754079821e2b3c77c909280df242455e8aed06ca195a034c20b0d32291a030c88b1176017443940538046000400d832b002610c422085170df22854092404b92ca2b7c5a682cf04a9008e000801b075212ec25a844d0002006c221832b00260a7c00c802308f611ac0b882f302d6012c9d689530e8a1cfc31880c10d2628dc52788ad09f24d8436c868a8097) (ReplayFast.packedGroup 6 0x343a682190e7608241b1811b14de0004333402196de2a2c010400d80ce3d8400394e91d4e00f40198f5b0aee1b3c0068f3b0062094c1b08de3050a0d240ca84f2807b001c1e080311eb63a9c01e80a71cc5019e753803d1cc6010401880331eb6252c0188ea70b02003479d8067032a070c2798de280cf1b3c00380310066003479d825306c2019a01ecea7007a00cc0068f3b000e00c412983610376019e0918348807b00c40198f5b013a38bc367803c801b00347ad80338782001a006c00d1e720bd40068f3905e6398ca868f4f0062166c7b086d90ce61164296400d80660bfc006403380ce00c2006c031060a003401980678b263d82006ce63006216cc197800c806753a4003400d84a6085410483610512378c0e28b0a800f05bc061813302320d8c0338f6f051a00cc0038105053e0224324800d1c4605a46e9400d806619241b18f6f0062001c2ba8375007e28f475e91af07121e3c3e48009001a177c0f840899c9e3b64423900a80cf019c197812d001e0004152406780ce022478c406780620aa404480f11c6a3ab41de83d100ce3e1a044c089026700cc2d98df4825b00cc2d9803104a604b4078c0330b6600c41298363051205349778a6e806700cc078813305260324470836301660d8c14980c911c217643db413381e200cc73180071d4e370c7878f61089a3bc409940f1806603c40b7cea71df2001a08cc363016503c604e88e10062094c1b182f901e2168453740f18062094c17c8644806700cc17f904d00660bcc7bd8f5b0062094c1b0836305f20a0c7cc8527060a03c45fb816f17da2fe400786c9106500ce0038ed3235e1f240988e8f006600fc08c8dc3209904660188f5b1da6372c12983610d2a0bd417d8f7b05063e6409b830505ba096416f8b7117da2fe4157867903ba0d9c77d410f8db21f62076c7eb080902b6866811123ed01ee087811921c5015e2bc8675006a01ec95e88b50e261c3c41288270c121ae411081310f5e071c3c98675026e090c230804306ea03b41aa85e5111e015c10385950d85015e02b80ad0edd03b6358835d02f204dc121804306ea2034408880b1002231c10088a3092637fc07685950c7e1784159862684170f34a0f4207885e23346ff407b80f60dfa011c05d0045080e1bb859e83f7103452b41f38c3a0ada081c33f0959005e081839d05a5005626b846d271a005400b84cc8017010428894f500161f420f7c0050e4d061e3ce818683db027442540c1870a03020f3c51b08dd076e2b881da83cb4e4c15a41d9808e07ea0ebc4ab0ac1074e2eb834713f907463c386dc8397174c27b41c9877647320b1c0f50b490486007812082bf057c3b187591ad1057e68087551a09050e6808d67066632e209fd0f3027e3be488a413f878204fc1e19068827f440c09f8119224104fe895813f1bce43ca09fc3b5222d018e2bb86470286018a099ce6308ae3d3a069c47b036902ce3a18f0b0d7d027606480d305ce057c06480d304ae001c17f804d235e1f2409884c11e1e00c422685a902e60be404e81330166058c09f903281670114018845501663dd20afc6ff0192034c00382ff05ce057c7b08f5508b63c3a0afc0c901a60b9c12b800703920bfc018836106c601340af82f90396113422d844f02c63e8481983050b52003c10f41cb8192034c1738f0f000d057e14e803101a6001c8d787c90fba0114064825705fe410c7bb8f2905520a8c81e82f90bca3e5414a8305001a1f5a069c15f001e1304069415f82be034c0e582190412046a069c1c906c6072c537874d27e22f94069415f83961cec1048361078614fc9cb8485097e15bc9f8834911ae057c75641cb878200c4129812283931d3439d81c90106198a0e4c5d90062094c1b083c7078219fc0a6415f80620d84082800f02be235c6f441b981ea046a0dbc003051506be00789a2835b0a8c09241a7801e00142168191a03e0cdc10b403d807a252a0c5c2e507fd06162608afc82ff003c0db81ad0d7505f62c0803713b905c63ec8b21191a53e41fa8f2282d315f437e91ae82c745440b492110aee058c59f920a82c7058c8dd920f023205f20b1d15102e2058c0bec3c32115058e8a881692422379c0b141719df2482a0b4d1bb078e422c0b491510b060eec907920d02324a4a0b5c791258905a61e0920a82c70ed49064153835e0c2a0a8c2790c1d052e3f593d4827710f467f40af815e0dc2096c283002101960328b2682530c54129945a81330264371412784561abc19b8e54824b003c9f38121802204aa08dc00f002204ba08aceff064e1a1c2b640f186c2235a060c5450c8502ce18287d68107001400040819df2475a038ca8f147e0b64565406f80d201564c391d88047020c8f787d880270764681400385f204ac1a3801304f60414151829d0fea0f0405f800300aa0eec17480230c41015606081c880070a8c009827b053a0f0405f810500060eec17492f70047136c2a1891b0046057c89e4003802601c400783f71e223f541e0827b053a1fd41a3833b0b660cbc00281050776252400184f10a2e11342548465010225a480f883f10f601bc4524003801e00140828003085a015480f4071802609ec14e87f5068e0cec25a800f000a01e407880b30eaa01c468240f1801e001403c80b300e2012459d8b9d1946196468140b3801e)) (q (ReplayFast.packedGroup 6 0x694059807100f2004c1a283470d1e04245478acb155e096c1a9881704a6516c07c410981ba01e403883450d1e00841a380e10166047408b81091a01045e03c8071068a1a3c0bc835d068e057c0d2832f00260b3468186b119aa071c381897919ee4eb4a2d828d04a6082a07cca8f15422b2c5648abf0d620bba070c0dd00e20cec03c40dd80c2176403c40cda7da33a204cc223044a2cec0078aae812701e4009834304be1b04461941700e2023607a8501288e097c0a482970b6e023415d407181321a3c03c80130a02033455780710ad2097c2038a8505021564561807d072a193456540718166033455081c715922abc3b180990d1e045c0108a8f06620db440d80930f560b5c03881a301321a3c0aa815d06021a9c07c4071955e01e404c8070819b026434780cd1a02038408e833101b9038603c80130a0215a412f8407150a0a042ac8d5300fa0e543268d66819b01e400980cd04be017c2688280819b02cc1668cd5038e0264347811d01ba033445b87b901c1047665182cd1971033605981c706b60264347881101ba004c1988d01019a057c0d28703283e52ac1468309275a225c30d8cf681bb02cc06e8d011972047440f81eb1ad1047604c868f1a0202cc03c87b919d6071c070810985b2359a070c0990d1e12e40d285cd01f1037604c868f00f20b3465180dd00fa0a0414582530b662d146ee8d0281bb0264347817906ba0b344e880b301ba41b46f5810910061fe4070410980f20a0412980990d1e0b34a4b8b451a05038611487ad0402067c06f80e102b6055c2a040dd81321a3c0bc835d13a202cc114801301ba067c0ad815719aa071c08e828d052e18ec0848123101a204440081210401048ea0f8d048213042406f80e10a8242ba090c0130a421cbc0948cf6823b071c1148013275a051467b852101ca1e043ca88d3023a03240ee82a50c06057ca6281a481bb0264347817906ba02cc11480130f4e1eac3ff8809024205e41ae801319aa071c06687bd01ba4f4416187292805033600985210e56033467b41218c7233dc29080e50ff21ef208bc079002605e40bd8a8f080e2b0a059cbb9037e294a04cc079013202cc7a940ff99d22edca0f8d6481f335244b18ac08167028c03c4099801e02cc5648d01045e004c03c8ceb0132069407f8bb901f234f49d6828d283e202440b88d5097a050a07fc0b31a922ee40098079001e02cc67581a50e06057c5648d01045e026465c850501f234f49d6828d283e2e54406880910d6205c46988d50e3e050c22c82470966354a07cc00f016633ac1f484c11592280c503843128463582059c0790166028c007801300f202645478aaf20320a042d98253069a1ad45654099903a097c3a282810586017c04c40b3898202ca066d2b3275902ce1668cff193233fc6828cd5173a02740e392c30fde4ea4988407981660334059877d0242004c03c86cf01f20a749d689a301fd03e605980130efa08e40dc40cd801e1df2059c0b300f21b3c6028c1b1842201c4d18bfd042212ec60a40b3800a004c3b58001259501e660f80790baa1df4002812501ae0364610801316ea057c60f80f903ee306c05980cd022e18e44ef41178026215c09240cd844a003c00985010a9a07a4440888d13ca202441087df019903e660f84bf000a004c5ba800f167608846808125019230840af82a7183602cc66a88db0a6e220c45887b31102202466a8703038e1fbc96194ab27724ac498e85cd099e1f84a6d40cd801e0db419789e5019a0b5ca558bfc8167306c5ba85031841027613e8cfe80f3307c25f8079001e2c3c0098b75044230840028c1b0a06027431c84b913be30542a6815d11061ecc9b18bfc813b30840098b751836140c0028c1d0eaa4f0c1468bfd0a3a255203cc77d002600041be401380f2004c09181171ad101e66828013824602cc0078079075e0fdc0098b9d04fa089c44187b3014204ac06493b919a9004e0918079075e02740098133066e364c07c407982460274009812d026603e47e184b500f104ce09180b3001e411a096c123016608e40968fb1013a004c3a98c631a0233dc5ce861d0a4212ac25a8cfb00f2012435785051df63352091c00500c21764096411980024f9204ec12d026604b404e89cf0231027609681230592142404e81191771027609182c7059202740a780b3001e2d520a7c005098628fa04ec00702460b1c0a78225025a0b24284834702d21d0c3b385d7077e02740e9866305061f8c34a8161083e180c13386fb151e0cc451041698246053c112812d059200140b481eb1036207c40b8801101205bc65c817919d60d7c0e3941f05520aac18a872f040105be1a386c102de33aa0b4c123059204b4002814f044a0d1c1988cb90d8205a41d784b71a9205742828ceb26c61ec40b7c809038e507ca55870305560b5ca26883d0a3e354a0b4c2c9044a0d7c28d850326d6220444188090f6605a40cc8ceb038e5464a0f41698a0608949b18cea829f048c16482c7159a00146b44123825a048c099c029016504b62e583568247053c08cc0050002074ca6340f18cca10c2008c4c10021030e316947908b9018e0319427272102761df83ee8113088c0fc81a880cf47d42cc91dc807b15f42bb920480670ed48f240318b02002a006c57d09e5001e003803104a600340198122801b) (ReplayFast.packedGroup 6 0xa1400c804f02c612a482b943d029615440788277054e123439f81b527f2105c1a5413381f6013c23b92bb0266036c05d81d7036504ce06d8025016e02ec997850e81f700bc02783c1097e03ec25584c10265050607c8707032504ce0d987070326036a07dc4b5009e036c05b80b501fe0be4a8b802f02c6415c2558555265e0cec0098141011d00be07d804f005e12ec25a81ce805f0f04a1e866520ae155402780fb036600640b180c9076a07fca8b812301da070417c823b097e12ac9978017826600bc0a08823002e0c1a0d9c1230a7a323a07dc04f02c60f0406483b5041a081410981b305f207e482b943d0aa2155433289e901f607ec14e81ff2a2e143c4af840503ae12fc0eec13314de077439291e723e2116487c41fb809e032414e81ff2a2e257c2028a6f028204ca0fcc1b305f2084c106832f009e0f041da846708ee12d4254829d03fe036c15184e9080a064c33280f106320c744868a6f09c60f5a013d11b2446497484d9263004e499a0fbc17510521dd20f8cd69082635920bfc86f02fd02f6a3c80bc82d7004c87a4009822215f412888e70fa200240b541ef88c2475a0f5d2090db248120f4c0830cc9079e25a8b4c8233001408c8b0e830b352c2828d6a819f17542f44071800a0462032c1ef019e2ecc0f38013173a01c45db806517720e3c26581e914a501965ce81e7019e2ecc0388bb700260014529806503d62bf2038cb9d030a079c0678bb30026273403841ef973a079c19b8afd03d613045db41eb8976004c50a934c819f079c00984ab176e2e742588afd066e033c254862483d3003c57e41e7973a079c5dd8013269a12e450a41e7976e12fc5dd410d821a1a6a005c573001507766118c07184e2c444e68c2483a7470c83f90f923a225ac8f841d180060a020e7c23b0245071e1358338838b33fc65b83331ac5070e3e7854b0ef502b601b884880f701ec05641bf86360c8c14041b7892a09ca0b0c16103a1015e0b080568363058445941a982c2534a0d2c1610f69067e0b087c083330584398417f82c2225a0b7d1c321f2019c83f91dd18ae53da085c10b133644f2085c045008243da029c053021505a631783ff04e205320b1c47d09450586009870482b704940004157aa2e4cba0a9c5870dde177207ac3bb0782030c32240e1982a31cc014800f011e03d412f833b0b6e038415e414f85f6000a0a4d1bf2392470c83b91c72276191c4774141839e050487d8451027d0516454869a8287382401b85288283073c229845f23fd04ce6118c2b181210a45354007800e06da096c00702fd000e00380028253001c0a040fb800e03ea074c00701d1048e00386ba8243001c213411d800e0e0208bc0070bf1042600381b081ff001c44f40f9800e227206ec0070d05034e16684130bcd033600289de816721049e14093a446499c1db86d924c5023600381530c7501e606993f080e312d45d8401381ba024c0598071000a057c00980cd01f20d6c07f8221038e01e46518cbd1976520c659870304b6147c357881f102e0804a69880928b901e60498071000a02cc06680f901fe08840af80790026012c12f85b70c2e0424404880b102e045c681836d065e230c046411786b622fc6828cf719f61c0c29086af11450426038801300f2097c2db87450fea0a3407c80050166024c06680ff038e0d3c16b833b064d03fe0af807900262ee45ce8bbd17222eec5d9822b00960cdc422851f0d5e2ebca4a881681f30334049807100f2004c07c825f0fea16dc66a8ced19ce193403e833b057503e60598ca0819b02cc0668079002603fc65040cd822e024c06680b300e200140af8079002603e45ce822b06da2e4440b825f0b1220241d187f481f3045c04980cd016601c407c8108822f02cc03c801301fe32f2084c0b300f2004c65180ff8676101a07cc1c700f2004c0f5881f102e22243dc88090b9a507c14687f504be32ec6588557094e32da066c07900260cbc20388b6812702cc038800502be003c03c801315fa2d5459d8b3116b20d64025825f01262d2c3fa8b570a42186c1468b370e06507c404880b102e228c0f586af065e101c5a740b380e2003c0598afd01322d6459d800502be01e459b80cd00522d5a066c005001e2d5418186b10dca033440b89b4819b20240078013283e0a349d693c31696185c7cd40b386ba01c4002815f002603345ce8d0501ba02cc68182530d62516c3fa85b719ee0a3430b85211b92335206ec071005201e2066c01301ba0a6403c8071066200140af822b06da206c40087ab019a05e4280834701c216dc12982630622058416b830102aa106a070c0a105750376009807900e203349e187f501ba23040f787d481bb0cc4038800502be08ac1b6881b1002004c3fa825306220b5c03c8261278618cc31b873f01ea05e45d480cd001e140406c80d7068e23044878163070e14ca066c331045601c4002815f00260db440f88171112202406e945b0fea16dc146861701c21ac407c80cd17323e6c5d740cd80f2004c2ab941f019903e60028079002635046b481fb27da03fa070cbbb1ad6507c67640dd866201c40bc800502be08ac1b6881b10022064458881f0f72205c1298353062a2eec6b5872d1416004c03c82a719da079c9f68d628167001403c80131a02340c2f793ed19fd01c607080dd02be))) (q (q (ReplayFast.packedGroup 6 0x2c8c14092f106e5031e5ac80650a0a079a05ec4bf017301940f38b5916ae1a64282801316760bc43948eec816f0e9c04940b1a90e4d32055c3c1004d026e3209361066e10f437c4027800e004c0158665004e026c1e1828b0ee9026e26083c3004e026c1458a69002e268c0bb409b878212fc19583b500a2001c4b3809b0b7a215416287748137163c35084d50eea277c049c3e701890166158805881172a3c65b84131971001e00080a1000e056a00ec01d010702842b2401d8106022c050801d012609fc03040938106022c050801d0026020200ec63b07720f1405c801d013609e4049409b8026471a049c01323c647b48d6813d2325022e02880130142005c2bb8a7500020be40858ef913ba473c8ec81450f99020e2e1863b061602d405b810880f3057c032808300f2061419b8b590a0a2d32041c049167633e466a8d050ff21c0c1e9407986de207c40b87b925e2078c9b281f519d607cc6294073897e268a01dc545216200ec8754067802641da028c01300570144033802b0116253a033c08b21f200ac03380792385019e87c809b0126450c045907f006a01cc20e8f490b0214443e487cb0ee2226c1e091f5076a477403380830285026e87c914323a246bc3e8882d05f64af48fc40839c2653e46468b210ce219bc36b94a30c3605fa015c02b00a30f04428402b80560ed4428402b8056014487c91f5228615dc11e808b20fe477402e8377006a01cc20e8f491c12031c0a187c90fa21f2c1148159032e1dc43c5889b0ede05c406f80b101560692015d1f500a201cc20e808b20fe05540a39143006e15dc17c91c30f2e47441da91dd010647e4231847110ca122c24d849d095612c425782f7110a00ac16d8329192a0cd2041c6d91c25019e045907f23ea450c70487cb11361f443c587c90ee215dc01b823d00e610747a491dd00ce031c1bb87d9191a2c8444781710da21b5c30f85e30bd606c2028c08321f2036c51b805123ea01cc23581472286026c8e180bd23f211c42588172817b15dc039808b20fe05f436c87cf0f9622bc44d94db021e46e427091dc8137020c17c90f88107036c045907f0136066c0cb8073083a3d248fa9143010602f43d091dd00ce382406386df0f921dc4a7c8c8d2946039443688710f32067c09a811e817b0ed451b409b80e6022c83f803501061e840b28137237202f404d8446817b450c03984671465026e2588b12810720ac3e7808b20fe450c0418e090135020e03a91d080e701cc05e91f9090211f404190f8817b01cc05e914301ce11fc28890f881cf01cc2268a36817b1f444168073089a022c83f9143006e160405e838d23a102f62c0808b20fe00dc3e788af0fa21e8c3e4885b23e219cc039844d08fe11dc87c80e723e501ce8f8808b20fe02f48fc8673228600dc2c0807321f204e422c80ed0f921f443e7885b0f4622bc21581671246131c27e851523e503b603990f9228602f428891f880e70be405e80ed23ea47e48a18581011641fc8e1879702fa47443e5889b021e01ca076d1f1017a47e41e091d108aa036e1e08a36817b02f417f90f8817b022c83f9143006e0bec8e18155033a074c1e091f50e221f443c58f2300e5026e1e091f481270bec8fc408b87862142041d1f123a2450c22b8f0e80f30cbc83f8035033a0a2c8a1807923a246bc3e8878b07763c8c8ee4079865e39ba039c3b523b9017e081818d00be20fc23a402d81360ec401640618026293a027cb3b16aa28fc2148b4a8087011449940418086010445e402f805e0f043328083005f0ed425a8027086202f40138001002e0a92013c017078604aa012c0bd0549005e1e18016803b004c8fa40178782001c0008665004a12d40128007009e036c05a951703fe009c00e83c1051612fc0b180c9076a415c25584c10d8a15549978ee5002d009e00e83c1004a0a2c25f80070032013c0b180c9076a11dc4ce92bb0a7a12ac260866502ae07fca8b80db024601e407680b9016a064c1808321057a0772012c073000e0f04030800703fe001c00c804f004e00bc012846713ce15540458b411221022ea8b8448804b0ed4003801d078207dc027816309ce022c01280db025a06d2045c3b5000e07dc00e804f02c60f0423f808a805f00747374027803a0f041458007076a013c0b1801d0782009c23f8c4920ae154409688fd0e7a131449f8619094a08141098db3031e07b415e8a6f11ae0522013c007076a1cfc2018431009e058c00e83c1005e009c00c804f168227e4291402f8e7e001c1da8403086200bc0278163003a0f0447e8467098a122c009816e805f001c00e804f02c60f0425d84b120ae15540ab802582da009a003c01d0782013c0b18007005e003c00283b5004a277c06285bd1379009600e83c1009e058c003802f076a00941c8816d0a2e024a012c01d0782013c0b180071faa00bc1da905713ce11fc23b80250117148c013402f90ee0f040278163000e007411c84bf001e0ed49838f11023600bc46b808b04922802017c0130291007600e804f02c6000c01784bf001e0cbc05dc013109901ce23b8516805f013c0b1801d00062862012c4eb09d21cfc05d80c500e5007602780db078200bc00e80b7016a03fc0a080fb047500761e0802f026603ec1ec80b7016a03fc00e8707047603e200ec0bb017202dc012801d0782) (ReplayFast.packedGroup 6 0x64001c0030142053c0028a190005021e4e68da11f862f2a007cc1f13a61a6409f815d01962de2002c23912c20284001930701523c44092800f097e053c1a482ed000a021c009809b07820a4404f92e7053a0ba2043c0a1024a030c001800f097e053c1a482ed047212ac097821301ee03cc9b7809e80c338b48a0405f889a0574094816a805302ac5274003814204ac00b80610142021c01480b7000602ec35b809500be024c05283fb0b3a4b8424680d9038d02ee01480e48127024c61680c4800700a400180cd00a102de014800300a2003c06689e50d6e00a404a85cf0b8a028402f80a5269602dc1878092812b062c54382050371021e0508003035e3c4477985d31eda03ac0078995150e0eec0494003897e08e407080a1010e049400b80bb1412035c04a855f025e0914429828b009e169c7ea80f90e6a06fc36594bd1072174c0e585150602000c0d540f9847203840508087024a02ec122809501ae2172070c0bb047202847ea81b90b3a047405080e0817712fc15c800f017503c617d80aa81db07a460e40eb834e0142074d149225a452c89e86470c0d038e0ce8982805b1c340e6802c81bb0f040f440db88c2015a05cc3c703d102c638181d4807f43048de803f016102ce90091d5210600e48f088f123a902c68df91c711e246f2057d1e50eee465204ec04f0515026e2ce93d70185022e01c838c810f3f5497580e880f302b44ee405b8bca02c2016c02d02d5010602090ea809f0f1c1dd86ef00a2036c027805b00f20cbc007804b0bb2161c4ca8191018a1d143188eff1e220baa03cc05b065e013c00783c70dde161c25a8995141e1aaa02dc04f0dde16cc02d84ab096a01cc00780790095016e027800f0dde1a542d983f700b6340c67f86e11196222404e853480b7013c00783f701b6176400986ef0d2a16cc0f281fd103e358c44487c326d5013e02d86ef0b66013c25584b5098202e4039807980f225c46b5407980261a5437088cb0f5a21f467d817b1f2e0192027c0db0bb2057c02d805100261bbc34a85b326c21b844668821009e02bc09d404f81b6176402883bb086251e403c835f0d2a16cc02d86ef26c21b8446287ff119621bc1f4876d02be00641e38587032a12ec25880730d5604840598345009e185c3578067011605840c0824727ee123ca5384210eee20ec3fe878d0cfa07c4043405b81b617242ec805107761bbc2c385b3013612ec2608dd9030e016a04dc15f08320cbc00986950096265404d8619096a1aac6ec8681150a045412980dd066e33ec5578d0118c61abc07186db0b7e07ca06ec0131ace35ac5658d0318f6038c0f992f1102e1ce206dc2fb01d60f1c1e086ef0b0e12d406d86ab074a1dac0b480dc81d70bec02880eb000a03d40ba40eb80a21dd437785871dea01441dd82c481cf192c03940e1818604aa047c001054901ce0398c15068a0d1c19d808e81bf2b040398c150142053a039cc1500e6012c67c80df103e222403884c11a8e003c5608b2b1a91037e00993c101cd01ce67c8013045603b46a3876501be01cc978881706dd037e0768d47182a004c63980e101be0684038892681bf305419b83311a9632c42ed856880e7004c06f82530cf634d467c80ed1a8e000460a80732726068440f888900e235244938b2b03e60284075812b239241dc00b87f7237901ce67c80ed0002305419b8d4b0052100403940df99f230540788cb101be0cdc1c18d4a80e7249c03940df832a03b453f8d47182a27cc00981a1098a1b042568071089608140c489c3124e20fc06f40f181da351c60a8013066205e49c9881b0f56523403e828081db08ac00984bf1a960cdc3f284ab1036205c6a187ab101205ec09381a30d2a0554180806519ca0b5ca558d4c81cf13046a340df8142210a059cd531586104c6a8407998ee31e42098a7a80d324a4842405b93c607142ec843d26c20ccc045405391be17542ec83bb01ea04049a38053042614c41a440538bb216740604001835a0002001c0130142035c03c80b30a260f6c02980a1000a0bec00180de80a706b403c844d000a028406b80b30a260f6c26f81050eda045c2a1806900a6094c47b805b050244f41488997257d014e22685630ace156c0508005020a246c24f84a900a61b341488265037e20e441f40b38a16039a03cc29d0ac6154c05985670142145c6ec85150472137c4b0812f107e03b400180e903a2094c171830102aa004c0078005149e019404c807881db12ac050800501fa194414883c881cf02a41f040bb934602ea072c00f13c9037e4ef802a81b71bbc3008152819727345b940c7a40e07bc87f40c3802e0f22022c039008a41aa027c555009d03062ec80c281671404059408d8b86023205ec0390c0d02c611f82028077030401d40ad808a02b204cc221013101ae085806a80e7004c27d404d809a04b2027c5630d0e2642025c01300962d4c0588b3a809702f4039801316b2019459d854f103222c440f88150f36036c5b78a3f018e02f408c8b550eaa24c449a804b16961644027861b0a0e4c5c1e7865b019618147918599265a1e1436c840b0e3d012e25f84ab169e004c5ac80651676153c40b80bd02322d543aa8b57132a1abc0258b230c3a06a459b40db8142036c0548b4a81b7019425f80a1017a0cbc5ac80131676268c2a793ed102e)) (q (ReplayFast.packedGroup 6 0xf1c009800100da00fa008c051002200f2002c051078e0f0c1de8001000a130401184b500e6012c25f8013019201f400c802d09e214f40628065016a057402f833701120252016c005098212d4023802d013e05ca016c019078e0f0c1de8001000a130401184b500e6012c25584bf0106027c116802d066e015401b402382a2004c17c824f006a042c0748e5f0ef1001602183bd0046027c0024023812200f200ec3c7003900860648ef90041005600a8001001e001c015800d0c8e008c8a440158516001e00a802b0002003c003913d20d6452432380bd008a4c3c413889b1d4a1c2c0ed81bd084a1d4c2a485970b2a0364387869903320be440290e90926033200ac00705f2002c00a8001001e00ac38589dd0fa220b498780630006430a00ac081000f03c4015802f076a00040078017000e421482c906b20f64224039801f021a00c4830907d08b200548404007800200ac01783b505f201dc00b802b007242b486590c5000e0f2a01cc02b022201248a4800700710126015811100ee003c03191e3240e43fc02e851100fe1f443c880d502ba037a018d061210641ac0189058801b003460e4043801a02da01ec00d015100e60068092806f00346b3403592ae44fa003c0070067191c007401d802600cc000800f00560eec1e0804f053a0074835913d227e44c401c930f104a20c4052806080670004007802b07760f0400f906b227a42b489f81111ffd0076455800f0afa007412687cb11360ef40158ef9239a1a741e391d6804700ac02986470101007e00f800f004600cc45583c1240e018c015403385fa0034027828b183a003c015800900d1008e006800f219e013c17e90cb05163074323802a803f00741e082f9004d00760078ef920f200748619079001200aa00ec037001e15e4052802b239e178c4ee88990f92191c41891d7053a469c4ea83eb0391003e8a5800f210e0f0c04b400f803e00cc8e4800f03d6452c00e8096803f003c00f914b007a00dc902803523ca01ec0114035a2960ed404b401d890e0072019c2f90039007e00b824e801f0f04007401d803e0074902804f00dd00768a5801f134a00748ec91010cc220bc3e99087006a21fa00fc01d22960f0401e92052202421c01a887f0f921f443e5802b0ee21e2c44d9297006500761e1824e801f476401c804f241215fc1c5882f0fa605f48a5400d803e0064009800f065e0034038804b0456023c1468369290a205a007c0ab0026007c02181e9009e003c00e84b50bf601ca00ec01d00a201c4061404380e2033c4d1401f803a014403884c1018500360f483c7000600342ea81e8801b003425d800d003e007403884b500a202ec541840f1361007e00b8013237a019c006844d000247242bd808b105e1f4c8d7913a801b005c0a6801f00e2010c024800d0ed6044c05081b6803f01c402c8017029a007c0388059009a005c0a6859d002618f4050826f046e015a02cc721053a4eba006c00d0989015e28b8059016501560f0809480631c6422f803080a70a2c076401980ca341402a8d030032015c03985050982012c0ae8cd500a61eec0584057896a006202ac4bf0031014e032809926c6335200cc01919fe01444a2801d0195003e000800e8093000446f404380022ac2020c05d1c2900c62be939103861832010d0ad229244f4264913e801b07a425585d9001a007606e80b900420534197801c804307a41dd80c0803b007400093e50982201a00ec00100a607a2007c2f90bb20f1c1e0814d0b82003c00e84b50ed618d49658272803b176400e401f81424f5a00ec0f50019003e0dd85d901ea1304006c0c300a1002e02180ad0081000e009800d05f20a7404f80010006013c13f85d904f6005c08580bf001e277400587c90fa21dc441683bb005602dc1f480af261e47343bb918c801f013c06b90e8801702fc08589dd07761f4441687c9017e042c25584b501ce4cbc336806f261e469c8e6805b2319000e006800127ca004c00682f9053a0bb417d8345068e005c00180c70d15000e456800100de000c03b832f0016113456c8517095600ac323804b0092021c6b3400b803e03bc0059131227a44e412085e500ae19d483584ff077a44fa005c0ef0192007403c8f0f050a41e43e487cf236e01ac129800b026222bc09b8675088a525c17088e527b64ee2006c013011a003c00b83c901c2003c17c8017011a003497d927f06060bec77c806a801b000401e810b13ba1f249458ef923b241e487b91d7231a029c00688d10d9e06541818348801f005c1dd80e10002013c4cc82f9021627743e8882d0f161f24098808d0142039401880550dee0084007807520f2370c84440758d220212007c44d032a0d241768589001d00c6000804f1332042c4ee87d1105a1f24945807520f2476c01881950dee0d24181806b0d5a077a072c00120c2440443a90f681af453489e84610002452c06b906a81c3023417c90e9002e41ac89e80e108c20362070d13d0002452c17d80d72299036617d914c81af015c066c2ed227100861768b7f06064c3c87b91db1b861e4c8db400380060082065c0030879001600281d8818b000c31d40c3800605d205dc003087502de00184308153000c3ba40a580060ff2050c0031681027e00195168137000c534409580062b2a049c003159100660018aae800b) (q (ReplayFast.packedGroup 4 0x13c00283c100160004014800d0006002400b819d01c60e6495e4001800a0f1c0088005009e0f0400082ed0026003c0018009002e005406d800c800b0014197801e800b004c0148005000d000e001913c802f000c8744015800644e2006c00320d500268a68003801a00440018005003202741804003800200540018ef9000a006c00b801d0012014200ec01b0026430a00dc013000a0f04003401980320f0417680268033004417a8019000600040068005001602fc4ee87d1105a006c009930f001d006e002800b017e27743e8878b0886004c002831721ee41e408391cc80330bb477c8001003e0eec02880bf01a21f443c580050032007400d401f800a0a2c006401d80124344854810721ad00660028017802641e200ac013001d00360108019001a306c069809a8023004c00282f9002a0074145800d002200aa00ac005003a00048a4801f002e0052008c0010021008625f84ab098212d400989a30305006e05f8ef9243248d48898041212d00463298032800b0ef41e183c7000a0144008801b000209e40098035049e1de434e88a10fa6008438589dd01d1008617c803a8037014400d8043000200141de80248037000400884bf0046028c0258051000a0ef41e183c70026003c00d8019066e00dc01087508047014400283bd0786) (ReplayFast.packedGroup 0 0xa0f1c0088013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32949 : (runProg 6 (evenMask 217) (s32949,get4 s32949 0) p32949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6201 := (m.poolC false [17, 36] [30] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z6615,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z4608 u38 38) u102 102),(R Z7561 u88 88),(R u15 Z741 15)⟩,⟨Z2022,(R (R Z5254 u20 20) u93 93),Z2022,Z2022⟩,⟨Z2750,(R Z6002 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z163 u36 36),Z3758,(R Z6800 u88 88),(R Z163 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4807,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2178 108),Z5482,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2940 113),(R Z6142 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4006 u96 96),(R Z7093 u88 88),(R u79 Z346 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4917 u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2361,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2361,Z2361⟩,⟨(R u63 Z3127 63),Z6272,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4246 u20 20),(R Z7288 u82 82),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5091 u78 78) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z5833,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,Z6446,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R Z6652 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4660,(R Z7667 u104 104),(R u15 Z759 15)⟩,⟨Z2087,(R (R (R (R Z5284 u20 20) u38 38) u102 102) u126 126),Z2087,Z2087⟩,⟨(R u63 Z2821 63),Z6032,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3800,Z6879,(R u100 Z186 100)⟩,⟨(R u86 Z1112 86),(R (R (R Z4840 u38 38) u93 93) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2224 108),(R (R (R Z5589 u38 38) u93 93) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u90 Z2995 90),(R Z6172 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z378,Z4061,(R Z7157 u104 104),Z378⟩,⟨Z1381,(R Z4955 u96 96),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5741 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3201 u30 30),Z6316,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z587 u44 44),Z4363,(R Z7379 u104 104),(R Z587 u44 44)⟩,⟨(R Z1787 u36 36),(R (R Z5141 u78 78) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2621 113),(R Z5861 u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z6490,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z6696,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4743,(R Z7752 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2128,(R Z5431 u93 93),Z2128,Z2128⟩,⟨Z2862,Z6070,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R Z6947 u88 88),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z4869 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5635,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6204 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4120 u126 126),(R (R Z7207 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1428,(R Z5006 u96 96),Z1428,Z1428⟩,⟨(R u49 Z2509 49),(R (R (R Z5795 u38 38) u102 102) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6367 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4460,(R Z7504 u88 88),(R u108 Z610 108)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5166 u78 78),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2679 100),Z5922,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3463,Z6559,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R Z6734 u88 88),(R u1 Z101 1)⟩,⟨Z949,(R Z4769 u20 20),(R Z7822 u104 104),Z949⟩,⟨Z2156,(R (R Z5453 u93 93) u126 126),Z2156,Z2156⟩,⟨(R Z2906 u104 104),Z6112,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,(R Z7018 u104 104),(R u15 Z305 15)⟩,⟨(R Z1260 u26 26),Z4887,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2331,(R (R (R Z5662 u93 93) u96 96) u126 126),Z2331,Z2331⟩,⟨(R Z3095 u44 44),(R Z6232 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4206 u20 20) u93 93),(R Z7253 u82 82),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5042,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z6398 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,(R Z4546 u96 96),(R Z7535 u88 88),Z693⟩,⟨(R Z1919 u102 102),(R (R (R Z5213 u20 20) u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),Z5970,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3522,Z6586,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z6620,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R Z4612 u38 38) u102 102),(R Z7566 u88 88),(R u79 Z745 79)⟩,⟨(R Z2028 u104 104),(R (R Z5261 u20 20) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6014,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3762,(R Z6805 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1021 u88 88),(R Z4812 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2187,Z5491,Z2187,Z2187⟩,⟨(R u113 Z2952 113),Z6154,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z356,Z4018,Z7114,Z356⟩,⟨Z1345,(R Z4922 u20 20),Z1345,Z1345⟩,⟨(R Z2370 u38 38),(R Z5728 u96 96),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3162 127),Z6284,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4326 u96 96),(R Z7292 u82 82),(R u79 Z550 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5098 u78 78),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R Z5842 u126 126),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3355,Z6460,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z6662,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4704,(R Z7672 u104 104),(R u15 Z763 15)⟩,⟨Z2107,(R Z5294 u20 20),Z2107,Z2107⟩,⟨(R u127 Z2834 127),Z6038,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z6891,(R u1 Z200 1)⟩,⟨Z1130,(R Z4845 u93 93),Z1130,Z1130⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5604 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u90 Z3011 90),(R (R Z6179 u82 82) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4077 u96 96),Z7170,(R Z401 u104 104)⟩,⟨Z1390,Z4963,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5747 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z6334,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4426 u96 96),(R (R Z7404 u88 88) u104 104),(R Z591 u44 44)⟩,⟨(R u100 Z1797 100),(R (R Z5145 u78 78) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2632 113),Z5866,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,Z6538,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z6703,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4749,Z7758,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2134,Z5437,Z2134,Z2134⟩,⟨Z2872,Z6090,Z2872,Z2872⟩⟩,⟨⟨Z247,Z3861,(R Z6955 u88 88),Z247⟩,⟨Z1191,(R (R Z4873 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2300,Z5640,Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R Z6210 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4146 u78 78) u96 96),(R (R Z7212 u82 82) u88 88),(R u65 Z446 65)⟩,⟨(R Z1445 u96 96),(R (R Z5011 u96 96) u126 126),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2515 49),(R (R Z5799 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z6373 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4478 u38 38) u93 93) u102 102),(R Z7510 u88 88),(R u15 Z622 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5176 u78 78),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2683 100),Z5942,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3488,Z6564,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,Z6747,(R u65 Z115 65)⟩,⟨Z953,(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z7831 u104 104),Z953⟩,⟨(R u108 Z2165 108),(R Z5458 u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6118,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3902 u78 78),(R (R Z7039 u82 82) u88 88),(R u15 Z315 15)⟩,⟨Z1277,Z4898,Z1277,Z1277⟩,⟨Z2343,(R (R (R Z5676 u38 38) u93 93) u102 102),Z2343,Z2343⟩,⟨(R u108 Z3105 108),Z6242,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4220 u20 20) u38 38) u102 102),(R Z7257 u82 82),(R u90 Z488 90)⟩,⟨(R Z1627 u30 30),(R Z5053 u126 126),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2537 113),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),Z6412,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4551 u96 96) u126 126),(R (R Z7539 u88 88) u104 104),(R Z697 u30 30)⟩,⟨Z1977,(R Z5220 u20 20),Z1977,Z1977⟩,⟨(R u49 Z2713 49),Z5982,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3540,Z6591,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z6626,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4620 u38 38) u102 102) u126 126),Z7631,(R u79 Z749 79)⟩,⟨Z2040,(R (R (R Z5267 u20 20) u96 96) u126 126),Z2040,Z2040⟩,⟨(R u86 Z2783 86),Z6019,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u100 Z177 100),Z3767,Z6826,(R u100 Z177 100)⟩,⟨(R Z1044 u22 22),Z4830,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2209,Z5499,Z2209,Z2209⟩,⟨(R u113 Z2958 113),Z6159,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4034,Z7133,Z366⟩,⟨Z1362,(R Z4929 u20 20),Z1362,Z1362⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z5733 u96 96),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3183,Z6292,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4336 u38 38) u102 102),(R (R Z7313 u88 88) u104 104),(R u79 Z557 79)⟩,⟨(R u100 Z1752 100),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2593 u82 82),Z5848,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,Z6470,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z6667,Z35⟩,⟨(R u15 Z767 15),(R Z4732 u126 126),Z7685,(R u15 Z767 15)⟩,⟨Z2112,(R (R Z5302 u20 20) u126 126),Z2112,Z2112⟩,⟨(R u127 Z2846 127),(R Z6047 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3823,(R Z6907 u82 82),(R u1 Z212 1)⟩,⟨Z1139,(R Z4851 u96 96),Z1139,Z1139⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5618 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3025 63),(R Z6195 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4085 u38 38) u102 102),(R (R Z7188 u82 82) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R (R Z4982 u38 38) u102 102),Z1400,Z1400⟩,⟨(R Z2475 u44 44),(R (R Z5751 u96 96) u126 126),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),Z6340,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4436 u38 38) u102 102),(R Z7446 u104 104),(R u108 Z600 108)⟩,⟨Z1808,(R (R (R Z5158 u38 38) u78 78) u102 102),Z1808,Z1808⟩,⟨Z2645,(R Z5872 u126 126),Z2645,Z2645⟩,⟨Z3451,(R Z6544 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z6708,(R u65 Z70 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4757 u78 78) u96 96),Z7768,(R (R Z889 u22 22) u26 26)⟩,⟨Z2142,(R (R Z5443 u93 93) u96 96),Z2142,Z2142⟩,⟨Z2877,Z6095,Z2877,Z2877⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3868,Z6972,(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4877,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2304,Z5650,Z2304,Z2304⟩,⟨Z3073,(R Z6220 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),(R Z4160 u78 78),(R Z7226 u82 82),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),(R (R Z5024 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6379 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4519 u38 38) u96 96) u102 102),(R (R Z7524 u88 88) u104 104),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),(R Z5184 u78 78),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2688,Z5955,Z2688,Z2688⟩,⟨Z3495,Z6570,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R (R Z6757 u82 82) u104 104),(R u65 Z126 65)⟩,⟨Z965,(R Z4782 u20 20),Z7850,Z965⟩,⟨Z2170,(R (R Z5473 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u49 Z2917 49),Z6131,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3980 u78 78),(R Z7049 u82 82),(R u79 Z328 79)⟩,⟨(R u90 Z1318 90),(R Z4902 u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2348,(R Z5685 u93 93),Z2348,Z2348⟩,⟨(R u108 Z3113 108),Z6254,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4227 u20 20),(R (R Z7272 u82 82) u104 104),(R u90 Z505 90)⟩,⟨Z1631,(R (R Z5060 u20 20) u78 78),Z1631,Z1631⟩,⟨(R u49 Z2542 49),Z5819,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6420,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4593 u38 38) u102 102),(R (R Z7546 u88 88) u104 104),(R u15 Z730 15)⟩,⟨Z1984,(R Z5240 u20 20),Z1984,Z1984⟩,⟨(R u113 Z2727 113),Z5991,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3547,Z6596,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z6638 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4638,Z7650,(R u79 Z754 79)⟩,⟨(R Z2055 u36 36),(R (R (R Z5280 u20 20) u38 38) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2811 63),Z6026,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z181,Z3793,(R Z6863 u104 104),Z181⟩,⟨(R u86 Z1053 86),Z4835,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2217 108),Z5506,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2977,Z6164,Z2977,Z2977⟩⟩,⟨⟨Z372,(R Z4046 u126 126),(R Z7152 u104 104),Z372⟩,⟨Z1370,(R Z4935 u20 20),Z1370,Z1370⟩,⟨Z2401,(R (R Z5737 u96 96) u126 126),Z2401,Z2401⟩,⟨Z3194,Z6302,Z3194,Z3194⟩⟩,⟨⟨Z568,Z4359,(R Z7336 u104 104),Z568⟩,⟨Z1782,(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),Z1782,Z1782⟩,⟨(R u49 Z2597 49),(R Z5852 u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z6482,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6691,(R u1 Z39 1)⟩,⟨(R u79 Z793 79),Z4738,(R Z7741 u104 104),(R u79 Z793 79)⟩,⟨Z2119,(R (R Z5309 u20 20) u126 126),Z2119,Z2119⟩,⟨(R u127 Z2852 127),Z6063,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R Z6916 u82 82),(R u65 Z226 65)⟩,⟨Z1155,(R Z4856 u96 96),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5622 u38 38) u102 102),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3037 63),(R Z6200 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4104,(R (R Z7202 u82 82) u88 88),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4998 u93 93),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2479 u44 44),(R (R Z5791 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6350 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4448,(R (R Z7494 u88 88) u104 104),(R u108 Z606 108)⟩,⟨(R u100 Z1848 100),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5891,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3456,Z6554,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R Z6717 u88 88),(R u1 Z90 1)⟩,⟨(R Z939 u20 20),(R Z4764 u78 78),Z7793,(R Z939 u20 20)⟩,⟨Z2146,(R Z5448 u93 93),Z2146,Z2146⟩,⟨Z2883,(R Z6104 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u86 Z285 86),Z3878,Z6993,(R u86 Z285 86)⟩,⟨Z1247,Z4883,Z1247,Z1247⟩,⟨Z2319,(R (R Z5656 u93 93) u96 96),Z2319,Z2319⟩,⟨Z3086,(R Z6226 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z463,(R Z4182 u78 78),(R Z7236 u82 82),Z463⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5028 u38 38) u102 102) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6388 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z680,(R Z4540 u96 96),(R Z7529 u88 88),Z680⟩,⟨Z1897,(R (R Z5192 u78 78) u126 126),Z1897,Z1897⟩,⟨(R u100 Z2692 100),(R Z5962 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3501,(R Z6576 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z6796 u88 88),(R u65 Z130 65)⟩,⟨Z1004,(R Z4802 u96 96),Z1004,Z1004⟩,⟨(R u108 Z2174 108),(R (R Z5478 u38 38) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2927 49),Z6136,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R (R Z7088 u88 88) u104 104),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4908 u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2354,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2354,Z2354⟩,⟨Z3119,Z6262,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),(R Z4238 u20 20),(R (R Z7277 u82 82) u104 104),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5067 u20 20) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5827 u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,Z6436,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4600 u38 38) u102 102),(R (R Z7551 u88 88) u104 104),(R u15 Z735 15)⟩,⟨Z2003,(R (R Z5246 u20 20) u126 126),Z2003,Z2003⟩,⟨(R u113 Z2738 113),Z5996,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z6602 u104 104),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,Z6616,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4609 u38 38) u102 102),(R Z7563 u88 88),(R u79 Z742 79)⟩,⟨(R Z2024 u104 104),(R (R Z5255 u20 20) u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2753,Z6006,Z2753,Z2753⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3759,(R Z6802 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4809,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2179,Z5484,Z2179,Z2179⟩,⟨(R u113 Z2943 113),(R Z6144 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,(R Z4008 u96 96),(R Z7094 u88 88),Z349⟩,⟨Z1341,(R Z4918 u78 78),Z1341,Z1341⟩,⟨Z2364,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z6278,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4250 u20 20) u126 126),(R Z7289 u82 82),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),(R Z5834 u126 126),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z6454,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z6658,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4684,(R Z7669 u104 104),(R u15 Z760 15)⟩,⟨Z2095,(R Z5285 u20 20),Z2095,Z2095⟩,⟨(R u63 Z2824 63),(R Z6034 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u100 Z187 100),Z3803,Z6880,(R u100 Z187 100)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4841 u93 93),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2229,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2229,Z2229⟩,⟨(R u90 Z3001 90),(R Z6174 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z380,Z4063,Z7159,Z380⟩,⟨Z1382,(R (R Z4957 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5742 u96 96) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3203 u30 30),Z6318,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4366 u126 126),(R Z7381 u104 104),(R Z588 u44 44)⟩,⟨(R Z1788 u36 36),(R (R Z5142 u78 78) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2622 113),Z5863,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z6534,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,Z6698,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4744,(R Z7753 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2130,(R Z5432 u96 96),Z2130,Z2130⟩,⟨Z2865,Z6071,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R Z6949 u88 88),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z4870 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5636,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6206 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4122 u20 20) u78 78),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1429,(R Z5008 u96 96),Z1429,Z1429⟩,⟨(R u49 Z2510 49),(R (R Z5796 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6368 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4464,(R (R Z7505 u88 88) u104 104),(R u108 Z611 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5170 u78 78),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2680,Z5930,Z2680,Z2680⟩,⟨Z3464,Z6560,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,Z6738,(R u1 Z102 1)⟩,⟨Z950,(R Z4771 u20 20),(R Z7827 u104 104),Z950⟩,⟨(R Z2160 u44 44),(R (R (R Z5455 u38 38) u96 96) u102 102),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2907 u88 88),(R Z6114 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,(R Z7020 u104 104),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),(R Z4888 u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R (R (R Z5672 u38 38) u93 93) u102 102),Z2338,Z2338⟩,⟨(R Z3096 u44 44),Z6234,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z481,(R (R Z4208 u20 20) u93 93),(R Z7254 u82 82),Z481⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5047,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6399 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4547 u96 96),(R Z7536 u88 88),(R Z694 u30 30)⟩,⟨(R Z1920 u102 102),(R Z5215 u20 20),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),(R Z5974 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,Z6587,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z6622,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R (R Z4615 u38 38) u102 102),Z7596,(R u79 Z746 79)⟩,⟨Z2029,(R (R Z5264 u20 20) u96 96),Z2029,Z2029⟩,⟨(R (R Z2777 u22 22) u38 38),Z6015,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z172,Z3763,Z6817,Z172⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4826 u93 93),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2189,Z5492,Z2189,Z2189⟩,⟨(R u113 Z2953 113),Z6155,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z359,Z4020,Z7117,Z359⟩,⟨Z1355,(R Z4924 u20 20),Z1355,Z1355⟩,⟨Z2375,(R Z5730 u96 96),Z2375,Z2375⟩,⟨(R u127 Z3164 127),Z6286,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4327 u96 96),(R Z7308 u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5099 u78 78),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2572 113),Z5843,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z6464,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z6663,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4710,Z7674,(R u15 Z764 15)⟩,⟨Z2108,(R Z5295 u20 20),Z2108,Z2108⟩,⟨(R u127 Z2837 127),Z6040,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,Z6897,(R u1 Z201 1)⟩,⟨Z1132,(R Z4846 u93 93),Z1132,Z1132⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5605 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3012 u126 126),(R Z6182 u82 82),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4078 u96 96),Z7171,(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,Z4964,Z1392,Z1392⟩,⟨Z2454,(R Z5748 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3239 63),Z6336,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z593,(R Z4427 u96 96),(R Z7407 u88 88),Z593⟩,⟨(R u100 Z1798 100),(R (R Z5146 u78 78) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2633 113),Z5869,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z6539,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z6704,(R u65 Z65 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4750 u126 126),Z7765,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2135,Z5439,Z2135,Z2135⟩,⟨Z2873,Z6091,Z2873,Z2873⟩⟩,⟨⟨Z258,Z3863,(R Z6956 u88 88),Z258⟩,⟨Z1192,(R (R Z4874 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2301,Z5643,Z2301,Z2301⟩,⟨(R u127 Z3063 127),(R Z6211 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4148 u78 78) u96 96),(R (R Z7213 u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5021 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R (R Z5800 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R Z6374 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4480 u38 38) u93 93) u102 102),(R Z7511 u88 88),(R u15 Z632 15)⟩,⟨Z1885,(R Z5180 u78 78),Z1885,Z1885⟩,⟨(R u100 Z2685 100),Z5943,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3489,Z6566,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z6750 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z960,(R Z4777 u20 20),(R Z7832 u104 104),Z960⟩,⟨(R u108 Z2166 108),(R Z5460 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6120,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z3939 u38 38) u102 102),(R Z7043 u82 82),(R u15 Z317 15)⟩,⟨(R Z1287 u93 93),Z4899,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2344,(R (R (R Z5677 u38 38) u93 93) u102 102),Z2344,Z2344⟩,⟨(R u108 Z3107 108),Z6244,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4224 u20 20),(R (R Z7258 u82 82) u104 104),(R u90 Z495 90)⟩,⟨(R Z1628 u30 30),Z5054,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2538 113),(R (R (R Z5816 u38 38) u102 102) u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),Z6414,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4552 u96 96) u126 126),(R Z7542 u88 88),(R u15 Z726 15)⟩,⟨Z1978,(R (R Z5221 u20 20) u126 126),Z1978,Z1978⟩,⟨(R u49 Z2717 49),Z5983,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3543,Z6592,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z6628,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4621,(R Z7645 u104 104),(R u79 Z751 79)⟩,⟨Z2050,(R (R (R Z5277 u20 20) u38 38) u102 102),Z2050,Z2050⟩,⟨(R u86 Z2792 86),Z6020,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z178,Z3769,(R Z6841 u104 104),Z178⟩,⟨(R Z1045 u22 22),Z4831,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2210 u44 44),Z5503,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2961,Z6160,Z2961,Z2961⟩⟩,⟨⟨Z367,Z4036,Z7135,Z367⟩,⟨Z1364,(R Z4930 u20 20),Z1364,Z1364⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5734 u96 96),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3188,(R Z6294 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z562,Z4340,(R Z7317 u88 88),Z562⟩,⟨(R u100 Z1753 100),(R Z5124 u78 78),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2594,(R Z5849 u126 126),Z2594,Z2594⟩,⟨Z3380,Z6472,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z6670,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4733 u78 78),(R Z7734 u104 104),(R u15 Z768 15)⟩,⟨Z2113,(R Z5303 u20 20),Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6050,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R Z6909 u82 82),(R u1 Z213 1)⟩,⟨Z1148,(R Z4852 u96 96),Z1148,Z1148⟩,⟨(R u108 Z2278 108),(R (R Z5619 u38 38) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3031 63),(R Z6196 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z406,(R (R Z4086 u38 38) u102 102),(R (R Z7195 u82 82) u104 104),Z406⟩,⟨Z1401,Z4988,Z1401,Z1401⟩,⟨(R Z2476 u44 44),(R (R Z5752 u96 96) u126 126),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),Z6342,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4440,Z7452,(R u108 Z601 108)⟩,⟨Z1817,(R (R (R Z5159 u38 38) u78 78) u102 102),Z1817,Z1817⟩,⟨Z2647,Z5882,Z2647,Z2647⟩,⟨Z3452,Z6546,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3691,Z6710,(R Z87 u82 82)⟩,⟨Z917,(R (R (R Z4759 u38 38) u78 78) u102 102),(R Z7776 u104 104),Z917⟩,⟨Z2143,(R (R (R Z5445 u38 38) u93 93) u102 102),Z2143,Z2143⟩,⟨Z2878,Z6098,Z2878,Z2878⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3873,(R Z6975 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4878,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2312,(R Z5651 u126 126),Z2312,Z2312⟩,⟨Z3075,(R Z6222 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z455,(R Z4168 u78 78),(R Z7228 u82 82),Z455⟩,⟨(R Z1470 u30 30),(R (R Z5025 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6380 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z7525 u88 88),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1893 u38 38),(R Z5187 u78 78),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2689 100),Z5958,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3496,Z6571,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z6760 u82 82),(R u65 Z127 65)⟩,⟨Z966,(R (R Z4783 u20 20) u126 126),Z966,Z966⟩,⟨Z2171,(R (R Z5474 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u49 Z2920 49),Z6132,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3984 u20 20),(R Z7052 u82 82),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4903 u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2349,(R Z5691 u93 93),Z2349,Z2349⟩,⟨(R u108 Z3114 108),Z6256,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4228 u20 20),(R (R Z7274 u82 82) u104 104),(R Z507 u78 78)⟩,⟨Z1659,(R (R (R Z5062 u20 20) u78 78) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z5821,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R Z6422 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4594 u38 38) u102 102),(R (R Z7548 u88 88) u104 104),(R u15 Z731 15)⟩,⟨Z1989,(R Z5243 u20 20),Z1989,Z1989⟩,⟨(R u113 Z2731 113),Z5992,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3550,Z6598,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6640 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4640,Z7651,(R u79 Z755 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5281 u20 20) u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6027,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z182 100),Z3794,(R Z6865 u104 104),(R u100 Z182 100)⟩,⟨(R Z1075 u93 93),Z4836,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z2218 108),(R Z5507 u126 126),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2986,Z6166,Z2986,Z2986⟩⟩,⟨⟨Z374,(R Z4048 u126 126),(R Z7154 u104 104),Z374⟩,⟨Z1371,(R (R Z4936 u20 20) u126 126),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5738 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,Z6310,Z3198,Z3198⟩⟩,⟨⟨Z576,Z4360,(R Z7355 u104 104),Z576⟩,⟨Z1783,(R (R Z5135 u78 78) u93 93),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z5853,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z6484,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z6692,(R u1 Z40 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4739 u93 93),Z7747,(R (R Z810 u78 78) u96 96)⟩,⟨Z2121,(R Z5310 u20 20),Z2121,Z2121⟩,⟨Z2855,Z6066,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3832,Z6920,(R u65 Z227 65)⟩,⟨Z1168,(R Z4857 u96 96),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z5623 u38 38) u102 102),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6201 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4110,(R (R Z7203 u82 82) u88 88),(R u1 Z421 1)⟩,⟨(R u90 Z1422 90),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u108 Z2492 108),(R (R Z5792 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3252 127),(R Z6354 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4454,(R Z7500 u88 88),(R u108 Z607 108)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5914,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3458,Z6555,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,Z6719,(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R Z4765 u78 78),(R Z7799 u104 104),(R Z940 u20 20)⟩,⟨Z2153,(R Z5450 u93 93),Z2153,Z2153⟩,⟨Z2884,Z6106,Z2884,Z2884⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3879,(R Z6994 u104 104),(R (R Z295 u78 78) u102 102)⟩,⟨Z1248,Z4884,Z1248,Z1248⟩,⟨Z2326,(R (R Z5659 u93 93) u96 96),Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R Z6227 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z470,(R Z4184 u78 78),(R Z7237 u82 82),Z470⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6390 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z686,(R Z4542 u96 96),(R Z7530 u88 88),Z686⟩,⟨Z1911,(R Z5209 u20 20),Z1911,Z1911⟩,⟨(R u100 Z2693 100),(R Z5963 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3505,Z6578,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3745,(R Z6797 u88 88),Z139⟩,⟨Z1005,(R (R Z4804 u38 38) u102 102),Z1005,Z1005⟩,⟨(R u108 Z2175 108),(R (R Z5479 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2929 49),Z6138,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4000,(R Z7089 u88 88),(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z4910 u78 78) u96 96),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2355,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2355,Z2355⟩,⟨Z3124,Z6264,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R Z4240 u20 20),(R Z7279 u82 82),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5069 u20 20) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z5828,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z6438,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4602 u38 38) u102 102),(R Z7553 u88 88),(R u15 Z737 15)⟩,⟨Z2015,(R (R (R Z5247 u20 20) u93 93) u96 96),Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z5998,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R Z6604 u104 104),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z6618,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4610 u38 38) u102 102),(R Z7564 u88 88),(R u79 Z743 79)⟩,⟨(R Z2025 u104 104),(R (R (R (R Z5259 u20 20) u38 38) u96 96) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2764,Z6007,Z2764,Z2764⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3760,(R Z6803 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4810,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2180,Z5486,Z2180,Z2180⟩,⟨(R u113 Z2946 113),Z6146,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R (R Z4014 u38 38) u102 102),Z7108,Z353⟩,⟨Z1343,(R Z4919 u78 78),Z1343,Z1343⟩,⟨Z2367,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z2367,Z2367⟩,⟨(R u63 Z3138 63),Z6280,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4252 u20 20) u126 126),(R Z7290 u82 82),(R u79 Z543 79)⟩,⟨Z1712,(R Z5094 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2568 113),Z5838,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z6456,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6659,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4694,(R Z7670 u104 104),(R u15 Z761 15)⟩,⟨Z2096,(R Z5286 u20 20),Z2096,Z2096⟩,⟨(R u63 Z2826 63),(R Z6035 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z188,Z3810,Z6881,Z188⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4842 u93 93),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2241,(R Z5600 u96 96),Z2241,Z2241⟩,⟨(R u90 Z3006 90),(R (R Z6177 u82 82) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z390,Z4064,Z7162,Z390⟩,⟨Z1388,Z4958,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5744 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6322 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4368 u126 126),(R Z7399 u88 88),(R Z589 u44 44)⟩,⟨(R Z1789 u36 36),(R (R Z5143 u78 78) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),Z5864,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z6535,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,Z6700,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4747,Z7755,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2131,(R (R Z5434 u38 38) u102 102),Z2131,Z2131⟩,⟨Z2866,Z6087,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z6950 u88 88),(R u65 Z239 65)⟩,⟨Z1181,(R (R Z4871 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u108 Z2291 108),Z5638,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3057 127),(R (R Z6207 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4140 u78 78),(R (R Z7209 u82 82) u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1434 90),(R Z5009 u96 96),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2511 49),(R (R Z5797 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z6370 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z612,(R Z4466 u126 126),(R Z7508 u88 88),Z612⟩,⟨(R u100 Z1860 100),(R Z5173 u78 78),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),Z5938,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3465,Z6562,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z6741 u104 104),(R u1 Z103 1)⟩,⟨Z951,(R (R Z4772 u20 20) u93 93),(R Z7828 u104 104),Z951⟩,⟨(R u108 Z2163 108),(R Z5456 u96 96),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6115 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7033,(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),Z4891,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R (R (R Z5673 u38 38) u93 93) u102 102),Z2339,Z2339⟩,⟨(R Z3097 u44 44),(R Z6238 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4210 u20 20) u96 96),(R Z7255 u82 82),(R Z483 u26 26)⟩,⟨Z1623,(R Z5050 u126 126),Z1623,Z1623⟩,⟨(R u113 Z2535 113),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),Z6410,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4548 u96 96),(R Z7537 u88 88),(R Z695 u30 30)⟩,⟨(R Z1922 u102 102),(R Z5218 u20 20),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),(R Z5975 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z6588,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z6623,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R Z4616 u38 38) u102 102),Z7604,(R u79 Z747 79)⟩,⟨Z2038,(R (R Z5265 u20 20) u96 96),Z2038,Z2038⟩,⟨(R (R Z2778 u22 22) u38 38),Z6016,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z173,Z3764,Z6819,Z173⟩,⟨Z1023,(R Z4827 u96 96),Z1023,Z1023⟩,⟨Z2203,(R Z5493 u126 126),Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z6156,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z4024,(R Z7130 u104 104),Z364⟩,⟨Z1356,(R (R Z4926 u20 20) u96 96),Z1356,Z1356⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z5731 u96 96) u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R (R Z3175 u93 93) u126 126),Z6288,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4328 u96 96),(R Z7310 u88 88),(R u79 Z555 79)⟩,⟨(R Z1736 u36 36),(R Z5100 u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2573 113),Z5844,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,(R Z6466 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z6664,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4712,Z7682,(R u15 Z765 15)⟩,⟨Z2109,(R Z5296 u20 20),Z2109,Z2109⟩,⟨(R u127 Z2840 127),Z6042,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R (R Z6903 u82 82) u88 88),(R u1 Z206 1)⟩,⟨Z1135,(R Z4847 u93 93),Z1135,Z1135⟩,⟨(R u108 Z2275 108),(R (R Z5607 u96 96) u126 126),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3018,(R Z6186 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4079 u96 96),(R (R Z7174 u82 82) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,(R Z4965 u126 126),Z1393,Z1393⟩,⟨Z2468,(R (R Z5749 u96 96) u126 126),Z2468,Z2468⟩,⟨(R u63 Z3241 63),Z6338,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4428 u96 96),(R Z7408 u88 88),(R u108 Z595 108)⟩,⟨(R u100 Z1799 100),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R Z5870 u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,Z6540,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z6706,(R u65 Z66 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4751 u20 20) u78 78),Z7766,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2136,Z5440,Z2136,Z2136⟩,⟨Z2874,Z6092,Z2874,Z2874⟩⟩,⟨⟨(R Z268 u22 22),Z3864,(R Z6957 u88 88),(R Z268 u22 22)⟩,⟨Z1202,(R (R (R Z4875 u38 38) u102 102) u126 126),Z1202,Z1202⟩,⟨Z2302,Z5647,Z2302,Z2302⟩,⟨Z3068,(R Z6212 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4154 u38 38) u78 78) u102 102),(R (R Z7214 u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1465,(R (R Z5022 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2520 49),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4498 u93 93),(R Z7522 u88 88),(R u15 Z634 15)⟩,⟨Z1886,(R (R Z5182 u78 78) u126 126),Z1886,Z1886⟩,⟨Z2686,Z5947,Z2686,Z2686⟩,⟨Z3491,Z6567,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R Z6752 u82 82),(R u65 Z117 65)⟩,⟨Z961,(R Z4780 u20 20),Z7839,Z961⟩,⟨Z2167,(R Z5462 u96 96),Z2167,Z2167⟩,⟨Z2912,Z6122,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),Z3976,(R Z7045 u82 82),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4900 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2345,(R (R (R Z5678 u38 38) u93 93) u102 102),Z2345,Z2345⟩,⟨(R u108 Z3109 108),Z6246,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4225 u20 20),(R Z7261 u82 82),(R u90 Z499 90)⟩,⟨(R Z1629 u30 30),(R Z5055 u126 126),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2540 113),Z5817,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6416,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4590 u38 38) u102 102),(R Z7543 u88 88),(R u15 Z727 15)⟩,⟨Z1980,(R (R Z5236 u20 20) u96 96),Z1980,Z1980⟩,⟨(R u49 Z2719 49),Z5984,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3545,Z6594,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6630 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4624,Z7646,(R u79 Z752 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5278 u20 20) u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6022,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨Z179,Z3773,Z6844,Z179⟩,⟨(R Z1046 u22 22),Z4832,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),Z5504,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,Z6162,Z2965,Z2965⟩⟩,⟨⟨Z368,Z4038,Z7136,Z368⟩,⟨Z1366,(R Z4933 u20 20),Z1366,Z1366⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z5735 u96 96),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3189,(R Z6295 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z565,Z4356,(R Z7318 u88 88),Z565⟩,⟨(R Z1763 u102 102),(R Z5125 u78 78),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2595 49),Z5850,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z6478,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z6672,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R Z4734 u20 20),Z7739,(R u79 Z789 79)⟩,⟨Z2115,(R Z5307 u20 20),Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6054,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R (R Z6910 u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z1153,(R Z4853 u96 96),Z1153,Z1153⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5620 u38 38) u102 102),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3035 63),(R Z6198 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4087 u38 38) u102 102),(R Z7198 u82 82),(R u1 Z411 1)⟩,⟨Z1404,(R (R Z4991 u93 93) u96 96),Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R (R Z5789 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z6343,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z602,Z4442,(R Z7470 u104 104),Z602⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5160 u38 38) u78 78) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2668 u36 36),(R Z5887 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,Z6547,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z6713,Z88⟩,⟨Z937,(R Z4761 u78 78),(R Z7778 u104 104),Z937⟩,⟨Z2144,(R Z5446 u93 93),Z2144,Z2144⟩,⟨Z2879,(R Z6102 u82 82),Z2879,Z2879⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3874,Z6979,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4879,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2313,(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),Z2313,Z2313⟩,⟨Z3080,(R Z6223 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z459,(R Z4172 u78 78),(R (R Z7231 u82 82) u104 104),Z459⟩,⟨(R Z1471 u30 30),(R (R Z5026 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z6386 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,(R Z4522 u96 96),(R Z7527 u88 88),Z676⟩,⟨(R Z1894 u38 38),(R Z5190 u78 78),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2690 100),Z5959,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3498,Z6572,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z6767,(R u65 Z128 65)⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨Z2172,(R (R Z5475 u38 38) u102 102),Z2172,Z2172⟩,⟨(R u49 Z2921 49),Z6134,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,(R Z7083 u88 88),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4904 u20 20) u78 78),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2351,(R Z5705 u93 93),Z2351,Z2351⟩,⟨(R u108 Z3116 108),Z6258,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z512,(R Z4230 u20 20),(R (R Z7275 u82 82) u104 104),Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5064 u20 20) u38 38) u78 78) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5822 u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z6426,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4596 u38 38) u102 102),(R (R Z7549 u88 88) u104 104),(R u15 Z732 15)⟩,⟨Z2001,(R Z5244 u20 20),Z2001,Z2001⟩,⟨(R u113 Z2732 113),Z5994,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,Z6599,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z6642 u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4657,(R Z7653 u104 104),(R u79 Z757 79)⟩,⟨Z2083,(R (R (R Z5282 u20 20) u38 38) u102 102),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6028,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z183 100),Z3795,(R Z6866 u104 104),(R u100 Z183 100)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z4837 u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u108 Z2219 108),(R Z5508 u126 126),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2989 u26 26),Z6168,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z375,(R Z4052 u78 78),(R Z7155 u104 104),Z375⟩,⟨Z1375,Z4953,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5739 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3199 u30 30),Z6311,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z579,Z4361,Z7361,Z579⟩,⟨Z1785,(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),Z1785,Z1785⟩,⟨(R u49 Z2606 49),Z5854,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z6486,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z6694,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4740 u96 96),(R Z7750 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2122,(R (R Z5311 u20 20) u126 126),Z2122,Z2122⟩,⟨Z2859,Z6067,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3843,Z6922,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R Z4858 u96 96) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2284 108),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3049 127),(R Z6202 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4112,(R (R Z7205 u82 82) u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1423 90),(R Z5004 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2493 108),(R (R Z5793 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3253 127),(R Z6362 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z608,Z4456,(R Z7502 u88 88),Z608⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5915,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,Z6727,(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R Z4766 u78 78),(R Z7819 u104 104),(R Z941 u20 20)⟩,⟨Z2154,(R Z5451 u93 93),Z2154,Z2154⟩,⟨Z2886,Z6108,Z2886,Z2886⟩⟩,⟨⟨Z300,Z3880,Z6997,Z300⟩,⟨(R Z1256 u26 26),Z4885,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2328,(R (R Z5660 u93 93) u96 96),Z2328,Z2328⟩,⟨Z3093,(R Z6230 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z472,(R Z4194 u20 20),(R (R Z7250 u82 82) u104 104),Z472⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5035 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6391 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,(R Z4544 u96 96),(R (R Z7532 u88 88) u104 104),Z689⟩,⟨Z1912,(R (R Z5210 u20 20) u93 93),Z1912,Z1912⟩,⟨Z2695,Z5966,Z2695,Z2695⟩,⟨Z3517,Z6579,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3746,(R Z6798 u88 88),Z141⟩,⟨Z1006,Z4805,Z1006,Z1006⟩,⟨(R u108 Z2176 108),(R (R (R Z5480 u38 38) u102 102) u126 126),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2930 49),Z6139,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4002 u93 93),(R Z7091 u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1330 90),(R (R (R Z4912 u38 38) u78 78) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2358,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3125 63),(R Z6266 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4242 u20 20),(R Z7282 u82 82),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5070 u20 20) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z5829,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z6440,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4604 u38 38) u102 102),(R Z7554 u88 88),(R u15 Z738 15)⟩,⟨Z2016,(R (R (R (R Z5249 u20 20) u38 38) u93 93) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z5999,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z6607,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,Z6619,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R Z4611 u38 38) u102 102),(R Z7565 u88 88),(R u79 Z744 79)⟩,⟨(R Z2027 u104 104),(R (R Z5260 u20 20) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2774 u38 38),Z6008,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3761,(R Z6804 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1020 u82 82),Z4811,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2182,(R Z5487 u126 126),Z2182,Z2182⟩,⟨(R u113 Z2947 113),Z6148,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,(R (R Z4016 u38 38) u102 102),(R Z7111 u104 104),Z354⟩,⟨Z1344,(R (R Z4920 u78 78) u126 126),Z1344,Z1344⟩,⟨(R Z2369 u38 38),(R Z5725 u96 96),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3140 63),Z6282,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4325 u96 96),(R Z7291 u82 82),(R u79 Z544 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5095 u78 78),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2569 113),Z5839,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,Z6458,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z6660,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4696,(R Z7671 u104 104),(R u15 Z762 15)⟩,⟨Z2104,(R Z5290 u20 20),Z2104,Z2104⟩,⟨Z2829,(R Z6036 u82 82),Z2829,Z2829⟩⟩,⟨⟨Z194,Z3811,(R Z6884 u82 82),Z194⟩,⟨Z1129,(R Z4844 u93 93),Z1129,Z1129⟩,⟨(R u108 Z2269 108),(R Z5601 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u90 Z3007 90),(R (R Z6178 u82 82) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4072,Z7169,(R Z400 u88 88)⟩,⟨Z1389,Z4962,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5745 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6326,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4425 u96 96),(R Z7401 u88 88),(R Z590 u44 44)⟩,⟨(R u100 Z1796 100),(R (R Z5144 u78 78) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2624 113),(R Z5865 u126 126),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,Z6536,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z6702,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4748,Z7756,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2133,Z5436,Z2133,Z2133⟩,⟨Z2871,Z6088,Z2871,Z2871⟩⟩,⟨⟨Z244,Z3860,(R (R Z6952 u88 88) u104 104),Z244⟩,⟨Z1190,(R (R Z4872 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2295,Z5639,Z2295,Z2295⟩,⟨(R u127 Z3061 127),(R (R Z6208 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4144 u78 78) u93 93),(R (R Z7211 u82 82) u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1435 90),(R Z5010 u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2514 49),(R (R Z5798 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z6371 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4470 u93 93) u96 96),(R Z7509 u88 88),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5175 u78 78),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2682,Z5939,Z2682,Z2682⟩,⟨Z3467,Z6563,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z6744,(R u1 Z104 1)⟩,⟨Z952,(R (R Z4773 u20 20) u96 96),(R Z7829 u104 104),Z952⟩,⟨(R u108 Z2164 108),(R Z5457 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6116 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z314 15),Z3886,(R Z7038 u82 82),(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R Z4893 u126 126),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2342,(R (R (R Z5674 u38 38) u93 93) u102 102),Z2342,Z2342⟩,⟨(R u108 Z3100 108),(R Z6240 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7256 u82 82),(R Z484 u26 26)⟩,⟨Z1624,Z5051,Z1624,Z1624⟩,⟨(R u113 Z2536 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z6411,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4550 u96 96) u126 126),(R Z7538 u88 88),(R Z696 u30 30)⟩,⟨Z1923,(R Z5219 u20 20),Z1923,Z1923⟩,⟨(R u49 Z2712 49),Z5978,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,Z6590,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z6624,(R u1 Z15 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4618 u38 38) u102 102) u126 126),(R Z7617 u104 104),(R u79 Z748 79)⟩,⟨Z2039,(R (R Z5266 u20 20) u96 96),Z2039,Z2039⟩,⟨(R (R Z2779 u22 22) u38 38),Z6018,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u100 Z174 100),Z3765,(R Z6822 u104 104),(R u100 Z174 100)⟩,⟨Z1037,(R (R Z4829 u38 38) u102 102),Z1037,Z1037⟩,⟨Z2204,Z5496,Z2204,Z2204⟩,⟨(R u113 Z2956 113),Z6158,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z365,Z4028,Z7131,Z365⟩,⟨Z1361,(R (R (R Z4928 u20 20) u38 38) u102 102),Z1361,Z1361⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5732 u96 96),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3182,Z6290,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4334 u38 38) u102 102),(R Z7311 u88 88),(R u79 Z556 79)⟩,⟨(R Z1737 u38 38),(R (R Z5116 u78 78) u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2575 113),Z5847,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z6467 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z6666,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4722,Z7684,(R u15 Z766 15)⟩,⟨Z2110,(R (R Z5297 u20 20) u126 126),Z2110,Z2110⟩,⟨(R u127 Z2841 127),(R Z6046 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3820,(R Z6905 u82 82),(R u1 Z211 1)⟩,⟨Z1136,(R (R (R Z4850 u38 38) u96 96) u102 102),Z1136,Z1136⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5617 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3024 63),(R Z6194 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4080 u96 96),(R (R Z7181 u82 82) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1394,(R Z4980 u96 96),Z1394,Z1394⟩,⟨Z2469,(R Z5750 u96 96),Z2469,Z2469⟩,⟨(R u63 Z3242 63),Z6339,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z599,(R (R Z4434 u38 38) u102 102),(R Z7416 u104 104),Z599⟩,⟨(R u100 Z1800 100),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),(R Z5871 u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3439,(R Z6542 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,Z6707,(R u65 Z68 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4753 u78 78),Z7767,(R (R Z887 u20 20) u22 22)⟩,⟨Z2141,(R Z5442 u126 126),Z2141,Z2141⟩,⟨Z2875,Z6094,Z2875,Z2875⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z6958 u88 88),(R Z269 u38 38)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4876,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2303,(R Z5649 u126 126),Z2303,Z2303⟩,⟨Z3071,(R Z6219 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4156 u38 38) u78 78) u102 102),(R Z7219 u82 82),(R u65 Z450 65)⟩,⟨(R Z1468 u30 30),(R (R Z5023 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6378 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z7523 u88 88),(R u79 Z657 79)⟩,⟨Z1887,(R Z5183 u78 78),Z1887,Z1887⟩,⟨(R u100 Z2687 100),Z5954,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3493,Z6568,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z6754 u82 82),(R u65 Z118 65)⟩,⟨Z964,(R Z4781 u20 20),Z7849,Z964⟩,⟨Z2169,(R (R Z5463 u96 96) u126 126),Z2169,Z2169⟩,⟨(R u49 Z2914 49),Z6130,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3978 u78 78),(R (R Z7046 u82 82) u104 104),(R u15 Z320 15)⟩,⟨(R u90 Z1317 90),Z4901,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2347,(R Z5683 u93 93),Z2347,Z2347⟩,⟨(R u108 Z3111 108),Z6248,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4226 u20 20),(R Z7271 u82 82),(R u90 Z501 90)⟩,⟨(R Z1630 u30 30),(R (R Z5058 u20 20) u78 78),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2541,Z5818,Z2541,Z2541⟩,⟨Z3317,Z6418,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4592 u38 38) u102 102),(R Z7545 u88 88),(R u15 Z728 15)⟩,⟨Z1983,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1983,Z1983⟩,⟨Z2724,Z5990,Z2724,Z2724⟩,⟨Z3546,Z6595,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z6632 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4634,Z7648,(R u79 Z753 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5279 u20 20) u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2806,Z6023,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z180 100),Z3774,Z6846,(R u100 Z180 100)⟩,⟨(R u86 Z1052 86),Z4834,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2214 u44 44),(R Z5505 u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2966,Z6163,Z2966,Z2966⟩⟩,⟨⟨Z369,Z4040,Z7144,Z369⟩,⟨Z1369,(R Z4934 u20 20),Z1369,Z1369⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5736 u96 96),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3191,Z6298,Z3191,Z3191⟩⟩,⟨⟨Z567,Z4357,(R Z7319 u88 88),Z567⟩,⟨Z1765,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z5851 u126 126),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,Z6480,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z6690,(R u1 Z38 1)⟩,⟨(R u79 Z791 79),Z4736,Z7740,(R u79 Z791 79)⟩,⟨Z2116,(R Z5308 u20 20),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6062,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R Z6913 u82 82),(R u65 Z225 65)⟩,⟨Z1154,(R Z4855 u96 96),Z1154,Z1154⟩,⟨(R u108 Z2280 108),(R (R Z5621 u38 38) u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3036 63),(R Z6199 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4088 u38 38) u102 102),(R Z7201 u82 82),(R u1 Z414 1)⟩,⟨Z1413,(R (R (R Z4993 u38 38) u93 93) u102 102),Z1413,Z1413⟩,⟨Z2478,(R (R Z5790 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z6346,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4446,(R Z7491 u88 88),(R u108 Z604 108)⟩,⟨(R u100 Z1847 100),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2669 u20 20),Z5890,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3455,Z6548,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R Z6714 u82 82),(R u1 Z89 1)⟩,⟨(R Z938 u20 20),(R Z4763 u78 78),Z7792,(R Z938 u20 20)⟩,⟨Z2145,(R Z5447 u93 93),Z2145,Z2145⟩,⟨Z2880,(R Z6103 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z276 86),Z3875,Z6992,(R u86 Z276 86)⟩,⟨Z1235,Z4881,Z1235,Z1235⟩,⟨Z2318,(R (R Z5655 u93 93) u96 96),Z2318,Z2318⟩,⟨Z3082,(R Z6224 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z460,(R Z4176 u78 78),(R Z7234 u82 82),Z460⟩,⟨Z1553,(R (R Z5027 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2528 113),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6387 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z678,(R Z4538 u96 96),(R Z7528 u88 88),Z678⟩,⟨(R Z1896 u38 38),(R (R Z5191 u78 78) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2691,Z5960,Z2691,Z2691⟩,⟨Z3500,(R Z6574 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R Z6794 u88 88),(R u65 Z129 65)⟩,⟨Z969,(R Z4801 u93 93),Z969,Z969⟩,⟨(R u108 Z2173 108),(R (R Z5477 u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u49 Z2926 49),Z6135,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3992,(R Z7085 u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),(R Z4906 u78 78),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2352,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2352,Z2352⟩,⟨(R u108 Z3117 108),Z6260,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4232 u20 20),(R (R Z7276 u82 82) u104 104),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5066 u20 20) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z5824,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,Z6434,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4598 u38 38) u102 102),(R (R Z7550 u88 88) u104 104),(R u15 Z734 15)⟩,⟨Z2002,(R Z5245 u20 20),Z2002,Z2002⟩,⟨(R u113 Z2733 113),Z5995,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,Z6600,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6644 u104 104),(R u65 Z25 65)⟩,⟨Z758,Z4658,Z7656,Z758⟩,⟨Z2084,(R (R (R Z5283 u20 20) u38 38) u102 102),Z2084,Z2084⟩,⟨(R u63 Z2820 63),Z6030,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3799,(R Z6867 u104 104),(R u100 Z185 100)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z4838 u93 93) u96 96),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u108 Z2223 108),(R (R Z5587 u93 93) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2990 u26 26),(R Z6170 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z377,(R Z4054 u20 20),(R Z7156 u104 104),Z377⟩,⟨Z1376,(R Z4954 u93 93),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5740 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3200 u30 30),Z6314,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z586,Z4362,(R Z7363 u104 104),Z586⟩,⟨(R Z1786 u36 36),(R (R Z5140 u78 78) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),Z5855,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z6487,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z6695,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4742 u38 38) u102 102),(R Z7751 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2125,(R (R Z5312 u20 20) u126 126),Z2125,Z2125⟩,⟨Z2860,Z6068,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3847,Z6936,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R Z4868 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5625,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3050 127),(R Z6203 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4116,(R (R Z7206 u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1424 90),(R Z5005 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2504 u104 104),(R (R Z5794 u38 38) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6363 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4458,(R Z7503 u88 88),(R u108 Z609 108)⟩,⟨(R u100 Z1854 100),(R Z5165 u78 78),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5918,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3462,Z6558,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R Z6731 u82 82),(R u1 Z100 1)⟩,⟨Z948,(R (R Z4767 u78 78) u126 126),(R Z7820 u104 104),Z948⟩,⟨Z2155,(R Z5452 u93 93),Z2155,Z2155⟩,⟨Z2896,Z6110,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z7000,(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),Z4886,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,(R (R Z5661 u93 93) u96 96),Z2330,Z2330⟩,⟨(R Z3094 u44 44),(R Z6231 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z474,(R Z4204 u20 20),(R Z7251 u82 82),Z474⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5039,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R Z6395 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4545 u96 96),(R Z7533 u88 88),(R Z692 u30 30)⟩,⟨(R Z1918 u102 102),(R (R Z5211 u20 20) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z5968,Z2700,Z2700⟩,⟨Z3519,Z6580,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3756,(R (R Z6799 u88 88) u104 104),(R Z162 u20 20)⟩,⟨Z1016,Z4806,Z1016,Z1016⟩,⟨(R u108 Z2177 108),Z5481,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2932 49),Z6140,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4004 u93 93),(R Z7092 u88 88),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4916 u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2360,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3126 63),Z6270,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4244 u20 20),(R Z7287 u82 82),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5090 u78 78) u93 93),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z5830,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6442,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4606 u38 38) u102 102),(R Z7556 u88 88),(R u15 Z739 15)⟩,⟨Z2019,(R (R Z5251 u20 20) u93 93),Z2019,Z2019⟩,⟨(R u113 Z2745 113),Z6000,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z6608,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32949 ok32949)
