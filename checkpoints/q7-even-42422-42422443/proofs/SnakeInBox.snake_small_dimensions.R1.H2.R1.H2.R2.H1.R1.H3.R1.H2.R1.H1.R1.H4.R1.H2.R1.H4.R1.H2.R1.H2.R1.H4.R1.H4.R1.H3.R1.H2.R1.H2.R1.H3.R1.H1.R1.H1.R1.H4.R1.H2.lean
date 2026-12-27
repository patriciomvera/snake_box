import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s17908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080977171206242382) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 16375513183) (lf 57728185999397) (lf 57728185999397)) (lf 1810525) (lf 8658034753)) (node (node (lf 9814001136677396004875) (lf 1134992876326158364) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 1499191) (lf 7748515291257270468616) (lf 1499191) (lf 1499191)) (lf 7986798631) (lf 3277107)) (node (node (lf 10182981046451145187332) (lf 105565330604086) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 864795044787617948) (lf 6936741474914936373286) (lf 864795044787617948) (lf 864795044787617948)) (lf 16175194347) (lf 3228009)) (node (node (lf 86441664369572614215221262) (lf 738665112055087112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 120959433146436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 66528306077753) (lf 837759151358033948))) (node (node (node (lf 1597579) (lf 79170474541072) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 945866978798223434) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 778319) (lf 3178761)) (node (node (lf 1286289) (lf 9297996768450533867548) (lf 1286289) (lf 1286289)) (node (lf 1515577) (lf 111060607123476) (lf 1515577) (lf 1515577)) (lf 13282196226605860028456) (lf 3473729)) (node (node (lf 10330320810210796666888) (lf 13825114190) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705601592) (lf 7453331373773036159014) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13577380161132323242064) (lf 3424633)) (node (node (lf 10805813393) (lf 9932890132) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 15570108496) (lf 1695823) (lf 1695823)) (lf 16846119099) (lf 10939433000))) (node (node (node (lf 1613957) (lf 1134986279257047056) (lf 1613957) (lf 1613957)) (node (lf 12684992677) (lf 8117233999950018412552) (lf 12684992677) (lf 12684992677)) (lf 1990887) (lf 3375385)) (node (node (lf 11745222795) (lf 12482723880) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 9002956945263654748180) (lf 33539064487979) (lf 33539064487979)) (lf 15772246187) (lf 3244363)) (node (node (lf 14698111123) (lf 16107110512) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 129753781469226) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 3506559)) (node (node (lf 10773348923201055662114) (lf 990882084351082532) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 102158438020456222141603906) (lf 8117513249515194957880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141304224719037) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 14630469656) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 97865662087176) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852564549) (lf 3227941)) (node (node (lf 82814444134824463330082835) (lf 11543412780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738222026797) (lf 120957285662756) (lf 35738222026797) (lf 35738222026797)) (lf 139104396091621) (lf 3359067)) (node (node (lf 14832378013) (lf 981897974504931406) (lf 14832378013) (lf 14832378013)) (node (lf 15503843527) (lf 127555697705016) (lf 15503843527) (lf 15503843527)) (lf 13724936103172250566740) (lf 89619862323216)) (node (node (lf 88859811120682653817520134) (lf 12617244732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 64327672045589) (lf 909407) (lf 864793393975787578)))) (node (node (node (node (lf 155655) (lf 119857706909780) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 990896933328093234) (lf 1400875) (lf 1400875)) (lf 68725718556701) (lf 17249050817)) (node (node (lf 1663115) (lf 102265050841116) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 9003001974662858768392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577798375) (lf 3473719)) (node (node (lf 10000416900) (lf 105565599039546) (lf 10000416900) (lf 10000416900)) (node (lf 1135011022429847708) (lf 103365233573926) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16040943823) (lf 3244397)) (node (node (lf 1269911) (lf 891817738707189768) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 13288210502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13872496543863466164280) (lf 89620667334684))) (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 990907373118521426) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 843877) (lf 3440907)) (node (node (lf 774704907479498884) (lf 927827290917290012) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 66524279136297) (lf 127553281785876) (lf 66524279136297) (lf 66524279136297)) (lf 1925227) (lf 3178821)) (node (node (lf 10330428900450345582600) (lf 138552290541646) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106115557171361) (lf 8707745999584586399782) (lf 106115557171361) (lf 106115557171361)) (lf 1153054011731837160) (lf 3187075)) (node (node (lf 1319057) (lf 891794096455729172) (lf 1319057) (lf 1319057)) (node (lf 100949364644899552838074382) (lf 127557442535506) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727329366109) (lf 131948912074792))) (node (node (node (lf 1105927) (lf 327704) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 6789140484234552836104) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1925283) (lf 3244315)) (node (node (lf 7600842263877932630150) (lf 983080) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 6936723459416915230756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129722712109) (lf 3178833)) (node (node (lf 1286173) (lf 9298023806540972556346) (lf 1286173) (lf 1286173)) (node (lf 1459221260487139394) (lf 101167015591986) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16577880275) (lf 119857706909763)) (node (node (lf 94569074278532) (lf 12819185706) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860928987282) (lf 9003002007648207601732) (lf 119860928987282) (lf 119860928987282)) (lf 139104664395965) (lf 688195))) (node (node (node (lf 22541129293831) (lf 113255335444504) (lf 22541129293831) (lf 22541129293831)) (node (lf 11289920815357227327522) (lf 108860778528776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 16443580645) (lf 3162407)) (node (node (lf 14161191059) (lf 819749695819005996) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 6936804524210208047140) (lf 68723570860077) (lf 68723570860077)) (lf 16175177901) (lf 3277149)) (node (node (lf 14832607389) (lf 1135020364117508174) (lf 14832607389) (lf 14832607389)) (node (lf 13356277897) (lf 108864268189756) (lf 13356277897) (lf 13356277897)) (lf 16443654372) (lf 107213926793240)) (node (node (lf 819750800901554310) (lf 13288333382) (lf 819750800901554310) (lf 819750800901554310)) (lf 12618104422856248573974) (lf 2105583) (lf 981886984287633466)))) (node (node (node (node (lf 1204357) (lf 131952334995542) (lf 1204357) (lf 1204357)) (node (lf 32438613270539) (lf 990899676537126980) (lf 32438613270539) (lf 32438613270539)) (lf 16980353243) (lf 3162371)) (node (node (lf 10537279627) (lf 10469687324) (lf 10537279627) (lf 10537279627)) (node (lf 101717107859607) (lf 8117306064141126238228) (lf 101717107859607) (lf 101717107859607)) (lf 16577781959) (lf 3391803)) (node (node (lf 3691192343) (lf 138550948364346) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 11140726822) (lf 516151) (lf 516151)) (lf 16040714415) (lf 3457393)) (node (node (lf 855771900466610318) (lf 105012487913480) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15906611403) (lf 134153707094086) (lf 15906611403) (lf 15906611403)) (lf 8389615675) (lf 1080953531236483100))) (node (node (node (lf 2483200005) (lf 9664659472) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 1044956066809110620) (lf 59927477723179) (lf 59927477723179)) (lf 942187) (lf 3457297)) (node (node (lf 5301739535) (lf 1134992876326518812) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 8117414150532183326740) (lf 66524816023577) (lf 66524816023577)) (lf 8255266859) (lf 3293509)) (node (node (lf 6107127819) (lf 983124) (lf 6107127819) (lf 6107127819)) (node (lf 9445602264933595545760) (lf 103365502009386) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140753663541480) (lf 3416479)) (node (node (lf 319523) (lf 1062954525352886292) (lf 319523) (lf 319523)) (node (lf 130855776862350) (lf 129757136912476) (lf 130855776862350) (lf 130855776862350)) (lf 114852675792889672658419804) (lf 819749701120606252))) (node (node (node (lf 4764917767) (lf 864785690750451736) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 91268592222216) (lf 61026049777679) (lf 61026049777679)) (lf 1876069) (lf 3490077)) (node (node (lf 9731956873) (lf 1080977167783411752) (lf 9731956873) (lf 9731956873)) (node (lf 103916399583387) (lf 97867541135396) (lf 103916399583387) (lf 103916399583387)) (lf 110016824881924623630630956) (lf 3342673)) (node (node (lf 10478164998020239958042) (lf 9298086860234290741312) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11953940565910645915652) (lf 129754318340146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16309182643) (lf 774708755769425936)) (node (node (lf 1368103) (lf 945860936517435434) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 1098999263142838352) (lf 51132995625029) (lf 51132995625029)) (lf 9445872513899808129212) (lf 1597560))) (node (node (node (lf 9740061028098481635332) (lf 131948912214040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133603213631667) (lf 120955406614536) (lf 133603213631667) (lf 133603213631667)) (lf 15906676901) (lf 3326251)) (node (node (lf 14161240211) (lf 864785694508711980) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 8560172045895129923620) (lf 68723839311901) (lf 68723839311901)) (lf 9298240007368016167084) (lf 3260771)) (node (node (lf 270351) (lf 119854821228628) (lf 270351) (lf 270351)) (node (lf 1908933) (lf 120958896275516) (lf 1908933) (lf 1908933)) (lf 8121147507) (lf 105564055535640)) (node (node (lf 8486322024707295297670) (lf 14093639762) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 67626072694811) (lf 2023663) (lf 927847087293972544)))) (node (node (node (node (lf 1204359) (lf 138549404860536) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 945864779774967878) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1810589) (lf 3285391)) (node (node (lf 10537279621) (lf 138548935098396) (lf 10537279621) (lf 10537279621)) (node (lf 9076653869361651925158) (lf 101165002326036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642281) (lf 3350935)) (node (node (lf 12282159239) (lf 119859653066816) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 129753513033766) (lf 1564855) (lf 1564855)) (lf 62129856946257) (lf 3277173)) (node (node (lf 4362346525) (lf 738671709124853780) (lf 4362346525) (lf 4362346525)) (node (lf 1810629) (lf 129755928952906) (lf 1810629) (lf 1810629)) (lf 16980599003) (lf 100066497314856))) (node (node (node (lf 10000343173) (lf 9298023783451228373008) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 6051198663690790535176) (lf 11611234469) (lf 11611234469)) (lf 1990885) (lf 3490067)) (node (node (lf 9731956875) (lf 94563637493800) (lf 9731956875) (lf 9731956875)) (node (lf 1515702) (lf 945837291111841812) (lf 1515702) (lf 1515702)) (lf 15906726059) (lf 3227975)) (node (node (lf 10537361547) (lf 983126) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 11409162282) (lf 581699) (lf 581699)) (lf 7852679251) (lf 3359103)) (node (node (lf 1368227) (lf 11006631972) (lf 1368227) (lf 1368227)) (node (lf 1513271052884099088) (lf 134156257230956) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139105067245805) (lf 981879287706239020))) (node (node (node (lf 11208302727) (lf 12885426200) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 7305658325498614562824) (lf 131403384971431) (lf 131403384971431)) (lf 7047258149) (lf 3490079)) (node (node (lf 3422724115) (lf 138546787287080) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 108862657576996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429788193594314358828) (lf 3408215)) (node (node (lf 14832345243) (lf 9298239982621621616704) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504854511682) (lf 111063023042616) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 68727597867093) (lf 864780748316999696)) (node (node (lf 56628540153895) (lf 1098983323848310826) (lf 56628540153895) (lf 56628540153895)) (lf 46734814781461) (lf 1056863) (lf 927841589735833654))) (node (node (node (lf 2885804043) (lf 10469310492) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376620322978) (lf 6936804508817045258248) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7449944167) (lf 3359023)) (node (node (lf 46731190542357) (lf 11677925422) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021021) (lf 9003001990056021557284) (lf 139100906021021) (lf 139100906021021)) (lf 7584211023) (lf 3506535)) (node (node (lf 516123) (lf 1135026961187029078) (lf 516123) (lf 516123)) (node (lf 1663051) (lf 108864805060676) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 774708756574732316)) (node (node (lf 31338833174537) (lf 15570108511) (lf 31338833174537) (lf 31338833174537)) (lf 1126020867820241098) (lf 8658067577) (lf 1135012670153392192))))) (node (node (node (node (node (lf 90117) (lf 113260637388878) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 860288695843356722) (lf 57727112224777) (lf 57727112224777)) (lf 68725718605909) (lf 8657969217)) (node (node (lf 1171595) (lf 94568469331996) (lf 1171595) (lf 1171595)) (node (lf 65424633258023) (lf 9002893888271801679880) (lf 65424633258023) (lf 65424633258023)) (lf 6912794663) (lf 3326259)) (node (node (lf 85771907383428) (lf 12214501430) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898730668) (lf 8707628905994274553894) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16175194343) (lf 3309929)) (node (node (lf 1319067) (lf 860280996443275272) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 127556503011396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13872528070710259515496) (lf 864780749122306076))) (node (node (node (lf 1335443) (lf 1134986279256260624) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810658) (lf 990902975072010314) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 2105565) (lf 3211529)) (node (node (lf 1417361) (lf 864776895999770652) (lf 1417361) (lf 1417361)) (node (lf 35737953558569) (lf 9932767252) (lf 35737953558569) (lf 35737953558569)) (lf 16175145191) (lf 3506497)) (node (node (lf 10330428900450345598996) (lf 13825130574) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788228421268288241696) (lf 8117414160427787976742) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13577380161132323209296) (lf 3449251)) (node (node (lf 12953329821) (lf 860285395295158292) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139655) (lf 15838576720) (lf 44535523139655) (lf 44535523139655)) (lf 2072701) (lf 10939449384))) (node (node (node (lf 11074183301) (lf 10469212184) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 9002677715489687502856) (lf 130304812884133) (lf 130304812884133)) (lf 1892515) (lf 3424537)) (node (node (lf 11745222791) (lf 12885426216) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232307) (lf 9003001981259928535060) (lf 67624059232307) (lf 67624059232307)) (lf 9224444023324234301610) (lf 3359055)) (node (node (lf 12550627467) (lf 138554572243056) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 134151828045866) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 1044925280483532836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438002440724053245970) (lf 8117513251714218213436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 141304224653501) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 16107044888) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 101164197019656) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852564517) (lf 3260709)) (node (node (lf 10134659219) (lf 11543707692) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 127554355527716) (lf 35738222026781) (lf 35738222026781)) (lf 16175177957) (lf 3391835)) (node (node (lf 12684861589) (lf 1080977167783477326) (lf 12684861589) (lf 12684861589)) (node (lf 1035941177349128326) (lf 129754720993336) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 138554908754148) (lf 1134996725959720976)) (node (node (lf 88859811120685952352403462) (lf 13154902084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 64327135043605) (lf 115457138689183988937637950) (lf 927843788759089210)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952334995540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 1062954527366152242) (lf 32438747504683) (lf 32438747504683)) (lf 1567320846287716436) (lf 2105585)) (node (node (lf 11476787339) (lf 105563585773596) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 90169885884436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257831) (lf 3506487)) (node (node (lf 85771907383428) (lf 12482936890) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898615964) (lf 107763280150566) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16040943791) (lf 3309933)) (node (node (lf 1269903) (lf 891787499385962504) (lf 1269903) (lf 1269903)) (node (lf 14832722117) (lf 120959567364166) (lf 14832722117) (lf 14832722117)) (lf 13872528070710259417144) (lf 85767544659996))) (node (node (node (lf 1409359877) (lf 9664364560) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1062964973599031378) (lf 1417261) (lf 1417261)) (lf 876645) (lf 3375377)) (node (node (lf 1171471) (lf 85767679016988) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 129752305074196) (lf 66524279136281) (lf 66524279136281)) (lf 7449976939) (lf 3195205)) (node (node (lf 1269787) (lf 704596) (lf 1269787) (lf 1269787)) (node (lf 141300197728441) (lf 8707773021182350671910) (lf 141300197728441) (lf 141300197728441)) (lf 1153054011731837160) (lf 3219847)) (node (node (lf 1581217) (lf 909808494965243924) (lf 1581217) (lf 1581217)) (node (lf 130855776895174) (lf 129756465823826) (lf 130855776895174) (lf 130855776895174)) (lf 68727329366077) (lf 10939727912))) (node (node (node (lf 1006706695) (lf 5637472280) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 6936714436824497684488) (lf 1433647) (lf 1433647)) (lf 1990851) (lf 3375389)) (node (node (lf 1187857) (lf 16912449576) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 8560036937906308562980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68727060930661) (lf 3211601)) (node (node (lf 51131384569877) (lf 102262635135034) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459212463387459588) (lf 103366038880306) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16577880243) (lf 89619861536784)) (node (node (lf 125355869642914) (lf 11409285162) (lf 125355869642914) (lf 125355869642914)) (node (lf 133055068520594) (lf 8707908145663846449220) (lf 133055068520594) (lf 133055068520594)) (lf 139104127525053) (lf 1597524))) (node (node (node (lf 13745036271621) (lf 113255469662232) (lf 13745036271621) (lf 13745036271621)) (node (lf 11289920813158002606098) (lf 111059801817096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 15638241445) (lf 3326247)) (node (node (lf 12013723795) (lf 819749698234925100) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 8560118002699601379364) (lf 68723570860061) (lf 68723570860061)) (lf 16980484325) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 119852807929940) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1908935) (lf 111063291478076) (lf 1908935) (lf 1908935)) (lf 138554908754148) (lf 286744)) (node (node (lf 1035927981531652258) (lf 13556768842) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1794139) (lf 2056439) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 138549404860502) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1062957271447494724) (lf 58827831877675) (lf 58827831877675)) (lf 14832853149) (lf 3187075)) (node (node (lf 11611021451) (lf 119857237147676) (lf 11611021451) (lf 11611021451)) (node (lf 135802102669479) (lf 9002749779680795328532) (lf 135802102669479) (lf 135802102669479)) (lf 16577781927) (lf 3440955)) (node (node (lf 5838675991) (lf 113262583201856) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 115459861659686) (lf 516143) (lf 516143)) (lf 8855513644349823500462) (lf 3482023)) (node (node (lf 1318945) (lf 990866691188293640) (lf 1318945) (lf 1318945)) (node (lf 1810635) (lf 13556645962) (lf 1810635) (lf 1810635)) (lf 8255135803) (lf 1134996726765027356))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 1062970465587028060) (lf 59927477723173) (lf 59927477723173)) (lf 106994141370981130044981282) (lf 3490065)) (node (node (lf 5301723147) (lf 981870486714236956) (lf 5301723147) (lf 5301723147)) (node (lf 66524279021593) (lf 7748515297854340235284) (lf 66524279021593) (lf 66524279021593)) (lf 7181262891) (lf 3342661)) (node (node (lf 6107389979) (lf 16912449620) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 107763548586026) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 140753663525096) (lf 3441021)) (node (node (lf 352291) (lf 1062930883168428052) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 134155183489116) (lf 62127843434513) (lf 62127843434513)) (lf 114852675792889672658419772) (lf 837764099630121004))) (node (node (node (lf 4765048839) (lf 94566053412888) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 6789149491433807593480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7315726437) (lf 3522845)) (node (node (lf 10805715081) (lf 119852807913512) (lf 10805715081) (lf 10805715081)) (node (lf 138001394393259) (lf 101166076067876) (lf 138001394393259) (lf 138001394393259)) (lf 13429734148749317144620) (lf 3162451)) (node (node (lf 10537361557) (lf 105561170018368) (lf 10537361557) (lf 10537361557)) (node (lf 1876165) (lf 103366441533496) (lf 1876165) (lf 1876165)) (lf 9224480056519836713138) (lf 10939924496)) (node (node (lf 30239724216359) (lf 990896932791222314) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045651) (lf 9003002015344788996178) (lf 64327672045651) (lf 64327672045651)) (lf 9335178535360133824700) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 8053751832) (lf 9731907719) (lf 9731907719)) (node (lf 133602945163411) (lf 127552476479496) (lf 133602945163411) (lf 133602945163411)) (lf 16443547845) (lf 3375405)) (node (node (lf 14161436819) (lf 1135001672419541036) (lf 14161436819) (lf 14161436819)) (node (lf 68723570745373) (lf 8707745998485074772004) (lf 68723570745373) (lf 68723570745373)) (lf 1957999) (lf 3309923)) (node (node (lf 778273) (lf 131949449314388) (lf 778273) (lf 778273)) (node (lf 1613961) (lf 127555966140476) (lf 1613961) (lf 1613961)) (lf 8121147495) (lf 113260637044760)) (node (node (lf 31338833174565) (lf 14765514844) (lf 31338833174565) (lf 31338833174565)) (lf 104576584825608357357961242) (lf 1958079) (lf 105564055699520)))) (node (node (node (node (lf 1335431) (lf 702640708586242064) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 990900776048754758) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 16980353181) (lf 3293443)) (node (node (lf 11611021445) (lf 7084387479601361141788) (lf 11611021445) (lf 11611021445)) (node (lf 9076653869361651925142) (lf 103364025614356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13282160193960349040680) (lf 3375425)) (node (node (lf 13745439023113) (lf 131954281152576) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 134151559610406) (lf 1564847) (lf 1564847)) (lf 62129722695761) (lf 3309941)) (node (node (lf 2214797329) (lf 747678908379611156) (lf 2214797329) (lf 2214797329)) (node (lf 1941701) (lf 134153975529546) (lf 1941701) (lf 1941701)) (lf 16980598971) (lf 102265520603176))) (node (node (node (lf 11074084997) (lf 79172890951696) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 81372987424776) (lf 130303739125925) (lf 130303739125925)) (lf 1876163) (lf 3277077)) (node (node (lf 9731956871) (lf 95663149137960) (lf 9731956871) (lf 9731956871)) (node (lf 12886417590) (lf 990873288056635412) (lf 12886417590) (lf 12886417590)) (lf 16040943819) (lf 3293511)) (node (node (lf 12550643867) (lf 16912449622) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 115460130095146) (lf 614467) (lf 614467)) (lf 7852679219) (lf 3383707)) (node (node (lf 1400995) (lf 891802892548751396) (lf 1400995) (lf 1400995)) (node (lf 184725470322704) (lf 8560136028093227171896) (lf 184725470322704) (lf 184725470322704)) (lf 139105067245757) (lf 94568939716652))) (node (node (node (lf 13355786375) (lf 13825064984) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 7453232278088559411208) (lf 131403384971407) (lf 131403384971407)) (lf 7852630117) (lf 3522847)) (node (node (lf 5570207763) (lf 7084333445201925619756) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 111061680865316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 139104396091627) (lf 3424599)) (node (node (lf 10805813397) (lf 113255469711438) (lf 10805813397) (lf 10805813397)) (node (lf 12027664488512300269574) (lf 12348686392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13724936103172250681444) (lf 89619862028304)) (node (node (lf 30239724199943) (lf 12819251250) (lf 30239724199943) (lf 30239724199943)) (lf 64327135158293) (lf 1007711) (lf 100066497560630))) (node (node (node (lf 2885902347) (lf 837755296490520604) (lf 2885902347) (lf 2885902347)) (node (lf 1089971177395601554) (lf 8560117987306438590472) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7047274567) (lf 3408175)) (node (node (lf 10182981046451145187346) (lf 819750795330633774) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 139101174472877) (lf 8707908128071660404772) (lf 139101174472877) (lf 139101174472877)) (lf 7584210991) (lf 3539303)) (node (node (lf 778267) (lf 1135039055815114838) (lf 778267) (lf 778267)) (node (lf 58829979639883) (lf 111063828348996) (lf 58829979639883) (lf 58829979639883)) (lf 16577880247) (lf 10940022812)) (node (node (lf 57728185999399) (lf 15839256684) (lf 57728185999399) (lf 57728185999399)) (lf 1126020867820241050) (lf 8658067569) (lf 113260637093966))))) (node (node (node (node (node (lf 155653) (lf 1135020366734786638) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 882810542271004722) (lf 57728185999369) (lf 57728185999369)) (lf 51133398294557) (lf 17249050865)) (node (node (lf 1269899) (lf 774704903452196892) (lf 1269899) (lf 1269899)) (node (lf 65424633258007) (lf 8117513223126915891208) (lf 65424633258007) (lf 65424633258007)) (lf 108203214782563847118569510) (lf 3359031)) (node (node (lf 85771907383428) (lf 12214517814) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898730652) (lf 97867675353126) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16175194319) (lf 3178861)) (node (node (lf 1319063) (lf 12818907144) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 129755526299716) (lf 14698537163) (lf 14698537163)) (lf 113643749955258445950943288) (lf 927831143905607708))) (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1062960575552520266) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1810593) (lf 3293449)) (node (node (lf 1417349) (lf 9298023790048298139676) (lf 1417349) (lf 1417349)) (node (lf 35737953558553) (lf 115458653700116) (lf 35737953558553) (lf 35737953558553)) (lf 16175145189) (lf 3522881)) (node (node (lf 10330428896601853558792) (lf 119860592590926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705601568) (lf 8560136018197622521894) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 132507192107241) (lf 3506553)) (node (node (lf 1319069) (lf 801722103908155412) (lf 1319069) (lf 1319069)) (node (lf 100949364644900102929465358) (lf 16375513168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727732084845) (lf 119857706909736))) (node (node (node (lf 13221666949) (lf 864776894657298456) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 6125057697579801018376) (lf 15906218149) (lf 15906218149)) (lf 1990891) (lf 3490073)) (node (node (lf 13892706439) (lf 688168) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 91270471270436) (lf 32439015923739) (lf 32439015923739)) (lf 1941613) (lf 3457359)) (node (node (lf 14698373275) (lf 16912449656) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 8117414162626811232298) (lf 1728707) (lf 1728707)) (lf 16443662547) (lf 10939293736)) (node (node (lf 10773348921001831055364) (lf 1062939679261450276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020455122562727954) (lf 8117513256112264724548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104664527069) (lf 688163))) (node (node (node (lf 1122313) (lf 983064) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 103363220307976) (lf 1466419) (lf 1466419)) (lf 6778560549) (lf 3309861)) (node (node (lf 10403094675) (lf 138550008840236) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 129753378816036) (lf 68723839311931) (lf 68723839311931)) (lf 16980517101) (lf 3490139)) (node (node (lf 14832345237) (lf 113257751429198) (lf 14832345237) (lf 14832345237)) (node (lf 1630405) (lf 134152767569976) (lf 1630405) (lf 1630405)) (lf 138554908754148) (lf 10939072536)) (node (node (lf 100617059360903) (lf 13154115652) (lf 100617059360903) (lf 100617059360903)) (lf 65426780905495) (lf 2105595) (lf 102265520816186)))) (node (node (node (node (lf 1106053) (lf 138546787287075) (lf 1106053) (lf 1106053)) (node (lf 25841543503883) (lf 1098983324385181746) (lf 25841543503883) (lf 25841543503883)) (lf 12839492372788973043740) (lf 17248952513)) (node (node (lf 11476885643) (lf 113260167282716) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 7231862348601457147924) (lf 101717107957927) (lf 101717107957927)) (lf 16040911047) (lf 3522871)) (node (node (lf 10470203524) (lf 131953878499386) (lf 10470203524) (lf 10470203524)) (node (lf 532543) (lf 108862791794726) (lf 532543) (lf 532543)) (lf 16040911055) (lf 3211631)) (node (node (lf 1564827) (lf 909832137216704520) (lf 1564827) (lf 1564827)) (node (lf 15906463941) (lf 127556637229126) (lf 15906463941) (lf 15906463941)) (lf 13872528070710125199416) (lf 89620667351068))) (node (node (node (lf 2483101701) (lf 9664380944) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 1062964968028889170) (lf 33538124898341) (lf 33538124898341)) (lf 876647) (lf 3408145)) (node (node (lf 1140973579) (lf 1080949679992766492) (lf 1140973579) (lf 1140973579)) (node (lf 35737953443865) (lf 134150351650836) (lf 35737953443865) (lf 35737953443865)) (lf 7315742795) (lf 3227973)) (node (node (lf 3959660571) (lf 14630469716) (lf 3959660571) (lf 3959660571)) (node (lf 869299194305118368) (lf 8707854085975643488294) (lf 869299194305118368) (lf 869299194305118368)) (lf 132507124990184) (lf 3375485)) (node (node (lf 1335331) (lf 990873288258060308) (lf 1335331) (lf 1335331)) (node (lf 113813011087502) (lf 134154512400466) (lf 113813011087502) (lf 113813011087502)) (lf 68727329235005) (lf 138549404860456))) (node (node (node (lf 2617319431) (lf 11543085080) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 7231862342004387381256) (lf 25841409253391) (lf 25841409253391)) (lf 1990819) (lf 3391773)) (node (node (lf 1224996691971784712) (lf 105558753935400) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 8707610890496253411364) (lf 103916399648939) (lf 103916399648939)) (lf 68727060930605) (lf 3244369)) (node (node (lf 10478020867438799962132) (lf 927847081992372288) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459221259480481796) (lf 11946033202) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846315731) (lf 734172510832263184)) (node (node (lf 125355399856260) (lf 860285396771553322) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970752647314) (lf 990907372917112912) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9445872513900345131228) (lf 1335382))) (node (node (node (lf 22541666230281) (lf 1135020364117164056) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289920815357025861650) (lf 9127460872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16443613413) (lf 3424553)) (node (node (lf 14161207443) (lf 7600923344060025405484) (lf 14161207443) (lf 14161207443)) (node (lf 35738221912093) (lf 8117414159328276348964) (lf 35738221912093) (lf 35738221912093)) (lf 15906676909) (lf 3514795)) (node (node (lf 270363) (lf 8053768276) (lf 270363) (lf 270363)) (node (lf 1630345) (lf 12617121852) (lf 1630345) (lf 1630345)) (lf 16913440996) (lf 1335320)) (node (node (lf 1035923583015338118) (lf 655423) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 51133398278219) (lf 2056431) (lf 102265521111098)))) (node (node (node (node (lf 1597573) (lf 1080983768276009050) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 1098986074036666436) (lf 58827831894059) (lf 58827831894059)) (lf 14832853149) (lf 3219847)) (node (node (lf 1187979) (lf 131951865233436) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 91269397528596) (lf 100617327796375) (lf 100617327796375)) (lf 15503777959) (lf 3473723)) (node (node (lf 5838921751) (lf 12885590080) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 120957419880486) (lf 1581247) (lf 1581247)) (lf 1974385) (lf 3506545)) (node (node (lf 2214830105) (lf 1062954524547579912) (lf 2214830105) (lf 2214830105)) (node (lf 1941707) (lf 120959835799626) (lf 1941707) (lf 1941707)) (lf 16980599027) (lf 94568939094056))) (node (node (node (lf 4630814725) (lf 819734302656217104) (lf 4630814725) (lf 4630814725)) (node (lf 1351112876580225060) (lf 1062977062656868447) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1892581) (lf 3522833)) (node (node (lf 5301723143) (lf 11543085096) (lf 5301723143) (lf 5301723143)) (node (lf 12886417590) (lf 8117450179329202356244) (lf 12886417590) (lf 12886417590)) (lf 16040960235) (lf 3162439)) (node (node (lf 85232590957988797898440714) (lf 14630469718) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1153027620231119008) (lf 108863060230186) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1990771) (lf 3506557)) (node (node (lf 417827) (lf 1098983322371915796) (lf 417827) (lf 417827)) (node (lf 184725470322766) (lf 129757942218856) (lf 184725470322766) (lf 184725470322766)) (lf 114852675792889672658288700) (lf 864785697394393132))) (node (node (node (lf 9597689991) (lf 12214255640) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 6936723444023752441864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7852597349) (lf 3440927)) (node (node (lf 87970662170760) (lf 131948912214056) (lf 87970662170760) (lf 87970662170760)) (node (lf 7010609527555859234970) (lf 103365099356196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13429788193594314407980) (lf 3277139)) (node (node (lf 103914386186389) (lf 1135012667535818816) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613957) (lf 107764488110136) (lf 1613957) (lf 1613957)) (lf 2007157) (lf 819744752043212816)) (node (node (lf 56628003282983) (lf 990885382885965866) (lf 56628003282983) (lf 56628003282983)) (lf 51132995624981) (lf 9445872510601273245884) (lf 837769597188259894))) (node (node (node (lf 79174032212100) (lf 119852807929880) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213598867) (lf 129751499767816) (lf 133603213598867) (lf 133603213598867)) (lf 16443547813) (lf 3391789)) (node (node (lf 1220629) (lf 102266258800686) (lf 1220629) (lf 1220629)) (node (lf 106115557187757) (lf 8117513238520078680100) (lf 106115557187757) (lf 106115557187757)) (lf 7584211051) (lf 3342691)) (node (node (lf 221207) (lf 138546787582036) (lf 221207) (lf 221207)) (node (lf 1908873) (lf 129754989428796) (lf 1908873) (lf 1908873)) (lf 8121147479) (lf 138549404860440)) (node (node (lf 22542605918217) (lf 14764728412) (lf 22542605918217) (lf 22542605918217)) (lf 104576584825608357357895706) (lf 1153058960071049406) (lf 981890282822516800)))) (node (node (node (node (lf 1204363) (lf 9663873040) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 1044943972181205062) (lf 102816082665643) (lf 102816082665643)) (lf 778331) (lf 3326211)) (node (node (lf 1187973) (lf 8855274910680699322396) (lf 1187973) (lf 1187973)) (node (lf 9076653869361651826838) (lf 107762072190996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13282196222757368004648) (lf 3408193)) (node (node (lf 18143619751945) (lf 12885884992) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 8560118003799113007142) (lf 1581121) (lf 1581121)) (lf 70926084153425) (lf 3252619)) (node (node (lf 4362346521) (lf 860280997248581652) (lf 4362346521) (lf 4362346521)) (node (lf 1941725) (lf 14093533264) (lf 1941725) (lf 1941725)) (lf 16846315707) (lf 105564055535656))) (node (node (node (lf 1220741) (lf 1134986279256752144) (lf 1220741) (lf 1220741)) (node (lf 12684992683) (lf 7231790284410349322248) (lf 12684992683) (lf 12684992683)) (lf 1876131) (lf 3293461)) (node (node (lf 11745239183) (lf 1080959575597105192) (lf 11745239183) (lf 11745239183)) (node (lf 1573049) (lf 1098959680724140052) (lf 1573049) (lf 1573049)) (lf 16040943787) (lf 3162443)) (node (node (lf 14698127515) (lf 14630715482) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 120957688315946) (lf 680003) (lf 680003)) (lf 7986896947) (lf 3408255)) (node (node (lf 1466531) (lf 909817291058266148) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 7748515317645549535288) (lf 1728595) (lf 1728595)) (lf 139105067180221) (lf 1135001675037114412))) (node (node (node (lf 11208351879) (lf 688152) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 8560036922513145774088) (lf 855780147877691534) (lf 855780147877691534)) (lf 7315693637) (lf 3178789)) (node (node (lf 5570256915) (lf 102266124582956) (lf 5570256915) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 11006509092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175177963) (lf 3473751)) (node (node (lf 103914654638229) (lf 113257751412814) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736546106338197510) (lf 115461069619256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13724918087124272316500) (lf 89619862044688)) (node (node (lf 56628540203047) (lf 12819300408) (lf 56628540203047) (lf 56628540203047)) (lf 64327672045637) (lf 974959) (lf 981884785264377910))) (node (node (node (lf 5033385995) (lf 864776894657396764) (lf 5033385995) (lf 5033385995)) (node (lf 1089973376418857106) (lf 8117414143935113560072) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7047274535) (lf 3457327)) (node (node (lf 10182981044251920580612) (lf 837765193840148526) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139101174472861) (lf 9003056033251550101540) (lf 139101174472861) (lf 139101174472861)) (lf 7449731119) (lf 3178857)) (node (node (lf 778263) (lf 1135039055815180400) (lf 778263) (lf 778263)) (node (lf 12175328519692063694914) (lf 13153992772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577781943) (lf 13087506460)) (node (node (lf 57727112241161) (lf 15838576735) (lf 57727112241161) (lf 57727112241161)) (lf 1126020867820175514) (lf 8658067521) (lf 113260637110350))))) (node (node (node (node (node (lf 548869) (lf 10939449428) (lf 548869) (lf 548869)) (node (lf 10920940896786378440712) (lf 945860937054306354) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 68725718605853) (lf 2105597)) (node (node (lf 1400971) (lf 783712102706954268) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855654) (lf 9002956938666584981512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16040927463) (lf 3424567)) (node (node (lf 10470203538) (lf 12214796342) (lf 10470203538) (lf 10470203538)) (node (lf 9298023808194401632412) (lf 101166210285606) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16175194287) (lf 3195245)) (node (node (lf 1319055) (lf 882810539452432392) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 134153572876356) (lf 15772278987) (lf 15772278987)) (lf 13872528070710259515448) (lf 85767544397852))) (node (node (node (lf 7158066364012550996100) (lf 7084252365015470014480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 115461539381328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 17181671584) (lf 3326217)) (node (node (lf 1417373) (lf 927827290783072284) (lf 1417373) (lf 1417373)) (node (lf 66524816023607) (lf 120956211920916) (lf 66524816023607) (lf 66524816023607)) (lf 131957033582820) (lf 3547567)) (node (node (lf 10330428900450345598984) (lf 13825409102) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705568800) (lf 8707709970787567370278) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 141303419347177) (lf 3539321)) (node (node (lf 12953329809) (lf 828743701672427540) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929432590) (lf 120960372670546) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 70926889558125) (lf 131952334995496))) (node (node (node (lf 13221798021) (lf 85767544340504) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 90169080578056) (lf 15906349229) (lf 15906349229)) (lf 1925315) (lf 3522841)) (node (node (lf 13892968591) (lf 16107044904) (lf 13892968591) (lf 13892968591)) (node (lf 67623924883483) (lf 6789149506826970382372) (lf 67623924883483) (lf 67623924883483)) (lf 68727060930667) (lf 3490127)) (node (node (lf 8043618171440365453450) (lf 837769591886659638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 8707709972986590625834) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 10939449411)) (node (node (lf 10773348923200854310916) (lf 12819152934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133055538421954) (lf 9002956971651933814852) (lf 133055538421954) (lf 133055538421954)) (lf 139104664527037) (lf 1335380))) (node (node (node (lf 13745036271623) (lf 16912449560) (lf 13745036271623) (lf 13745036271623)) (node (lf 63225878470707) (lf 107761266884616) (lf 63225878470707) (lf 63225878470707)) (lf 15906709733) (lf 3326245)) (node (node (lf 12013707411) (lf 7084369473998944649260) (lf 12013707411) (lf 12013707411)) (node (lf 33539064438813) (lf 134151425392676) (lf 33539064438813) (lf 33539064438813)) (lf 139104396091565) (lf 3539291)) (node (node (lf 121508719730837) (lf 1135020364117229646) (lf 121508719730837) (lf 121508719730837)) (node (lf 15637995717) (lf 107764756545596) (lf 15637995717) (lf 15637995717)) (lf 16913441010) (lf 94568939094040)) (node (node (lf 127005875364007) (lf 13289119814) (lf 127005875364007) (lf 127005875364007)) (lf 12618104422856248672278) (lf 2105591) (lf 102265520832570)))) (node (node (node (node (lf 1138821) (lf 138546787287107) (lf 1138821) (lf 1138821)) (node (lf 58827026571307) (lf 891820484734795844) (lf 58827026571307) (lf 58827026571307)) (lf 1810651) (lf 2105537)) (node (node (lf 13624500363) (lf 10469670940) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 7748371182666264117268) (lf 135802102669491) (lf 135802102669491)) (lf 16040911015) (lf 3359035)) (node (node (lf 1237015) (lf 12483231802) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 111061815083046) (lf 516155) (lf 516155)) (lf 16040911023) (lf 3285391)) (node (node (lf 1237135) (lf 909801897895477256) (lf 1237135) (lf 1237135)) (node (lf 1663173) (lf 129755660517446) (lf 1663173) (lf 1663173)) (lf 8389615707) (lf 981874339434151964))) (node (node (node (lf 4630585349) (lf 119856431841296) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 1098993770618060882) (lf 59926403964965) (lf 59926403964965)) (lf 942183) (lf 3440913)) (node (node (lf 3154255887) (lf 85769960718364) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023593) (lf 8117396136133673811988) (lf 66524816023593) (lf 66524816023593)) (lf 7315742763) (lf 3260741)) (node (node (lf 6107144219) (lf 16107044948) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151800) (lf 101166478721066) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 140753663541484) (lf 3391869)) (node (node (lf 303139) (lf 1044916484390510612) (lf 303139) (lf 303139)) (node (lf 130855776895118) (lf 127558113624156) (lf 130855776895118) (lf 130855776895118)) (lf 68726792364093) (lf 11544059948))) (node (node (node (lf 4764803079) (lf 819749693805658136) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 8560027915313891016712) (lf 61026049810471) (lf 61026049810471)) (lf 8929278100447367282850) (lf 3440925)) (node (node (lf 1225023081257508878) (lf 1135012667535654952) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 138001394393267) (lf 93469494558756) (lf 138001394393267) (lf 138001394393267)) (lf 13429788193594314408036) (lf 3293521)) (node (node (lf 85837127663781805736280084) (lf 927847082126590016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 127555295051826) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315699) (lf 89619861667856)) (node (node (lf 1026915284114751620) (lf 909820589593149482) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1089990970752647314) (lf 1098993765584617552) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9445872513900345000124) (lf 16107462768))) (node (node (node (lf 9740061023700435124228) (lf 5772050456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816619585683) (lf 115457848393736) (lf 102816619585683) (lf 102816619585683)) (lf 15906676933) (lf 3162411)) (node (node (lf 12013756563) (lf 864785692092792876) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311917) (lf 8560136017098110894116) (lf 68723839311917) (lf 68723839311917)) (lf 16980484269) (lf 3162467)) (node (node (lf 270359) (lf 138546787303508) (lf 270359) (lf 270359)) (node (lf 15637995657) (lf 115461338054716) (lf 15637995657) (lf 15637995657)) (lf 2023543) (lf 548888)) (node (node (lf 1035927981061849222) (lf 778320) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 51133398278171) (lf 2056383) (lf 1135009371618508858)))) (node (node (node (node (lf 1138823) (lf 1135039058432458864) (lf 1138823) (lf 1138823)) (node (lf 58827026554891) (lf 909835982755938374) (lf 58827026554891) (lf 58827026554891)) (lf 2072797) (lf 3227907)) (node (node (lf 1417355) (lf 10469965852) (lf 1417355) (lf 1417355)) (node (lf 7010591510958326464662) (lf 93468420816916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1908841) (lf 3506491)) (node (node (lf 12282159251) (lf 12885606464) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 127554489745446) (lf 1564859) (lf 1564859)) (lf 62129856946281) (lf 3539313)) (node (node (lf 2214830097) (lf 1062924286098661384) (lf 2214830097) (lf 2214830097)) (node (lf 15906611397) (lf 127556905664586) (lf 15906611397) (lf 15906611397)) (lf 16980599019) (lf 1335336))) (node (node (node (lf 1122437) (lf 864770298930003984) (lf 1122437) (lf 1122437)) (node (lf 1351139265865949220) (lf 1099008064269221996) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 1925349) (lf 3424531)) (node (node (lf 5301985295) (lf 927836086473162792) (lf 5301985295) (lf 5301985295)) (node (lf 12886417590) (lf 9002893894868871446548) (lf 12886417590) (lf 12886417590)) (lf 15906726091) (lf 3211591)) (node (node (lf 10537361555) (lf 16107044950) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 111062083518506) (lf 565315) (lf 565315)) (lf 8255348851) (lf 3539325)) (node (node (lf 1351843) (lf 12819136548) (lf 1351843) (lf 1351843)) (node (lf 184723389923344) (lf 134155988795496) (lf 184723389923344) (lf 184723389923344)) (lf 114852675792889672121417788) (lf 94568939438124))) (node (node (node (lf 10134560903) (lf 12482723864) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 7231871349203642138632) (lf 96218744414351) (lf 96218744414351)) (lf 7047258181) (lf 3473695)) (node (node (lf 1204243) (lf 8053751848) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 107763145932836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13429788191944845590572) (lf 3359063)) (node (node (lf 12684861595) (lf 981890277923536960) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 108863999754296) (lf 1630279) (lf 1630279)) (lf 68727329415253) (lf 837759150552727568)) (node (node (lf 30239321546759) (lf 1062954526829281322) (lf 30239321546759) (lf 30239321546759)) (lf 64327135158341) (lf 1056887) (lf 864791194952532022))) (node (node (node (lf 1138699) (lf 1135039055815114776) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 134149546344456) (lf 837769598262853778) (lf 837769598262853778)) (lf 15369543845) (lf 3457325)) (node (node (lf 46730922074131) (lf 11677630510) (lf 46730922074131) (lf 46730922074131)) (node (lf 139100906021037) (lf 9002956954059747770404) (lf 139100906021037) (lf 139100906021037)) (lf 7584211047) (lf 3424615)) (node (node (lf 221199) (lf 119854821228630) (lf 221199) (lf 221199)) (node (lf 127556637982856) (lf 134153036005436) (lf 127556637982856) (lf 127556637982856)) (lf 8121147447) (lf 89620666974236)) (node (node (lf 57727112241189) (lf 15570821224) (lf 57727112241189) (lf 57727112241189)) (lf 121510733439179) (lf 2105473) (lf 1080969474624847936)))) (node (node (node (node (lf 1335435) (lf 864770297587499024) (lf 1335435) (lf 1335435)) (node (lf 102816082649227) (lf 111063492853834) (lf 102816082649227) (lf 102816082649227)) (lf 778327) (lf 3350935)) (node (node (lf 11611119761) (lf 837755300651417628) (lf 11611119761) (lf 11611119761)) (node (lf 9076653868811560468630) (lf 108861583835156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13282196226605860044840) (lf 3440961)) (node (node (lf 31337759285257) (lf 138551351017536) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 7231970444888118886438) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13577380161132323242088) (lf 3375481)) (node (node (lf 4362346513) (lf 12819005460) (lf 4362346513) (lf 4362346513)) (node (lf 129757137682628) (lf 14764703824) (lf 129757137682628) (lf 129757137682628)) (lf 16846250171) (lf 113260637044776))) (node (node (node (lf 1351813) (lf 1134986279256768528) (lf 1351813) (lf 1351813)) (node (lf 15906218155) (lf 7748299118475156291592) (lf 15906218155) (lf 15906218155)) (lf 1925351) (lf 3326229)) (node (node (lf 13892722831) (lf 12214255656) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 8117513229723985657876) (lf 1531963) (lf 1531963)) (lf 16846250155) (lf 3195211)) (node (node (lf 12550627475) (lf 138553095848026) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 127554758180906) (lf 1614019) (lf 1614019)) (lf 7718199347) (lf 3441023)) (node (node (lf 1351717) (lf 945846088077295652) (lf 1351717) (lf 1351717)) (node (lf 50033618231379) (lf 8117450199120411656248) (lf 50033618231379) (lf 50033618231379)) (lf 141304224719085) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 704536) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 93467615510536) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315693605) (lf 3195173)) (node (node (lf 5570453523) (lf 105564659515436) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 115459727441956) (lf 1548349) (lf 1548349)) (lf 15906726061) (lf 3490135)) (node (node (lf 12684894365) (lf 1135020364117213262) (lf 12684894365) (lf 12684894365)) (node (lf 12027736550504384708614) (lf 120958627840056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13724936101522781798484) (lf 981874338628845584)) (node (node (lf 88859811084653856798556166) (lf 12819333180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 51132995510293) (lf 974943) (lf 1135007172595253302))) (node (node (node (lf 5033517067) (lf 85767544438812) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 8560136001704948105224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7986798663) (lf 3162419)) (node (node (lf 10182981046450943836164) (lf 102266795671606) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100905906333) (lf 93469628776486) (lf 139100905906333) (lf 139100905906333)) (lf 110620845065368920025317422) (lf 3211625)) (node (node (lf 778255) (lf 127556167467103) (lf 778255) (lf 778255)) (node (lf 12175256455500754599946) (lf 115461874925636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 70926621122665) (lf 819744752848519196)) (node (node (lf 31338833158153) (lf 16376127604) (lf 31338833158153) (lf 31338833158153)) (lf 1126020317460381850) (lf 8658034801) (lf 981897979403911246))))))
set_option maxRecDepth 524288 in
private def p17908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba209ac71d02691b3638e86cc8d831c7436044ff8e5613fa365c72b0d95195e39486568c231ca430846d38e521b4a2f1c7430bc51bd639e85e28de71d042f146f18e7e178a377c7390bc513fe38684fe890b1bec242465b8dee121232cc6f9090910ce37884328caf1bbc21946558dea10ca324c6f30865060632c81808c73195c0c046378cb60602314c655030104d6324813481c318e4070461d8c6e0382040c6290101002e30e800a8c37186c00546178c2e002a308c611001530460d7845b18210b2618782c885970c3c16543f3883a0fca1f3c41f07cd0fa620f83e8875310841d443a788420e9a1bfc33b06fd0df619d837c878b0cf41e2433583560cd2639c1b918e531be18b8c6e98730d1463b4bfb892a30e20e4c1b70391086e259821a879f15441e74bef866e2fea086c1b702190f2618d8bee84bf0c6c12f41cd836e0732110c1bb044108960dd8224844706ec111438986860e2214cc31905310a7618c829c853f0c6414f43c7868a0f1a16ec31705b90b5e18b82d685ab0c5c16a41ef837207ba0f5c1b903d507c60dc81f0844f06ec1134277837a09da13dc1bd04f50d8e1a283c883d306e40f4429786320a5a14dc319053509fe0de827e84f306f413c427d837a09f2114c1bb04510d061a08362879b0d141e6432f862a0cba198c31506610cb618a832c8adb14142b640c38682030a632c1bb18c930fe23a8c3e808f06dc02342fd83460bf2610c1bd184113560dc84d4993f11a42b24c9d95ce0f8c56b4c9b81f224c264cc0d5192f01740f646438e46190a130c1e903de123c1304c9580660d3a649c0ff18ae0d3a336c7230cd91b7e37686de8d0f1c8c3434c9180da298a647c1e903d6003421a81cc8abb1574646c34f0e371ac438d4c8b81b231f263cc47118f1322631e871a8187018c24a83628183030c0608026869f0cdc1a743cb868a0f2a643c31b017a2fba5e2c3db17893216096841f19060efc37086e30e761cc432586d9029e05bc1f346538d4e194a641c1330b260efc1f94c818a06140422747218e461c8263fc48b094d315623b8c5497a719fc3544bc995862f241ec8bd298fb0cdc01980fd18ae0d3a1e5c551079531ee5c38aad07b22eb21e5c0f3079531e601f824517c10b6618b82d88ce31a643384c7781d20f3263ac01900e931ce02c81ee92a7124c24785f484d706d4135494b915e252c171895298e30d1407483ca98df166c16c4c238c0a308a636c345079531ae38186258dd61892634cb9117360e8c5d2453d8372122c0f54481815e0952141c4810a7a0a0c21981e10c3e1bd216dc31705b5319e18b859b05b53196260808f044d098e18d826298c70c540d1832c839f06dc23a81ce8a1f143c285844e86970cdc1a543358c1e0cd2483c457069d24066318c6512020ac44834c65854a0aac48e4c6390ca2154153885898c317ec2da4c5f961607f45c14c5d862e150c2a382dc843706cc03f821a98b706dc1208c5a86a311741a846b18dd61ac2023c477008e073231ec6eb0c79072601f81c898b700fc0e74c598b92159a62bc6b30c7f1a6431f4c55808e2f82629c1a50bca2a2620c8426950b2a141f083d5150d2a1654283db15112f6624a8bd898a30c5430781ab0661313e30784268c631c4c31880ce8667183c0d58332989b13ec18980af04a50bf617e8c4b8c120cca624c5fd0645311e0d38332988b0cdc22e834c9827116c0168c1297cf116c5f34c438cde1972620c1a9185d086603f82188cff1ca433f4c3f836e010c0e64c3d95ae07d458543cf81e60f3a144c3110511188e31186aa987700bc1a6405f8682017c063836298730a345ec4c37807e2f8233cc73b0cf130d654581f515291936398864c9867165c2ca844e9863069c617c0bd01a930b656e8b1103ea29b20f6c1b903d92f660dc8bd898570c5419a4c2988d2129a613c12f07e919ae063866a984b0c5c2cf8c238a0217d2610c55101e609ea60fc5410ad130761f180d901fd306e22c81c4983301bc60bc65f0c471cac3114c158a0e14ba609c1af182308cc0e34c0f835e19740e24c0d8c0a1732605c7090cc1190636b873b0c81302610181c2980f184c3544c058a3612b42694c038152054c0ad819098030d3426b8bff8d5a1c2638e870897fb057c06980a88c33186438c855e8d7b1af439486a897f7118401983e306a12fe629385250be92fde1ed80db01fd2fd623181c68c771c3c31d4bf3822615d4093858b0e4b1914376872497e314142974bef8a0e098a5f6c311022215dc145858b0d0b1a1439d871e839716641fd410d88d6072a083c10d0022041a26cc08701511356245829100c207ba215c4d908561352299c0e5020514b629685e90a652fae25684d697d310b424d40e581ca038c0c84be3836e0722335c511075d175618d82608ba7174c2f285d4800f001c0018be28c3f187c33546bb8dd61aea35ac7290d79184e30986b48cdf1ca433746b78d6e1afa5f3c5ab09ad1b5630c86d497cb001c000847b06b91bfe24e86158c2a1bfa340c6190d011ade30a86b697c712b41c0425d86360972334c7290cd12f860db81ce97bf1c4c3184bdd8232045c0134333862a0cca5edc52f08ce14c25ecc06303dd15b61c283ae864b0c3419245678ada10e42b341c3835e070a5ebcb750a362dca5eac03d021508c61188233159d) (ReplayFast.packedGroup 6 0x3e4630893d080a0efc5588abf05c60f3c637890e98c3166465848f9882e148e4a28523112e312c48e88e385e232a40908b708a47225c625891d0332232434e86f90d46194434c85fd05e231820a1c143014223e429188e297c310dc222856897bf11d461b45238a46225c0a1812117be2db4176891c8a47148c4a248f98146050a382c47117c1148e44b81430242028c47182f316d9148619281510903194435141438286312c240891c8a17330c1a744818242238c5b682ed112e0bbc20d894486f702c4290421d974608cc56e4143814e225c1158c4b123a20c4670812116da0bc41718945121e120447c821d1672319c0c581450286175449e84f30a0e142c28889410712249c3018b9301620dec10d80cf0a4219bc31987050e2a135c2298522890320c444b8c4b123a04845b682f1128a0b8c487859b0c0e12044a084e719b5312e090833283cb07941378026988f18346234139825a312a09bc1370272009a66bc13f0321312e1758cd697bf069c625463997be18e2676c4730ad133ae303859b0ba133a61058b3099cf167416c854b8a9617d227ec4fd04a5339624e8ce38c2a197a670c121033e0ccc48e4cdf814e238a66ec59908221742464c2f10bfa0c92240c12106662474301819709f633743158bdf0c6619e4350871509020c9c29181fb1191337605780ce99b7105c2e84cd9825a335e2c882ca99ab182c2134cd38972088a668c60d0a61333e3058a88999b1be434e441b8c0e106a665c419034a313a664c13d196132be20b8607195d331e2328cc5806a0d240e28cc38cce1aca652c6071949330619186458c8a049a1ffcbdd0539026e2d083fe8127026c0498026997f0c94642cc85019d09d62ce8274997b02ec06a4275827e09d416e4cbb8b6e1cde3298736997302fc06a4cb78266164c1654cb580b207b2653c22f15fd32960d48c769937122c0f647118226049a090c1210c16232416f87110836225c20b8c83084e20c40c981ab123a2194156831f00da1a7c3218c9b02511c46652871098c31004207893d126204bc2c783f3029e0f6c2da4711928a24742fe88c905be1c4444b8199064a219415e86a3055a1944653840118c13296090860b05be06ac2138419194a225a656c471186d306e27c83a48243048446482df0c0e183c4a2891d18361c464328939055a067408987110d3e190c093806d1959306e4a081210c1e2474303894505be225c0cc8ca30d461a7434c86510df2306c6304cb38b1e0fd2630c897123a232443282bd020e24c415680f908122aba60dc401081e24f4498812f0b1e0fcc0a783db18c10486090841b183532c61c283fc9837048420b8c83106223244a08cb1123a225c0cc82df19461a8c3288865057a0ab460d8ca69963048420b8caf8356109a090ca89024132b605088308243225c16f8121194a0c2a655c1450b420ff2652c945035621942138bed032a103c4988ca5127224f432586e11891048644b88c91282251416f8121123a066465186a30ca2219415e82ad194e32a62048930994f0b7c5af8ca5881e24f4498812f0c8f03e40a7412185ea243c0518831032e06ac2138bed10ca103c498806d127224f407c81130e32048432386e699470664650c6030649106e20d81a5084d321631986a2987702f42ea4677864a08dc33b86a08e3702f461d456d817e15b22b0c71b0ac11c5e3528716983701b40ca8bed03562474156831f0d3e190c60d4c838352109a63bc417084d0c7e156831e8c8b19143514c49825e163c1df83f29877141c2ea4c278a22175212ac4fd04a9308e36a86ae983b163c1f94c1b824e044c49c4c0383fa2b8a19ac31506692a260d28a888c931ac432446718ce21952600c04317fb11ac0e64bf580aa015c0c84bed8802109a30dc61b0c911bce23384a68c6b06043794521819e148431a8716920f06ac61547438a0a0ec23a0c01700e91576230855c8e7f119c63f46ed8b1e1bb239ecad708c22b9a39dc3d715391ce612081c88e63141c12f472f8a0e1c32395c40519091ca601e8c028e470cdc600426183720982141c1b105051c761558bec8e3310746414713805e241a2cbc5971845120618984808e230c346244351866e0d42387c3371875086625982188e1b183429746ed883a309a375c03117e91b960d78c1a8d4f00dc5fe438380663072193c30d064d094e189825286770cec1c1435986720d621afc33906bd0a2e188828a83c306c40f041df8362077a0f1c1b103c50956189825487030cec1c0428786220a1a0e2c1af038907060d781c0838f06bc0e3426d836a09b2134c1b504d10c8e186832286430c34190431f861a0c7a1a6c33706990d2619b834887870cf41e1435b86720d6a1aec33906b90f0619e83c087eb10741fa43a588420e9231bc6a70c6d1a9635386a48d1b1a9c34646478d4e191a31ac6a70c690606376818081c31bb407046518dda1942363c6ed0d8d1a6637686e48c671bb431946458dda1912005c6990015199e34c86668c4f1a6431346838d321a0a30dc6eb0c351b3e37586ce8df71c4c38846c58e261b1233ec7130cf919de38986768cb71c8c32d461d8e46187236dc7230db51be6398872e8dc71cc437146918e621a4233ac7310ce91bbe39d86ee8dc31cec37046d78e761b5a361c73b0d851a3e39d868e8def1c3c38c46e98e1e)) (q (ReplayFast.packedGroup 6 0x71c0ee865c8b8b119401a8d22860b0c5c18a81690b920c1215bc53f0789099e15b89de83bb001c0d8831706320c6c481890b11ee099c0ee42b7936e09fc15b89e28ad71ac4269c465006a0d3215bc2b7062e0c54485891505c20b8c47080a7111d0ade18c83151182134c15b8a0289a7268c1f18a0d07b20f7c5048465006a001c0f981c50cc21c24269822d0ace168c2e28a0b09af12bc26b44d3941a281c2a289cd09a623ac2f78a0b045612a421b89850ad5230646088f507b20f8c1ef84d308ca00d447f82331a41134e26989d913a2274c2368d1291ff28dc51589d70a8a17bc21b856891eb119401a899d11d6134c2f7822b136212a421b8445038e19843848be709ae346c4da48c185820c5c18c88ff000e0c6c47a81d3118126563008587064e1a0e35287268cab1a0c32a49918c020c9a4c6c4c5049126162d184d6930732342af4941886e09e2385c5c7048e0c0a30fc61f0d6509fe13f8d09136d1ade4c2870b09ad09fe132827f08ca118c502427f93c625044cf827f0d6e0f641f18983145d1ade6968cc50d6e001a4c2c6b117dd260e18b83191a39250618b8319128107760ee82150cad1ade0f989dc8bdf0c5c18d8d3289a70c5c18d84b91a6509de23d804f093601bc1d9835c800f001c4ed8277138d0d1e60584d2831b013c69e4007991e1adc22c81af0bde06340038983068e0e3c1cc83fd13ce0ce423d89850386197432f8615131a262450f84ad0cae14d429f83c7144d26366a08982930b1adc64789c7040626124c4c47b130f146c24d4347868e260a261c06f18d6126a1a3c3470986323a4c1c9e31306001c64786b708b2261c1018cc317c9261e4e389859a0a26124c1c9c71a0a001c4f189c70456349c64786b708b234a41a686a90d6a261c4c48983045e26541ca898d132201fc25983a30701261e3598667000e323c35b82030dc9130e4e3839b071e130c6a14007991e00b401a89c7000e34141cd8986800f271c6828c8f005a00d435b89c71a52261c4c48995071e2644003898c9a7b0e8c1ae4be5991e00b41a649f7871e0dda35bcd3d13ed001e1d180070d6e2f924f3c9c71a52279a6a3c47b0935323e64789b69a8b1adc1c04c8f938e06e418d8319191d350e4f18d41873627ea69fc54518d934f64e38319063614f269dc02f069e188c0374d179a2e070a69cc2ab0562239a693c31706320c6c1118d27044134de3128a148c531a1c31446c58d8a1b7269ac725024533e61f18c8a942b013c03845658062047c0ff8cf884f311142b24277862e0c6418d827904ee110400c81f0940b0c5c18c8a151a3a2812699c0870451130e2f783170be60c6418d822b1a6610fc26181f1002e0882699c317063608ac1178223139134c601686e49a5f12cc1c04c0f8c22303a672c45919ca1b9260bcc17038534b618c8315056934ae21080b7030134a618c831b092a018c0f84d27887e005c0f84beb88be071c6058bea9a4b119401a8d209a47142c0e3435988f60d62690cd17038d156e33186f70ab51c762fc871c84ff0c5c18c80f30aa209fa68fc70909a123ae18b831b1a1d0a9647882a511d5334e18b831b19a534762a3827892230b8c4884d1b8b4615aa68cc1c51a2f1994358834c9a2b17142b34d138a8a17142b54d119116222417288989a1f021c110435f88f6013c1af4d0d81d20422685c6f70cc5342618b831904f209dc21c8011039900ee01d8d0788ea0732682c319063607a602c81e89a070c3c2c886ee997f180c0cf8cbe9a0300d41a48cc39986070a2a7c1bb0372097a2a5c54f0a9516de2c885b699ff065c0a84cfd8c16320a67dc02d03fe118c67cc071182e071267bc04d005e01c4311834a99eb05142d083fa99e702e405d802698ef181c63b42c9825a16441644cf1882e33c20d5c1ab189d33c630384ef05ee1742677c579022a0a2a66cc2f304163362673c1130aea0f9a670c1ff15c5337e232834e921f0bac4874cdb94c62d841018ad299930aac0888577051532ee2ba858681db03c4076819097b704ec16d459f8bca16742cf8bdb089d031e28880c7076132de170820b196d32c61658c6f064932a61658c6f8d221a72630c08718c10f3e1e7834c98c312e41124c53827631ba626c5470ad11a2e0cf8c4d0c0619e434d83268c7304542bc81810d160a22067c639019d312e01b80a8984f01340f0493d8a2224f25fac25d031e0a7a5e1c4bf044d25162c785b69283039c13b45e38d1a178a49ec0c704c524e600c8102924f0e144934931822a15e431a49278bca17a41fe818b075d247639b8150921f04b42c88cbb02a1238e026847d0c3520c601e84d88fa300f40544523818e309a1e7c49d0287185435541218a46238c090812b834a3352090c12111c6148c0d2841b084e2514307891d05de337a090c941024220c405085228243238c291814302421f441d98927034a106c6298427128a17dc307891d127224c40cf83250d461a64664893d0b1e0efc2018bc307e61c641e7812b05b2243a322c645064d23e618b8ce691c71064291489797ea01d2291c8971896247447c85230352109c30388e3128921960c580d48a53190c34f83268a47312c29188f91062247409088651282181427285d10ba617b42ca8529156311a42b44865912e050c09087d10766249c30384270306219449881071272) (ReplayFast.packedGroup 6 0x1c5c6504589812a34ca0f0c6830b11014e02981e08c8f10243234cbb8d0632ea413c19d032a209a6bacd75004d0f3607983cc9af3048441482b11039251623289449aef060c2134c17982e01c24e6c53b139935d62f980ef81d603ba191c603064535ce24683409ac319a430d4085810a246a30bc6010c2d348e3008d22921b06146b049058aea241244ac45d19e1021644a82e31219020e0428083032135c602080a89adf12f41124865830621926b6c0e9020535ae012802304ea32026b4c01d0209346e2728d1a9acf043c14f46df8dbe1a8a69acd350b15340643c80f911892fd60dd81b9037a2fd2342c6851a0135961ce852c91bb220c17188dc9ac70a6c14c811903d9331616b8cc505b135860c780d49abf17b42f882711a7334e414f46bb936a1aec1af4d3983120b72677c1b9037a0a62671c4bd13ad213639685b48ed3107c624858f0dc61bd2286c487094d142628685088e4b1c9451342a59a720a923b3c7670ed2113a2c9c59302660fca2ebc1bb0372338a2c6ccef109916262c685d70b1135762ac85b49ab7022c11247378ab221720a7c58f025e16d439b814e9983044c6604d579aae04826acc5591189355e2ac88f69933237c158884c882b32d464c43fd827a10541fe4d559a6a161a064c01d003203226a9c4e30a59354608a83e69a9f172c0d54d19912a03e44974cef9a32220a2f1c3110af2178c6774d4d877e0f9a1fcc189053d0a26088828882830ff41fc814118d9352e17688949a9315d41f44d4388220ff26a0c47b19c934f601a834e98d7013c6358d469a6702745ee4d318aee0aac2c540ef81de064268fc145027e0f3268bc2fd0acd251601a8d1682df347c3304129825e24744a24125825205bc0924d2b87c6171202fc0c300be0972660c19d198134860428d209a53018c0f64d1d80c23472693c04d19e1348e0ce861786461a0c2c54135826a185a68dc5ed0bd2346a31ac577022218d205ac00d016934860ab80a89a1700f46854d1d852207ba153c2a7109d29360158a4c8e4712bc3914d1b882e1732635cc6b00dd30ae0d38c2a879f11f41e74d1981f22382689c8e5024215644704d0b82c6040c684c01d015134062bb858a99e300bc03786238c461c3a671c0bd04b9144e12c851299c300cc1f1853b0ab9337e29d80d904d9050e0a1834c919f11f424d487d919e0bcc43e4a0d81b2283213dc28d04f6193a662c08d044926761ed899c879f115c1e74639883e18e22cfc5ed0b3d07960de81e493cf0f544f34cc388ae33124c3c453130d32562328d00991f00c40e24c8d88ae32524c4c453131130162298c0499130c4c6954c49880a312218fc19b063d31863068c2a936b00b44da461b83fa186a164c2eb0591316e2cd8cf0919306644644713866e1c4a627c1a7189d08660d982188dd706bc3754c27847e31823a1c0bf0e85303e6078c270fde0b8c3c94c2785ca0bc43c04c0f8fc21fe417587829813115c387447788ee316a5fbc461069d2fce01c810897cb121c24485f4851315dc144412b882604aa51bc087010617522a9c5f10bda154c64044bb89760e22517ccdb1457081467041df88fa077a513c19d0245206e0cc819f033a206a512c88b122a03e442c45098a12113a493c40f070a249c2138183030e0ff42f683ae874f02c41d984f9074d287e04382268663068c1984a0d8a7609aa505c163010e08f43e84a0998ae03fa503ccbb0dae1c7a502c475140700fc0e649ff88ea15a235dc6bb0cc927ee0b187d093e71aa41a7427b803209ea4f3c14b0b5a26724f1c033069e1aa433f80d904d6332463e49df9a1607124edc709099d27661018d3093af021c11249d3806a34624e8c0a7020d273606f826c86bb0e8c1ae49c788fa01340fe81de936b116460449b18972089a4d1c33d07ae1c4a1f6c4b909e10ade1f682b6933f160c39086f086bb014c241835c933b14e44818bf6930b0acc5f946198c321aba391c45d0e4502d600b80a8816702cc05a861093070f5c4c14947808a0422485c0e70211240e644855e91ff118463e44fd816e13f247ec60306410dee359862706f6285247dc0e906c50c1629d80d9069e1aa435986af0cfe18fc182437b8d56185435986270d52184c23d82770e16013c24d806f09f2066c1bd48f58b42051416d41438286126a475c0ed18d923a6112843f03d9230667181c28e1711ec027835c831b11ec0c6464f851a07ba30dc47d184d172623d849c8a430a3413d43f787ee30e2285c03519bd0c1637b827f84da0e0c175855e84cf180419186830b0d075e0eb89e283b319fc32e41d784ce26dc13f81d903ad084e23482118a8a15a20ecc99f07be0f8c0ec41db833214820ecc9ff060a27ca0ebc1d7139208f447541d793b6267c0eb81db13fd075e06c8465006a0cdc00381b1062e0c6c29d850b0dd6071411588e903ae07640e988fd0422084c30d41dd82a2162c390864e83b7119401a8317062a23040ed834f0d66199c2f7822b045e0c0c2e389b083b701fc003831b0b921c2c06c81dd11d223dc2328035066e06c40e981db181d23a618b83190636251c47d820b11d11c2e18b83150e16282a460c8f508ca00d447f88c1144923fe18b83150e1523d62e4839513f507762328035066e08ac0ee48c1845e348a15bc0df056d17be2328035038d172611785c483bb))) (q (q (ReplayFast.packedGroup 6 0x10841ad80cb0d6a36fc01786b30cce189c005861d19f601c40fa80810a7618bc33685ef045619340448087139d0206349841f0c2610841ad8667182206bc33f833708a217842ef85db02f605f404085ef045e1324165865704d21214346828a8103107c309842106b6199c35a8dbf08a2271419b85ef035e17842ef817b02fa05fc11784c90102195c30880e10cb1002e065800b0c3b01b44e9400b883e184c210835b035e114401789c50cce189c19b85e10bbe05ec0be8cfb00e207d432d85ef0456132432b853b0c3a002c03b864d0cdb26a44d389a517f6266a326c1650fa118be3598667138518b61f1800484d314ec134462b88a21c3c4cb8981006a31121fbc6af0dd20fdc4cb899307ba18aa1fbc43908a200bc4e283f707ba0f8c5148c7113590fde35786e913fa18ac4fa4207940227e438a843908a2108420f862d0092016c31783490d521abc30986b50da61ba41ad8dbf078218ac50c8a1714360fdc103462f8c5a016c024846b0e2a108420f83dd07c60f5c31786a90c260d6c4d78dc5143118be26989c11332350c4df462d8e2a25fc31686a9188a00a403a462d92fe081c01c8074840f11ac10389b88c5710746e142078e2a36d45e1803509a61acc3338c110d5e1ba437b863f0cd2019422885e1083a05ec0b9817f019a18bc315862d0cda1a1c33c864d1386094c51a84cd13a626841f185610816157c0a8842f0a7603fc002828900120acc0f18206946b134c35986670dd626824e1c22f0bdd1c564e18db5178601942f0817302fe176428f8715143b18cc06649c587ae308a4e1c9c5146a11c44e1497f819625fc024805b0842107c6da83b70d92184c1ad89af943a11ac4dd497f819610e421089af07c60f5c6d78db5076e1b2c3558c4512fe11ac4cc8c71137d36be06584510842371c6d7834c935f032c22889ae98470d3c61183c1883a107c29c83c09b8f00d44bf89c588ce11ac4e249af88420edc65d834892ff00cc014843d087625fc4d780d301a2039404a80269b8b00d420e8dc106a21aa435786b50dd236fc50b83931436370e2d4840a9b830f741f18a1b1a8626a26dfc421083a12b41be4dbd80de189c36843598842107c1ac4dbb8402323a6dcc51b076936de07480269b6b10842698daf99760eda5e1c4211b5d134629f826a843316ac22d84d0836706cc10c4985833601b44c242d385a62f0a6d9c39d0a5d36c62ac81208a9315342a485f495eb0f741eb8af49b5f134c65d83b49b5b122c0f74cbb8d9a1ab22a0c5430a8217d2193c19f0c0232ec1934dab832e0bcc0a846418b360b722d8c58f080616c212ac0b704a9048e07c81230c820f9a6d4c5750b15368e30585309a93044c2ba8601064e1a7c32186db0e42289c67383db0b0d32860898d4883f732846d1820103f62b12248c4910be903062a78027018201641314da7833e0c926d2c19f03c109e6236827909e1111e1a1833f088e10ec278839e9b4315141e34bcb97962e045d983e3154d35b61ef8b7e996310d421f84f099432d846d08ad297af2e045d383d9154d19ee27785d28a5717b42f2852a82ef128c2528c3282e3074c584416d97ae2db2080c5ed0bca14ba07dc2e10416180c27d80fb04a605c40bb8cb081f719ec33c86910d360b2c0b68ca0800b040400280fa8a2712f42894afb88ca2bea6a1c1651ad9209e0cd88269a5316646a1428985560a22629c4951a510be617c8c529b472c5c0f98ae29b4307dc5834cc396c22b4c6618b069b372b742e28b7c998707dc6614c7b80b22a0a4e9c46513a51586230803307c6158239dcd9b0e7631ea697caeb16e52f2e5e58aad07ba2a725e5c3e107be2e1a575cad503ee2c22247c48f03d519c65758d7a843312cc33882188a27123c2894b1d88b2013c60c4afd976a2be653a820315c92bae38b8d32959701fc69745618ac20d32548caf515220f6c57c4ac7837606dc1244a7b88c22bf252ec1ff14a1294e06d83d918f9293e2e28a6694930e642e64a45958e294c5278a4503f62922529ca53040207cc52e4a5394a629ea563cac7040a07e40ff8aca958f2c7456381fd15d52c7610181f516392bee22e845715f52a1e22c845f08ca2f2a541c48f03d92a065dc83e31555294e0fb8a52948700bc2ae473d8e7a118c2328b86947b2a0451e8a3f07ae290a540ca8107c60f645434a8195060f6c5404d8983ea36226cfc51b14e9366629d855e952f08bc54b4d6d807a35b2601cc0314e636645234c039b3e300c5624d9f840607d458b4d9d94e608045234d9b98f60f6c1f18b7e9b33080c0fb8a50964b14e42af4a55964a29fc52581f714a92c965928aef03fa2b22592c1f504062c921c0c6bd0701365e53a8a47045e297a6cacb0714c607d45694d93974608bc59c4d91893207826c7c2031831363659f8b73045a2b8a6c5c2e310a536260268c189adf09646b74c19805a30640e24d75837a35d26c3c03307c615726c2c04f009a2c321e6c551079935fe0188a3c846308c46bf4d8395c62cfc1178bb49b032ccc1178ad6966b2b641178b34846308c45a0822d15c935fe5988b75045e2b52152c2a510a12afe33c84fc90a704b40ed42a7854a0a9c42941e18c02078419345f38be603b41b14ab5957e0f5c55a4d7d88ca349a6bdc603064d0a1e2bb82868e771cec5524d338c06147a341c6030a3e) (ReplayFast.packedGroup 6 0x2b4c1178b628d8b182c29746c3893236a2360c2f108391afe4a28ad28d7b163c2fe85b4869318641a4465b82760b5232cc65b0cb10096012801502151a96016845f068e070a311c62300e1014e24180528b6f141c2644557852607ba23fc2f302510e9e26685b686b717fc24c898483670bac0968591061e17ec27c83b3016210842048151121e0d6c32584cb0d1e1b0c37785570272306c1d3847f0365111e66780a7088d1a362c78c490bf21564370884c8cdb15341e3465b85e2344232cc9111a2113b665d83b889bf13b426f844e8c6f095c66b89b08a1f143c22784b90ba918be68c8862834304dc0d0819101222f7225ac4b5097230ea195c2d3065617d200ec01d021118b65438afb15e6114c578462b844a088425f82d88c53058c5ea408b8972022a30ec46119f11786019834c8287115c23e814284c7181429842238bce17c4298408b9362088c04582628bbf14146b945db8b561c8a2ecc0bf02f508fe25c823f143d0e962ba8113076613e405883a50d8a0f9a2c5c1ef0a7a01742ea45879a6e1992294c0b1143a1a8a144c1110c520a220a8c12d05d60542094c4070251134605883b3190913263058db319f912160838bca85832cbc5a482c116a5114601c8db688630c440888636883b17f4097840703b5102e2bd829d857a0a72171c2e3194604b4654432f8c1a0cba1fbccb10de50f063068c2a876f115c69d43af891e14f4298438b85020ae21c3c1f303ea298a1c2ca5d160d0e066ac88ca824b04940ce852886ff037c26841d981be076426842a5833a35220d2c1a505490df622b8a7a864710fc21b84a682fb0e8c0be42a7888610f425342698636182c28385f4834b0c74153417d8702134a0b9c46313be2c920b5c0db07b614e41e2413d88061c62095c6e30db1000e210800304d2107420f8960800709a400185550bbe10840b9817d0bb2107c20781ab12b6253c4b2886b05620df46aa8587115203d439381a5025604f40b586a512c60b7c191437d81f235521adc91d0b690d663028562865b069c1964325999a0c92134c41d083e249c49a409b86860e1c2274069828a026a001c41d083e24d40018a0102fe249c210841f00d105fe30384111aee34a20bdc505075d020623183d30b5a2c92001c421083e02041c2896502f6000c0bf8a3101020e1420f84210356253c500835912b505fe0408385083e10840bd81ab129e000c500896506e2256c435826902fd0d6620f842107c221ac0bfc2b102fd09a61f183e1142102060bd808082ff177c0b9817d0bb234d2040c41f083a06ac4ab8003140225dc040841d083e177c0be85d90ab225e420d8875116603e415887250b1505ee500841d083e103c20b896b12f215644bb406992b625942ac89668053003c6b4400380d22804001802913c901a61b28a01000600a428d842100d205fc50740698006146c0348a0108420dcc1da86c90d96184c38383591436262c2d4835b085626ec1158c5480d3280400180290a3609a40bd80030a3601a20bfc35901c3038435c417b941e0e2c50b40e18d9a0ed2014c51b08aa038413486c90d96184c355835917de0d2462283dd07ae00a41bf834907ae0f740bf817b072628a20bdc08906860d241ee870f17de0e4c0bd89ad132606dc074805b004d05fe1eb8dc11431000e50083f70006284c0bf83dd07c60f5c51989b31a8628b219dc40f06c505fe040840f02fd020620e841f12d5000e1fb89e5072a0e744f584211402115404083490d561b2c1da85150d5e1ba435486b5000610741db837d067612a41e084f113aa168c205408188aa0f741f183d7144626b451483b701020d6450d8c71088a0db41e0899313aa1c3c35e833a8103108420e808087ef0e6c4fe43c18842107420f8a1f13ae32ac3358960876f1154122823f076e0d3435486b50676272a1dbc03513710dfe5118a211a8626aa19dc421083a01fc259833a86b7146c21083b50da2199c4ec428b885a133a134c4211b7e0ed40eec6cb0d7d01a61ac86b90d9a10841da400386a6000a005c23317cd000e4f28a01087211440058069000609a4019828b07ba0d2435481dd0da60f02145c43908a228cc4d680e10d961aac1a483d718e228a2134c003087211444e2834d03bb1aac36580e1146628b41ee83c702ff108420f839f070a256a070c4211b71000e2388451084210740bd86a90d661aac30986b50cce1b2c1ac83b501c20de41bf837d000601dc03f843102fe0774103c22b0bdd077622889c513e210e421b83c71956089c4ea83dd13a612642ae417f88e226e20bdc4d306920f744e040e193d2114423889eb02f605fc57a80e1137d05fe01a89c513e105ee21c8435078e31b400c8385068101a6500845100d20f5c070c3c10daa1abc1a44069873a01a2040c6b90c261b04354837f00060d32034ca01001610e4210806917de1aac36583b50a3628b420783c680d310e42108069076a146c5168c71136501a621c84510842107436486cb0d6a1aac1a6800306fe02041c98c711441002e500820713f2119c235862b0d520fdc35a800b132e36fc1c9898e80171aac36586a90d6a10844fe8dbf076e0ed400583931379002e005806913a502061c989aa801700bc35986671822100431f84510bbe05ec0b985d900161bac2b289d3099a01b42b081dd0c59002e20f86a90c26)) (q (ReplayFast.packedGroup 6 0x2ac087841916e102ae08a810f00a200840dd80ab19d21e02055c0ab022a043c3e980510666008407d87e1041604b466c86970d2a1a3c328867d0e5a36ac1c387590fee15b427e87f081f7014401087d311921a6c3478cd9022a1f02055c115021e1f4c02883330156054419980510fa6043c08a80ab004206ec09d87e104162d141ce8128815700843c1878f0f02163c1058cb7026603ec34b86950d1e1e4434c867d0d360fd427e80ab06f217643c241518fea1fa42fe8d8a827704bc08787d30bfa076a08ac1150253194c0284115837a06ec16a818305ae17941ce8426821f1f4c028822b066606f40dd82ef05e6045432d8782815717f46d388c90e99014619987c300a2028c0558129066611340db843d089206e422187bd0f6606cc2fe8b0913c22b540f983210d461a6c0b8819d0ecd0146055805102520ccc08787bd0f661d440d985fd033e369c4f08214821f0ccc09d81b7037609240dc8b0915aa2cc469781f5096601fc532839b06de2db45b3817d16d102ae0948021062606f40dc81bb0f5a1e543cd81510bfa028c3a78b0913c22cc45a580af033e02ac12782c50d461a6c0c08d03021e0a142b7829f0f3106ce0d987b480a304a40288333027606dc0dd8249072a2daa028c05102520ccc3da87bd0ef21ecc17281b90f2a06dc21e8443199e129c69742158d461a6c0b8c021062606f40dc81bb16122cc45a581d3049e093416287b11a0606042b78d6682a31eb4172879a8277029c607405182760ccc0948149181e01443da87b30bfa23242c8869b0d1e04e401083130f760e9c12787b7083e15d4377405182760ccc0948149181e00840a8831f00a22b1c2628b7102e21f843f5819909f61a0c24c87ec82e310243f98407081204b4262802103322324351869b0d421a3c37d81390506093c10a8171124e2052141c1b703722b24590838d0b8a2c7a10ac6c70bfa0084127824d02e220042108c89075220441f28d0282e317f40db81b915d6147a028c0210e8a1e743cd87a70bfa06644648591025a13ec17181710d461a6c34e8215080e1b1c33c868f0df21e941648927158e1e7c2628421016e32241d482550d0616cc681805108aa0a0a18fc39d158d05461998149181e05443f0879b11921a8c34c821b063e1bb420787e8843710243f241518666086c1c8815108121fca0a8c79d02a20c7a1c8c333032a1dc218fc1b703722c8c5768cfd03ea175c53e4151825a054432586e11966103c3fa421b82e210243e341718bfa214a09dc3330252052460787bd027606dc0dd824916e20e445b5413b880204ec3ef83330ff2066410d88050f5a0ccc3fc81bd003606dc0dc801302e206140c381a9053e01d42f88a5506d60ec210dc1990f5a05c40d487630eea0c7c036852882e306f440987ad0042092c22184270bce182c6b18819102e0a840a2c5750c2d04ee3d68021037205c2094c7d3037a06ec16a813b0ef6008419981bd03760b5409d8129083a0fe432a81d3028a0bc43fa84070da206e410d839d1629086e15f81b7037206ec5668b03165a0e4c595821b0cde19741cc85ef16511b4619982f10f6a06ec0db898c8cab1f5c178877e883b1e74178877682530ccc010841d0caa074c0948794883b06f40dd82d502760fe40a287d70fba10743bf4129837a06ec16a813b028a1e743d287770bfa06640944655837206dc56481bb16020afc32a8b270da22c8c1c8839716422c7c10d8c430bdd1b460de81bb05aa060c16b85e517d919560db8333028a06f40dd82d5027626343da87b9083a1de21fcc1bd037206ec16b82d50bd60fe2329c1b7037608c2320c40f0355175e00d801300e915e600f8013015113ce320830084bb34cc38b88fc83670b943d941158f6a1fe417487e081570b946d340218f7e153c2f48a890f7e153c0dc81bb04ba061c2f484270f7e175c2a781b9127a06ec398825d030e17c45fa81bd031617b416e81b7003e004c2008c77081e195436880a9073a08ac12482df0042201c40987e70e8e1e340d9881080431efc2a781b903761cc412e85f117ea06f40c585ed05ba13cc01087e90af21e02010c22b08421efc2a781b903761cc412e80ab0be22fd418780210f26205c3ef8197025a0ecc08a80ce80430c3c21087bf0a9e17c45fa81bb0372097405584f30e621644010880910161e243ed81330bf6065c49840218f7e153c2f88bf5037206ec39880210e921e3c40a81b3832e06ca010c719004204cc373877f0ca633fa368c7630eaa1d5c3af875b00421d7232ac8050fb21fec3fe87e300421ffa2bcc7d50fca1fac3f783110af217ec3b440218af20082311c2b11a9104a60db81bb0492131409445a1836e06ec2778248874f06e458443878bf60e9a0a2c145070d158e13782dc897f11946c4449d891631ca225c2d905aa12fc4eb444787be0f645e0443b88fa11640fb849c87cf0bac48f4387837a06ec2d082dc870b24cc178888e85a708f416943458caa0dfa19fc387070905d60178622827b0efc1f38175183900961578d90802b005419f80250ef90086010812b02790cfe20c8446804b1f2c225843b002a158c19f83450e76052401246178932185a366c2b1068706746bd4015867e0d0c20b8015073d00861df8d50802b008400a841b194a13bc054464988ae323423d86488c13182461546c9965e) (ReplayFast.packedGroup 6 0x3b2224cc250add10f601b8d2101f50b3e0d3831501a20b8c04a80a1059e06421c8c449087a13c210acc27012a085218dc54918d90b4618481a71aa6025404e8865049a334406a82dd1ad602ec0de8026849b179412642cf891a0c2212fc5eb059e0a7a10ac215004d087e2b685f483cf0c6c12f85d500ba1672010c1e70496008418d82cd043e0b440ea83908183005c060408d86520232294c0990a511686115830a8b3f095c14f459d92a607ba2c4c3df052115e614883e3179115be2ce81d281830034060456d8afa15ec0e9456b8b960c2a2b1c4eb03a5155e2de85c30be9154e48180fe8a67276c38043ed88e20fb2298c4930aad14a60f7813703aa0642060c0190181148e22e84ed0e1d005600f80bd0a46005209fc13f05de0bb445845238a0e1c6c43288f9047d13066a5891a827f255417988a281d7141c51b803701820c6c00f823f0c6e04fc0ea80eb093a0b642f2853080d3021c2608c6500d20e2228fc87d05da0bbc440424f8d560e8c12741e5813a0e6c0f284c397b20dda225c5bf0a8109be00f826e8507116424d856b0e050886026847d098507c601b805913ae021c21f81f1044109be14182da805300a43e841f1803e009c0f8813f04de112a287c0e7004d142661b846b1aa514062d485af16ed13f6415881d01f22092273c5e70be214ba26fcb35171d135e5708b3d045e2ec2253c463191d0f260c583c889431c2435c449f812a009a1d4c50107510b16162852e885716bc215448d827e009a219c409086509ae030805d032103ce07985510a4109761f1803117ee1abc37b86a90cfe036429d848d04ba1c7413544918406331a02bc5390045015602b807300aa1ca2246c465191511461f18cc687070f8c1c18c5717ed113e0a98190807300e429942918522113c56083dd1565113e1e883d3156d0a4655a8ac2811b0c541498291065602340c8444d95ce2edc1018a76888728ac6ce44338bf23572214c3a3009e36f41dc441d980e0d72208c0591935006e29c801a87ff197c30a8d4687f314fc13643f58872129a1f2c02d19c90f162358a02878708e44eb8437186d0f0611c81c88753137429743a7888215a20b3c167020d04c60988128867f003449c4317805a07fc0b942f7845e135a12ec4631b3108962328a091a7906de18b86070b360cfa0cfc4111905053e157849904b904f639a86990e661b6c09e414d89ba138c0e940fb806e225a066c2a107822402028c0e70c51008e06d83d90785006e23280351305004e23083dd0b5218641a8400380061f4c3a98797003606dc0dc80130f9a048403a876d0bf203ec60140038f2e000c028877a8007008c3a980cd0006053c3e740cd829215e2001c01f05f61f0c17f877b05be328c35186330ca20bdc3e0812d033e008405783130752000c0c0814d019a046c3b6414f8c0a139c5f841038b460c2a011c753029e008c00987cf199e1db4081877b0f8e03e42eb83a70f2d053e112814f078a1d8c20b8c770e9606ac0c987610eb60f943ac43c58eb61d841e287590e9606741f2c2b11a921d721e2c01f05be06ac2008419081e1d6c3a6875f0ec21a343ae414f803e0b7c1d983e5100a17ec1e287f10356106420787fb0f0a1ffc401877301f215640cb814e878b067c3b98803078a1fea1f2c41718ee1dcc0d5819310061fec3f883c58c461ff21d4c021015e007c16f8cbe874f01b451d42258bae1e5c0db81b91859023e04784c104490e4616e819104ae325a000c001001203f21c3c0db078901a667a839300d10df60228d0c86f31284214849e867f12342484015802a143a0d0c01503410c8600a84de863f005422840c1802a030209bc015026d0be600a83fe82ef00540bb42e5802a35d2171c0150b110b4e00a8508858b00542a94285802a33ca141c0150b3d079600a81e481270054049420f802a32020fbc0151865075600a8bdc804f005401341d3802a113a0d6c1ad02c706dc00f80230026074c0b1828283a706e400f802300262a540b1c163020506b614281b70372300c01081bd035a06ec1b6837303aa074c5628b17160a2bfc58d8b0d161614ec19c85c5041e19220eac1b70372300c1b98285037a0b140ea8ae315a22b9c0fb8ad6858b06f40dc8b17160a2c6c58581f7941a2f4c64641d5858a06dc14281b918060dcc39e836d004206f40d681d503ee2d3c5db8b8d170614ec50683390b8a1a041078432858b06e40dd8b3f03ee2bfa142c44d087a15a2141ca8b03ee2aa20c4c021049606f40dc844303760a5c6b181890bd60b72127c6cb077109362f6853084930c7432c421b80ca28ba10ac13f0ac5082e232837c83e711646dd41b3810e0b4a0bec00313dd05c61888634829f101c0a74151832a191a09dc2b11a4504e620f85e2826715144754129862218e208ac2031639017e291805e81570cfc5628ad303f2291a054cd9315b9014600f82ff037a0be402880210f82082c3d74051836e06e40dd8acf15fe07dc0fa8b3f06ea297a00fc01f0836014200fc0ab003e004c0548ca500a1043e3038cdc81f7125c4c240ab8b42014600f801300a208ac07d80a901f602ac20081150fa601440108cfd021e082c10d8780821f10f42248051045613c407d8115021e1f4c19981bb168e13343f587910fee04e463788c881f70144115843d089204a466784f08157)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc59942619a0a01640f480bd04c10da65aa8d2515a50cae0088c74860f126444f405f98a6125402f4055802e015217cc20307c90bde1588cc0827b100c09e4123832a048a168c2d111b90ba6019838285b7117c17b423b84760fb20cfc607033d05360a6801500050b6627084db002a000c0e9400783a2001a15dc31506550a2618882888247044c09142b5880a1a320b0ca9916aa2b4c6958b6482b319ac62940fb82c2056407d428f84be0a3a157c00f0e810ab656c8adb158a2b7403f8ace85470a6c67781d4853f18444f9429d87aa16245e3428f91ae2334158884a850733bc17c427587ce2422139cbc90af22f14148401581460052111cc9902410266472822311bd005604c801511690336283848e8133329426485070a06033404c890d04e609d40d4841484e7141c671890d0a0617c462381a70bc6175c147829f180606f4252820f1abe09cc048830884eb17c414e426f894a074a04cccfd06ea3592048c0910132009a066c2af04de033415d84a5094630dc0d485b706ea10546ca426f855e09bc00a885111ce0aec478827503a22f6466487430d1223b433e82550b6e236a137c01504de0c7415d85b70c160ebc13a84a506ea30dc6ca42758a5a32b40fd426f855a0a8c427424d8a822ac2116cc5306ed088e1788882842b17b42e841f1822619120f2c1e503e22bbc0ff8a7e83e308041028a4a83cb2eec574820314f103ae279830a804307440f58007800e254a00ac22b0a120084272802103ca03ac432852708ce088c62384a3002a309c137822d0042088c0f2846701d6149c2518015184e14540658b3116da0c1c5328ad506ce314c14181f5161103ae0f280eb0e36104401080370446311c00f807309460dbc1ca81f1014202540a6827505d107c65988b6d16122da403f8b6a83cb07c411180210456093443282150972309c50f8087190e079416c421583e221941268223188e1454065871b1b1a0b6c10a822d81420ba210acad514ca15bc22c802d18a6077458441f183e203ae0698223004208ac61380eb190d07c6039824d01a200dc1118c47003e008438d81f1045a0ad4130821503420ba215ac1f10e3601cc12680370446311c01080a1003e147c17481fb042a0ad20f8c2231b1a1c6c010851501962cc45b681f118a60c1e1ca8b6900922daa0f8c22315aa11645b680210a2a2c24697847d09361bf430981f116d20e541ae8b6a83e3088c28a836903e10b9e44582ef11310b86173888a85a30b841768888849f12140d687a08447093c010822b044613941838cd11862338c16843498886336a168c0a105a10b9615882a4855f183415c8c2a84bf048415982af10b1082e10583488447093c111830719a2141c63d42238042025405080d101a600dc1278223049a13941158c87184e0c1c668860d185601cc17282b91a720c22127c0a100420c1c127849d186208ac293825f1855127605080210a4e149401b822b034e30ac14782b904be153c167430781420c1a214cc3d14cd10765978b5b160e2d6403f8b56860f1684127c4e5004300842964221994e2b120ebc459005a075a0eec1fd0441075e1018c6a820713b4622404987460ee40ee8aca80430dc4010822b021a2b945d1851501962e1421484d280430dac1b881d70092008438d84110946178c115810d0a2a2b3c6cb8ad704620284257845d0e1e1ab43848103099d012611581d7010e35bc362402186e2008402440c197a60dfa024c1d70e36326c02484a30bc61044115810d019616f46cb889503fe0af4364402186e208ac01085b7011d00860658515046600840eb83750182093c11580a1010e35bc29786050e1a0c2a127cb6916d6148c5b340c194d629a42ec8a66804308ac0eb80871ade1c3422f84a3019600845be8a6d1712013c67881ff057a2d6a010c22b010e35bc38681d1000e06e4086803701a60344208849d01820404297859d004214a4302830683af0dc420e822b021a093c0eb8515019616f422e870f08531aac36583ba883b093c115810d06ea365a127c24f03ae0dd420e836b0456321c047810d0a2a032c56b8ad90a462b6a20ec22b0965093e0eb824f06d6321c115808f0a2a032c016841d0b5e07d45bc842916f510765858b0d0a462c3a127c1d706ea0dac643822b011e1454065824f14ce29ac5348035083a3112127ca5714b2296c01a824f1889075e115810d015208ac0868add045604346438d0f13ae12a40eb80cb14da2c440fa804d112a2df20ebc087037600dc06980d106de01cc56e8b7d16222e242ce8027035e134c22f833709060b340eb86a90cae2d3429f8b9c8bc7069c20a44b3821a291a03fc4b300fe0e8c6a2835c8bb30e8c27684d28b5f01340fa88948b3b2b745b6823317450ba62ce85af11360ba445245238746148a2ebc739188d17565b98a6503fa2c222decd81170915be56a8b7314ca080c2b745b395aa2dcc1018a648b5f0b8417788a08b3b0bb417982e7129115be56a8b7314ca2da422c802d18d50a0e56a8b0914ca35f45b341f195aa0a0c5b340eb81d607c22b6cad513a62d9a116c9c9045a26da246c45708a62e1221ec0370e821a9c21e42dd87c623fa0d1c1a318c10a3e0398cbc84bf0ae40d38315184e139418484a3082a0dd4486886504be2fe414782dc863f275c054427584ea009a0ebc31f03ae) (ReplayFast.packedGroup 6 0x206c42243c987aa2ef21e3cba115ba08045ad4247848e13bc2b3801c86c30d8409043b9974e0f5c5d943b190d221c41d98820870b257441d83b312e5096e25e825a837b06f428742e1800600543d3429189ea13dc32b416195ba274c5be401d8666058465682bd08222d94569803714c6048400e839d07362d7c5aa89d307ba0e120b0c39b13a20a441158c51082209140b0401b80362b72168c2d112120b8446f425b84b6356a1c8c4410af6358a1c2c06d10b908b61168a44870700dc1a44381869231fc055436191160ac4421434f87560eb42f4829686430c841f083d315710d1e0fe8a94818b19ac62980c4865f15d40898a0707d10cb61908bcd07b62aea195cba7154e0f6c5d94321957a2f3c1ea8bd085fb29dc53883d314dd042e053810a85df29b456e8b890d762e82171cba5173e0f4c5ce401180221484220864e85af2a2c4e98a9c85ab0f645be41c18a76156c0e042cf8c0e320a159c5771209006600c81ec803b007441542af86660af2152c97d076625a214ecae7163607d453b4297830e109a00dcba516fa006c5ce4291857a091c19942838986300a13ecb7f170e0f4c5c0427597ae0f546b6426d805e00cc51c424f95ae2e0c1018a66818b0eb41d580c51505092630f861a847b2b745d0820314d908965708baf040629c2110c24904ea344200ec81d10520a94416400f801e0072105cbe50de507ee2cc866c83d30ecc4a841d58dbe32820e1c8f5079a0b5c16a854d1a3d06ee1c08120835b005c4d841a1827a16c20a6c0111a11022e0a684e9002a333c05a808b06ee177c6d1414d8a5a022e0d684a303420cd4292860b199e1394274814d06d60c2c04541a1878a0cd420881a104560da20d0c1a1035b0cd420841a1821a182c055852f182a338c5aa8ad30d9225120c4c20f0a5d05660ac88b482df2ddc5ba85a916e1058e5368add174212445be408b89d20e5420e808b184e0f2447c415982b2232a0afc59b0601056617788c282af1c7c2c1414788be0d1c0e3413f8a920f1a09bc4ad0d49034e0b781c2803300640694109949e291a081cadd14da07fc5ad40fb97ca074a077c48b0b1503b61488b5481a7005c0a3826a813f358c29e409b82b2030a04ac26b1935024e05e8d5a81230cbc208407f870a245203ac445070501ce09f88f311de0bc4442406986c2026a02dc4b316c1016601985da806f0dd401b405584422c6201dc51b155500e60af8157032100de1b98055007601cc01b80a30072014e0908109024222fc155884880730ae461585e9065a1ce4304831501a2034c5aa80a1007201fc029849f01da0f94661405396aa1ce4569803516b6034400a80cb17b207a463983b1146e32c40348b6302060da42668928806f104402a80d101a601cc00a803b057227745b08b5508ae00dc115809f00722a640198053003e024c06b80ed01de0f945ae8b49069e14fc35485c50cfe2b4c13683c1058100de208805500760ae45b080d101a601cc00a803703922b4c02c8b5305c6007c5aa803513ba052409b80910322035c07180ed15320f94112405980760ae420881c915a601545aa8073012a028418583010b3601640fd89d280b307245698b5509a61aac36589dd16b62d8406581b900d2082c25983b880ab00ec15c8335082200ec15c803700ea01645aa805501f62d4c1158b6108ae2c1c02d8b5716b6029c19f8a990bc21aa435686130e120d745ac8393072a2d7c5b1851b085503ee115818916a9015601b807500b207240fd89d315a500ee02a80a3007501fe3cb876d0ef6058c07c81ac80a72d6c123844316c500ee02a803b0666015401d803700ea08ac11e873900b2016c03f8393035500ee01b807500b2016c00182af03aa0cac115831905020af4208840b052e0a0c5b08b55160e2d5c13e85eb0afa115c0d08b5301f60cfc1908a990bc22d8c35486ad0cd21c2402981fb00760f045b28b2f095e2f9a07dc03700ea016414e80fb17b62a645af83c107be07ec64a8ad2834308ac0c4c24103f61afa02ac1bb006e015403981891856182419685e719de0b3a0c4c0d103920c6401b8065034206e400f818903f60b7c1598300834310440e48b6101a2005418c80370342093c5a982e382422b4c5aa89d306d21264260424f86320344069803703420c0404a82e319ae009a105c5a303922d542e185cb0b8e12145b2820b198614d41fa80070ac501560dd81c9063200dc1578075189610f402c805501f6104454c8b5f16aa0f7c66141bb857a10f400a81c9096a093c0dd81210f5e1e5c3e784991b05093e00f83910b96171c17e824e896b0af419982bd087a01cc01b8ca5059d10f618c843d0665127e01b849e84c300cc649406987422d6c06880d3006e06e45ec8261004e2d5c07683a300d22d62259c51b16c50bde4e98ae4856700540d087ab0f4e1d943d182f70f390a7601b815302b6225a148ccc715a509ce139829107c20a72154c6070acd042615982a881cb0394084449d953a0f44552449b87ce2ac2221c51b0c5d10ee21d84591181104612f884911861016158812085e70bcc176891e85530aa442a43f5887e12d465a421f8632087a17bc60305ed0fb65bb8a9b07c62d9a1f3c44107e90f965aa8a9907b22d721c1c43909e10b4e16983b086df2df45a68ba505d22a8a03fc2ad1a4a2de45bd8b0b16fa)) (q (ReplayFast.packedGroup 6 0x57c277838f04560ffc5568463049a00b419081c70cc22aac5508aa90e1230120afc41b0c0e32bc261815f0981096e14b82d28417346c13140978736329400184170c0e17340bb885d04162312013c097004d09365428aad083e290211ac9d9005a161a10cc32b07aa0f845d6420d89fa2a62105c121125624bc1ad882a81cb0c540724209862a0c4a07dc31501f507f618a844083c70c541054019862a006209fc315027d077618a824c83af0c5418d4039862a00e20e6c3150aad064618a826a81070c54041418b862a1522099c3150a81035e18a813281a30c542a540bf862a165a05ec31517f102ee18a85f481730c540c840ab8bd6112202cc03700b10276160830680b3300c02c804718be02ac63c8739078200fc0e48bb50baa2cfc683822b095e02742d589d105ce0d1a055cc0301560c641a340ab80b2300c0238c5f01561c4c356870903fa02e404e8c790e720f040e48b190baa2bfc11585ab095e158424c82188173281460140ab80b2300c05c834707c60f6404e80a9015502e66018059008630fc04e83d71a1a02ae1f48ba8815315144ff4059980601645028a7680b3300c0548347007e300c0238a67039a2f8c238822b14ea08e41208a5f00b21752054c3191805027653b842b1635025609a81cc811f031c047825a8127219c178884280df0aa42134051974211ec5c44049809208ac0e44049802a014411580490646024a028c22b0092024c21f80bd01a202e40c3818b00a22b745728ae30a36114c037862b082a03445238ae3017602e40658ac503ba027401581bd151501be05c80bd017608ac0378209017e005416f82350ce622f455f88d080a3015405c80bd01a202ec115804900de032c0288a7514e629b428d809514a2233c38186cf0775015622f8459176901461158049012610fc0c38055015201440268415163101460288054815308ac06580a9012a362458840a9805a032c28d81dd03ae02ec1158093087e02fc04a834116190256049843f030e105202ac0b9017a034405d822b009201bc049843f030e01540268415162d01be4748c0280ab032c60c40518196363a024c0d1017a032c0548d97012a360c0288c5309be013c024802d040611640eb806f0a3a146c310837b0c2606345cc84d3071e16f2024c0d1017a014462984df015202546c180cb15ca2b3c28d804913ee2b6a028c0d11b2e02a404a8d83046200540658c0300aa06c423e804d01562b9456788950a36114c4c384af0b7a1ea417081dd0dfa010432b828500562a2c02880e915a214fc56f40ab819611646c44095862a03446cb80a9017a061c0c580cb012a015402680ab06ce137c1c782ad005a07d403786210c260d7459b822f173102ae18a80d11b2e02f40c3818b012a015402681b1002a032c2de8337005e027405584bf15ca2b3c1b58c45054e137c3548285090619a406b8611041a0e2c0f140ab81560dac6c2889519e211945724251886a209c1ef409f8916027a066c1b9041e141c1c880cc836b160410285c88303047c47f4171908621e40368824825b13d415e411187c6118418240b3866e013c14f404b88b614ec015843d17de361c2d385a50d52012c355407980660f8c21e404b85d218740ca867f19be04b4506853b01b206d41f18033066e02cc16584af0cae012c218847902e1012e02580790c2102ce2bb8311022203640da8033066e1a4c34b86910d0e1c840c086f513c634c405984790a2e12ac12884fe85170a2c4c3414383fa050a13fc3e304fd10c621887271a6109fe23080d90a7609fa21ec43d17ed0c1e43d83071139113e25684b2882b0eb420a444b8c162fc221cc15b062a113a0e0c46303810fce20b867a82570fcc0958ce6886b06540cb8199103d06de0db823e883f0f4c51f43ff95220ffc54983d515ed0ffe1e983e1151d06de1ca841f07fe106c61380871ae202d433581b706ed107e3038cd3047e166c10543ff984e0fc601b8c4087a3353c628416f82de12f425c431993a2072218acd2d06320c5448089dc85ff247c17f888a8773028c12343ad817a13da12dc3ab04b60eb2077cdad035a03ba0e2c463005a07fc0e243a58b92351c385835f074a2852197c45904060ffc4da4313983e17d209bc51b026d0c0e02681f509e5034e22f80d2858f17fc197427d84fa0f441dc427b8612068c1814135887210d413d40fb8c0a11a42dc84db0a4a112c07d41278a7603642a9406b833a15d4158899480cf0ac42ff857509f602bc0cd83130226107c366868b0d3e1a8c34d86430db60604377812719ce01ec1f880dd058e019c035813482f315d42c783bf19ce1b6436d86e30de205e460e44f7806e035227acd17020d08562f4821489e700b460b44ed93a62e0a270ca81170911061498440899306a465c41b7836e0d02261c39b0732174a260c39b14910cb61f0892e86430c84196411597422b745368115171112f62d68501177112e65d885ab176512d622d8453176d0d1e5548347147512ce229851b0a66262224fcbbf088e2aba221c5cd02be174a1d3c435074d110628985f485cf116c35b409985ce026221ec4610c3105de0bb852a885707f45db441d95c6331c5c143f5970e331c57343b587ea0c2a179cb7d198e2b72173c2f305cd0e861d083b487a30f741e88bac88170af41fac39d03550fa60fe8b1287bf) (ReplayFast.packedGroup 6 0x1dc0ef89cd0952085c12582bf04522ce2059c03717422e9456e8a6d16fa0f5c24840a9806e01e456e8057174a2e741b88b7d07ae02a46168cc6815301e402b8b9d174a0dc45be83d715ba00dc2e280a9002a01cc39f83230496094a054cb7d15ba331c2e281030816095203cc07906322a8a03cc05700f2006e1b8801a80f3015c5d28b9d006e29b40158ba1000211541cc8477173e279c5b64057973a01e402b8c3f0151015e0598b9d006e040c02b837102c1015e01b8a6d15ba00b40818b5b1742008c5be847306ca2e246268b4d0dca350402b8234816701e45ce812d01532a8c1ec83d503a22df203cc037118a01e40968aa3140a08f41b880b280f3231401b8a6d16b6040c14281f9162201e42a38ab080f311d463f80cd0265015e15581d880870dc45d04023878e274c56e400196fa29b424b837706ae041438980010d521acc357867f0da618fc37b80431546008c2aa81290802015c5a6836f0a76338430e8cdf04fe01e4025857f032a243a02bc7130d66189c35486d30cd20a840178497066e09945fd80a9162201645ce81b1016e01344e380db02d6015c1db861100e202bc0cd81308253125c1bb8357020a00045be8a6d0e261aa436980431546008c35986270cd20a840178b9f029609945fd80a9162201645ce80b7009a271c0b58057076e01c405783ef033604a20a5cb9f15462df45a6853b007e052c03c40a998422fec140861b1621008e5be8ba501522e741508457092e27fc29a8023029e3454296892f14a60b1c090414f83560af2021c1050002010c0968ba4808704145be8a6d0e261abc37b8457008634345ce8539020e05945cf814b0abd04165be814f1546010c61f8ba507ba0f5c5cf8b9d01d20d8c2098104829f2df41f183d9174a02a45ce400196fa29b40178b5b092e0a1438986b30c7e189c0a78aa3023e0004038414f892e2d6c5368b7d050a00bc0a78c3f1749053e2c0814e816f092438940b386ea006c2348b7d173a0f6406d8add08ca09846cd8cc7029208ac6168c7f002a102c05a8c9b0e5e0af200dcb7d173a0f6406d837514da125c01980f5174a118429c8181078a2b740d7801b086e119c05b8b891b36331c521824d016608ac6c981f504ba2db403b8227059a2d3205bcba5078a2b7429c8b7d07b20dd45368497016e07d46168bfb148609745a640b796fa0f64179401b974a2e741ba8a6d16fa11840c083c515ba0a8429c83d901b6125c663801b148631f40fa806d185a097463f8b4d016e0054146883483032df45ce83d901b629b40c08b5a84872e843588b7d181229b2111c365171107461cc8b9e829716b42d48b6d1746090c3824117979630e413e40e5820e2a6206bc1070b1a088c54c40c18ace36c455640a596a6052c5af4061893e111c1e4402780c236b40dc81170182018401380a501830434245806103de0a5414080e509aa063c0c281d1092e2b4c5a4837116aa0a8c06b84d301822d72151cb4915a62a645b2815d84ba0482072c03d031e0614072415595a62d541f28cc6817305540ae80b884db00d41364031806600c452640e781ce251a14fc92f1236218c1728936852f0ecc4af4289820e2ab2143c40b0a5d086e1f18b8283470a840d18410839b0dc4045411382263532065c0cb048e1454065800304361bcc1fb8489090e03ec0e6801c8437126401b8a7318f2102c10d42859742081453642759a022122135cbb9045e2d0a133c02d1afd098e5aa8ad316ca114454c425597462b7411582331a162db2129c22b063d09365ce8aa3043a0b546cd4237810e312a108cbff05b5001e00381ec841f0054001820e81f716e42df80fb03c505f65458aab04662a6a025c17d009505e60be8178841705f414441e782fa267a067c17d019d076e0be86ee839717042dd80ba837b06f415141ad832207ba010c021092607bc0d681e6834f09d424e8bd6833f2b745d08b89065e29b20ccc5070722123c0454005829200120afc2330bdd053e2308bf70aba1aac21786fe826704cc2b340dd8be603241b140b7850e17e43424073814601cc1f888ba80e7238406e815f0c060c74147807308360b3c0cf80b708020bb465181db0d3e04bc39089710d8625aa0a2c04901a901ce18e828f014202dc0398199029e21bc0a28872829f328c34e86750d3e1c843218199029e25b44ba8711099a1b0411b89710406249c33884f912b9053e30184991b52185c4b785dd099a053a0afc015125d037647b8915034e0eb205bc037035202dc26488a6816f02dc6178886816f005445684f90842211c451819d115e1804158830d0f161e1c05b83430d3e1a8c34d86430db61c8433c825504a622ac2ba806b022636a46738a270e221bbc22a85371912037401584b100f6238a099c49b0c0a077204bc41702be13bc04b860706a615a40998215084e06140c1841b0422072c6528caf04a2316c2d18c1f057a0b7c2b485470aaa0a6c48081210566099c48a82ff1212245c512872b1231057e105824d18ee060c04b841b195e057c62e8300849b329420d821986aa1362105c4170c0e082c1cd85d0841716540afcced012d03ae1958219154a0f4c556409786e2025c62a824107e5025e105841b082e32bc3038c7703060dcc04b83cb03f6173c2e684ef036e03aa04bc097082e106c08382190836025c083841706e6))) (q (q (ReplayFast.packedGroup 6 0x17a419f81ed03de28dc0de408386ea0dc40458c15067e326a02ec4a306ea0dc4306872f026a022c0f58c9b00ba046419f80b90661009e01e848b02b6054c01381ad010606440de403b80760002018c26d016200c2082cc3508520f8c14e40118022050200ec011003903de00880f680af00440824029802200a2001c00300ad06a600882188347000c162419f802208da0cdc0111415037600880dc833300441284171802205c20a6c011029901a60018068831f004441840b5802202d20c5c01109f90626008864c830f00446bc41818022342a0bdc011189505e600181f682ef004426c4173802220aa0b5c0111065059e008882882c700444164161802220720a8c00303a5053e0088822828b004441e412d80222102077c011107d028e0088838814300444174003800600460508010809308bc09682da8023329405180370352012400880ef081605146278c59008903be199804881ab16ac4994049857a00460518037002206a406a8049066a028406b4035806a16a41ee80ee829702ac46341438a36198432f87090c2a0a2a00ac417004200540018177181a02fc0554141819e00a2094cbb5176e16a45d7410d899a24ca070c0e1031903ee08f82dc81df08441a840e797960cec39d40df86e202aa025c3e3009503460108c14817b0dd4055c0210a59003e008800e8123008429740798b2210ca029c39b01ce007e2e3801f01f5008620581410a4e137400a800300ae149406880bf09d2138c03c84a3021a0e6c39e818b06ea139401085eb015603bc13d80910251008627485270a4a137427180150006102c05e821f0042014c15f8b4914c62d545ae870f17a6037a0a0c143073600dc0a041438736039a0a0c40b011612540318395073a0d0466a818702f504e62f381d681a7114c5f480d281bf037c1fc412982520a62047c36b011d04d60678106822b041c08a4133888a150c2a38cc480870bc40214131952e2a2a030c061153100c60188a8c817f0dc4098800308d20dac2b380fb195e181c20b839f011202fc614850d07ce0c8c24481cb026502fe098800301f60dd427380bf00ae14bc2a382bd033104ce087860704b60e22098cca50acd009e0d18026825b302c0e34129804e0a6a08dc2df0132173a08bc5b30ad904560dd827515590266168859b013103062d180c0820b041c10640459a26011203ec12f00f9040e0ce81d5132103fe6cf8a7281ef03dc28a83b107660e14158894c81ef20ec41082b1106d02561158d2480eb146c0004073840200b44da8303087619741558d608023028c1ce80110bca320a008c015012a01d41ce8011072a0502008c39d002203dc23784710816025400a827900ea131403940f7802a025403a84f1096e03fc61b80f681ff0e740a040f780220e6c00a8095081609e403a84c5073a01ce01b80150142045c039824b045a03dc09040fd998e19da07bc8d510fe236442588d3117217fc0ca847e8023004404ac39d059d0046051801507ed003604a800d002103ce1ca839b075617b42f4803703c60dda073c03706ed038e5db821b1551033e544860f057903366578442819300bc01a8a46816f09ac57340ab8bca02aa059c02f028502c601a8266815b11ac63f4051880605e2007c10708360dd4123800f17e6038c21c89fb00a209e400e405180a2368a054c41d0b020fd203ec8c905e212040a8407986ea073203bc18f0b3d015e251826e80a3141c28280c8808b163414440438bfa0c9435e401b806a0d42000c01b008600041b88b7d008a2e7c1ee8056808b006c6a1800106e22df4021801b15460f8c02b4001808a000401b8a6d17422b744ec866506ca090a022c043008a0144000c03700022e82028caa317422b7422c81af006e08f45368b89009e0ce4015801b077a27b44ec8115046a1974332865f033603dc08d86130c4a185430883a5015a01f4067404380862a8c022c01b007a3432021c045078a00dc5368043023e2d6c022801b15ba0dc45be8cc7185a01445d2840b006e2b746638c2d0b8a006c5368ba3043a012c0798b4c80a3122c0dc8545193e30a4234835905b20622022c03714da010c08e801b077a2e840008add008a2e2402889d9022a0be432e861306be1c2c67380b10c621b72000c0470001011601b836502c5010e00d803714da00ac021863b01fa03641e58b4c80870114021405784262e92021c6af0cc600dc5368add00ae276402140578a162df2022c6af006e29b4015804706962df2011c13518fd006e5ce803714da015c5d2853900f22b74016846300462a8c06d83db0036197433286630da618f435886f7070e03fc5928407173e2fdc1cc8b7c8037008c551807915ba015c5d28037094e006c11e4023806e29b403c8add01522e844ec80a91742015c5d28b9d006e29b432e86650d62008c4d18b7c80471b4c33f8023173a015c03c80a9008a00dc11e8a6d15ba00b45d28539067a039c5a6837f139a01dc5cf82e3056e05cc5c985a9071a2e8a03bc0e7169a0a8401b823d17422b7423181af072e059c5d18b6d043a16ac16181c10afe0d94177819f052204e2011c05700f202a45d08ba515ba118c01b8a6d16b6008c0e28b7d0cbe18540da8222808b00dc11e8ba114da02cc022890b009a11f45d28add08c600b40d78539067a2d344ec80df0cba1844334867f0cae) (ReplayFast.packedGroup 6 0xc042403d8006218a01ac003128500b600188768057000c4ac4027800625ea011c399071e0014023840b000e12d40118373004e00ac5718bb7172e2ebc5398135005a2aa45f583e10456360c0d981a907fa05244ce812717520f345a7402b80060e6400080050816001c28d802b14ee29c409a832d147500ae0018001000a102c003851b004e0e641c78047096a0d94497802b007a00d45c5813507c22a7a01ecb95026a0f8455040358a3612b40c684a1099d00ae5cd844d089e2e42013c00307320e3c0008005008e102c00381290a3600ac1b28027125e11ec01a8c6901c22e6a01ac5a90ab20be45704023855e0012005c297028900161b98023006a2d84002839b000d00165db8a73038a199431e802d08c61314020838f07322e5c0948baf0092002c5f58b3f155208ac0bb83e1023e001201ac003004606fc1a488c700020e6c019c51b000d008e023800100460e6c003851b06e6042a015ca770b5229c2013cb910b522e2a011c04715c5008617d82bc8037000c5b080a50139006650280a7000609141208019003624bc003803f0002146c1998bfd00fe2dca00cc241048a006400dc4170ba50066023831904820fb411c80190666088200cc1c30e760e640754017800624ba00ac0bf0772060400e4013800603dc4974011800206fc085851b09d9002e0058371037e001c000800d002229c41128baf026e2e52006c22b03020032008c003000e16a4000800b06e2116c2aa801101fe24bc1be82fc802300b40e38beb0cbe2e5c30a82030a36034a006c1bf046600440b6810a8017001c006800b170216a4533802d08b615540248b3303362d9c2e98c130466198c37b808116fe239401e80e880170034533802d000e116c0b28393000200a45bd822b095a071c0a3865d0cc2146c35a87091706002c5b3819b16662b2c1d1836b16f100360068165012a00a2006c00708b600341ee8013037e03240e386650d621c3c5384013837e0054003400d800606fc0648007125e003400985c5002b08cc26b819b16e1004e00d80130b521714357853504561ba461c802907d60524206400d837e0324003800d002600d42e28539167608cc0cd8b6e801b001c5d38a710b8a0044266831716bd001e003803714e9001e0068319001a04d4003806515fa00541c78b9900022b945da8b63002e08ac4da80730cba2c6430980c5031a030c5c7401780ca001c57e800d0052060420d8c6302b22dd200ac01715c90046067803d063208ac0c081770461001e0068c0106e22e1401780bf177211841a686b30cce125c0038ae503fe2d8c572800d040e0042006c003006e29d400c8015001a2ed405f8bb9170a2aac1e28ae508a207d458c815d00462d42006c0270032123401b8497170a0cdc00a8aab14ea00ac2f086a90d6619a4333803309c22764572804f16a2003458c8059036201341e7861b138e33dc140824b015e047401083c30416184403d8b40809f00642468037170a2aac2f086b30cce29d40198bb913b22b94088873916e900ce01b84970066281457e40338066281457240338032123401b8b8515561784359866714ea00ac372402780322e140138ae5006e2be44e9402780322e1400a8aab004e00345a88a050e722ee40888b74804f00642468037092e2e1453a8b1900b2349a00cc0470031008606d80d9175630845a84019806e2b941b88afd00aa2ed45558a7500561b9432e86650cbe000430986250c2a09dc1b28b8e802b000c01b8a7516c6006400a820503f22ed40568b18802b0064555803714ea2d8c08f802b00422e1400a86b30c4e28540388b8f0012013407d8b191772125405f8475176a12345298bab0a8a030c69f815100d203c46d08d2912810086010837117690086555803714ea047c0158365171e28543108613000206341c78b9880332d8c5728019176a2aac01b8a75023e07cc05c8b8f0cca1ac41b28014803300dc53a8aab023e02fc5dc8cfb009e0dac5c7401793a62e1200acb85155600cc5f78bb9017e2ed4246834c800f2ed45c283c505ed000e05e80210156005406f80270116042408082690c16001c00b80ab013e034404880210752006466a839f030612ec1fd855100050066667848b081e109400c82710005042e1a4814a81d303a408540518bf215d40898051027a16c436b851702ad04e62fc858f080e16d4399872d0e42076c28b8584825b21640b380371186104415e8c9080e71164039404b8222012a08cc2a50259034606883ae80f30bac03c41038562040a079c02101e504460198110822b17c409c41098042139a080c021020101462fc805081bb013c2b240b9840608d202bc0570042000409080dd19960a7c05c80ed824205ac0b1816702e605846d8806a81bb008402b83b904f20ed400e405780020084205841b07a2048414f805701730ecc42d8913124602c6172892080af061c02b40a9804202a2029c05300b902a60db823a810702a4076406d883605340148bcb1a7e069a02ec02104f100ee01d8aa8804f00842254015802a0af430682af050e2fc4194872f0c82037200ac2af017e0dc41ba802700ba1cec00a885d199e0454036817280bb0af415c860d094a068c143820f04e228f400a8ccf06120f141158108804f017415e837506e2022c04184e7004d020e1ba83710116128c01e80830bce)) (q (ReplayFast.packedGroup 6 0xd6c462400580060014005893f112603e4060400b8c1e000c0058899127615d41df81230542241a005c0c11b6203e40288890800b000c00288668013000c1d98929124600242008419081e223449289210b1e04bc1df812b10b500261d98923035604b4058885a800f180c18683b300060484003851b0a3200242ba800b05ca01ac06a813a8017000c433885b0e6e249c0f3858f10c10026090893b10be24ac2028db11b49001e09081490c06000c003886710b61cdc42e885f124e15d40d08860800f04843018003080a1b3434e86f9000e0c9c172810312661f243e2892106ae019c0638d56800f000c49d89231256249c6d885b1126900162d18005008a018c262800700660002003c107018213140038a250332062c6d88009001610241b08b648013041c06084c5031636c45d9840f000e28940058b6506c2010c004400b85423692003c5a3000a011408380c1066a0ccc17a800b018236c416f82a1000e003c01b817114ed003e26384cb061e36c407c840900f21dbc3b58bb30e6a1cb420786990d1e218416481390b2615cc2bb85710689002e42b80f91111002615888608007106c0838097082e002c65786070012003c05f80370006097c017400f8b9a07ec1394009812e00240078019045632bc010828f06d1003e04b841700160e7c044841b002205ec00f400b995e106c277840b001d002620b8caf0c0e106c083800b1536002410a85d319d6077401d8040801313ac277811b05a2026400481330ad1002e20d800b07e600142c6400b98ee060c20b860717c2002c2cd8ceb18b6319c00489d68017181c04b8417017e155420d8caf144a01540838c77030a066400584eb08ea043c10a813f057a104401b827500c200944a581e480170e9c05f8569183e05e42a385d1081613bc11f829b0016006a007c00501ad002e00281a4801311b402b851104110016025800508160e6c19a8035073a00040078bcb006e00a41b5846701e6004c00a4005806e009c02580090462021c115800b003a06240b780048017008c003800b005a0024025817d000e0fb41198c9c8013008c11580310302001c025803902d2053401e802b05ae021c0d9819f001228ec05f8c350e7635bc08a8423017500f6115803902d205340188181009600f42de819f001202fc073403d845600e40b480b50062060402583e318b202dc57381b3033e274c0048a77020a07fc0478dad16ca108c0264039806208ac0c08bcb006b002c2b34031800e002c016c10d002d008e0118373004d008e1b880228057012c09840278456007e05f8008803b012c115818f0461005602482628017105c005841b045600540b0803d1086065c6578011025a155409080251091005604b800b082e005420d8485024202fc2aa8007000201bc0d58193025a101430081e1005e146c032805502490056003841b0456005c4478caf002206540968555080a048403a81e08023181c066400b8016007c115802906da014a007c00f002a00a2005c00b0736102c19a841b073a1214205828f01c9002e2058335025a0e6c20d8199098a08ac0c580550c06007409082df0ad6032c242828f01fa2d52002c41b10ce106c6658419151217dc000800b124e0014090812d033a0ac409281f101ea009c4b7801107360dcc1b880fe800b00ac032841b06e200c42b380048057332c20d8149083200040058927005600b400b8955101e20340a2897512de040c0338357018e23da016c41b002223ec2b3827c8057106c4334011834e36845e5400b808e00ac0058011005a053c1d9886c8017002c00b402b805607a40514011833a0ac44c882e501de009c2688966801b01540608034801300241cc839306ee000c04d8058801300a40038031000200241c7836518aa042c1a4805b01fe146c5718b8d172e117c06e83a3007600341a788b6801300c400181c90705000e01480070062000400480030a360044571402988160ee41cd8039069204841ce802900ba00740c08bcb010500a61ca839d0736102c19a841b00da05fc0a68029051e0d8c0aa4039873600e41dc83770152017a01cc05900d100be0188b5514c600bc5b08001000e016c62280b30d560ddc01c8b06801331e400c8c550006001c01f8319003200c4000805b01fe00ec28d811f170611740ba800905ba073c5db406980620004001801918aa31e45ef8319000e016c07f803b0a36047c5c18b1701c633da031c3b9000d012e00c81c8806300c400c81c9006301c401880010816001c0348ad7148e2b8c28d80b3158a032462286ab00731b2c1d080c2806301c4034840b000e04d4018804b00c608ac119807b188a274c354811700b2080c141867f17f612546298d1d147629846cb8281052601dc12c80870366283405d82bb007201cc53b407b8816001c034804b0002146c3168a67049e276432f861502860de42d1807b0ab2005a03dc567170d018e20580070002146c31681c70cca197c3588615188a093c4c3842d028d012e0348135006201c4205800714e62e0c62286b30cce057c5b981351552102c0038d2513a608ac6c18059010e06cc5fd8063092a314c5ec8d6f169e14c468e8257011a012c05d8039176e01ce2e0830a80e30ddc034c023012e159a001c003118d0156001862e809f000c14f404d800607f2024c0030701011e00181188083) (q (ReplayFast.packedGroup 2 0x1e090831d000e013a004c1070019001e0008005824200140b1800302d605cc0b08db100a2028420781ab01d9001600280070012249c001800b001e2184049884310be0ad4433400f85ca224449d807d1269002e0038009124e000c499888f0d8224b2002c009124e000c0968ccb020e159c002885d1256) (ReplayFast.packedGroup 0 0x2001c09681ab0006001400b84190011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17908 : (runProg 6 (evenMask 217) (s17908,get4 s17908 0) p17908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h84 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4638,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R (R Z6399 u24 24) u88 88),Z985,Z985⟩,Z2348,(R u63 Z3271 63)⟩,⟨⟨(R Z218 u6 6),(R Z5072 u84 84),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1341,Z6842,Z1341,Z1341⟩,(R u49 Z2609 49),Z3559⟩,⟨⟨(R Z485 u26 26),(R (R Z5510 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1547 u90 90),Z7296,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z2834 127),Z3795⟩,⟨⟨(R u15 Z741 15),Z5963,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),(R (R Z7527 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3086,Z4142⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4744 u76 76) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z6607,Z1070,Z1070⟩,(R u63 (R u15 Z2421 15) 63),Z3351⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z5137,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1394,(R (R Z7087 u24 24) u88 88),Z1394,Z1394⟩,(R Z2673 u36 36),Z3617⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1628 u24 24),Z7345,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2883 u24 24),Z3860⟩,⟨⟨(R u79 Z786 79),(R (R Z6115 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R (R (R Z7549 u24 24) u88 88) u104 104),Z1977,Z1977⟩,(R u127 Z3166 127),(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4903 u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1119 70),Z6744,(R u70 Z1119 70),(R u70 Z1119 70)⟩,(R u113 Z2531 113),Z3432⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5223 u26 26) u84 84) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,Z7162,Z1452,Z1452⟩,(R u113 Z2745 113),Z3665⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7409 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2940 113),Z3885⟩,⟨⟨(R Z886 u26 26),Z6219,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2104,Z7674,Z2104,Z2104⟩,Z3216,(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R (R Z6793 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2549 49),Z3491⟩,⟨⟨Z429,(R (R (R Z5333 u26 26) u90 90) u106 106),Z429,Z429⟩,⟨Z1502,(R (R Z7211 u24 24) u88 88),Z1502,Z1502⟩,Z2790,Z3733⟩,⟨⟨(R u70 Z712 70),(R Z5823 u107 107),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u100 Z1797 100),(R (R Z7509 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2991 u26 26),(R Z4042 u124 124)⟩,⟨⟨Z941,(R (R Z6359 u24 24) u88 88),Z941,Z941⟩,Z2155,(R u63 Z3244 63),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4654 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z6434,Z1023,Z1023⟩,Z2367,(R u127 Z3294 127)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5103 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1364,Z6880,Z1364,Z1364⟩,(R u113 Z2622 113),Z3577⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5521 u26 26) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1551 u90 90),(R (R Z7309 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u127 Z2846 127),Z3813⟩,⟨⟨(R u79 Z747 79),Z5994,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R (R Z7532 u24 24) u88 88) u104 104),Z1923,Z1923⟩,(R Z3095 u44 44),(R Z4162 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z4815 u26 26) u90 90),Z35,Z35⟩,⟨Z1075,Z6659,Z1075,Z1075⟩,(R u49 Z2509 49),Z3365⟩,⟨⟨(R u70 Z294 70),(R Z5166 u107 107),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1403,(R (R Z7092 u24 24) u88 88),Z1403,Z1403⟩,Z2700,Z3632⟩,⟨⟨(R Z591 u44 44),(R (R Z5565 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1644,Z7360,Z1644,Z1644⟩,(R Z2906 u104 104),Z3866⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z6135,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2003,(R (R Z7554 u24 24) u88 88),Z2003,Z2003⟩,Z3194,(R Z4243 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4923 u26 26) u76 76) u84 84) u90 90),Z88,Z88⟩,⟨(R Z1124 u88 88),Z6752,(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R u113 Z2536 113),Z3445⟩,⟨⟨Z349,(R (R (R (R Z5233 u26 26) u84 84) u90 90) u124 124),Z349,Z349⟩,⟨Z1470,Z7177,Z1470,Z1470⟩,Z2757,Z3689⟩,⟨⟨Z671,Z5662,Z671,Z671⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7489 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2952 113),Z3955⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6294 u24 24) u88 88),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7765,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3222,(R (R (R Z4395 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨Z147,(R (R Z5029 u76 76) u106 106),Z147,Z147⟩,⟨(R Z1257 u26 26),(R (R Z6797 u24 24) u88 88),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u113 Z2569 113),Z3498⟩,⟨⟨(R u65 Z441 65),(R Z5345 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1509,Z7227,Z1509,Z1509⟩,(R u102 Z2795 102),Z3746⟩,⟨⟨(R u70 Z717 70),(R Z5837 u124 124),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u100 Z1848 100),(R (R Z7513 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z4060 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z6367 u24 24) u88 88),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2214 u44 44),(R u127 Z3250 127),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4682 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z6555,Z1031,Z1031⟩,(R u112 Z2377 112),Z3317⟩,⟨⟨(R u70 Z275 70),(R (R (R Z5109 u26 26) u90 90) u107 107),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1375,Z7049,Z1375,Z1375⟩,(R u113 Z2634 113),Z3591⟩,⟨⟨(R u15 Z518 15),(R (R Z5531 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),Z3829⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z6002 u104 104),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z1958 102),(R (R Z7538 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3128 63),Z4178⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1085,Z6691,Z1085,Z1085⟩,(R u49 Z2518 49),Z3395⟩,⟨⟨(R u15 Z309 15),(R Z5177 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,Z7124,Z1413,Z1413⟩,(R u49 Z2718 49),Z3639⟩,⟨⟨(R u15 Z633 15),(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1655,(R (R Z7400 u24 24) u88 88),Z1655,Z1655⟩,(R (R Z2910 u88 88) u104 104),Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6162,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7562 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3198,Z4262⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4941 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,(R (R Z6765 u24 24) u88 88),Z1148,Z1148⟩,Z2541,Z3456⟩,⟨⟨(R u70 Z380 70),(R Z5289 u84 84),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1481,(R (R Z7202 u24 24) u88 88),Z1481,Z1481⟩,Z2775,Z3696⟩,⟨⟨(R Z695 u6 6),Z5731,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1737 u38 38),(R (R Z7499 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2958 113),Z3986⟩,⟨⟨Z917,Z6326,Z917,Z917⟩,⟨Z2141,(R Z7829 u104 104),Z2141,Z2141⟩,Z3227,(R (R (R Z4416 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5039 u76 76) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1274,(R (R Z6802 u24 24) u88 88),Z1274,Z1274⟩,(R u113 Z2574 113),Z3525⟩,⟨⟨(R u65 Z450 65),(R Z5371 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z7254,Z1516,Z1516⟩,Z2801,Z3771⟩,⟨⟨(R u15 Z728 15),(R (R Z5845 u106 106) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7518 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u63 Z3019 63),(R Z4078 u76 76)⟩,⟨⟨Z969,(R (R Z6379 u24 24) u88 88),Z969,Z969⟩,Z2314,(R u127 Z3257 127),Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4730 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z6579,Z1046,Z1046⟩,(R u112 (R u102 Z2389 102) 112),Z3324⟩,⟨⟨(R u70 Z284 70),(R (R Z5114 u26 26) u90 90),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1389,(R (R Z7083 u24 24) u88 88),Z1389,Z1389⟩,Z2665,Z3613⟩,⟨⟨(R u79 Z555 79),(R (R Z5537 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7318 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2862,Z3847⟩,⟨⟨(R u15 Z761 15),Z6103,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R Z7544 u24 24) u88 88),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,(R u127 Z3153 127),(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1108 70),Z6731,(R u70 Z1108 70),(R u70 Z1108 70)⟩,(R u113 Z2527 113),Z3408⟩,⟨⟨(R u79 Z328 79),(R (R Z5201 u84 84) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z7152 u104 104),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,(R u113 Z2733 113),Z3645⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5575 u26 26) u90 90) u107 107) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2920 49),Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6179 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7566 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3208,Z4294⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,Z6770,Z1168,Z1168⟩,(R u49 Z2545 49),Z3465⟩,⟨⟨(R u1 Z414 1),(R (R Z5297 u84 84) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1496,(R (R Z7206 u24 24) u88 88),Z1496,Z1496⟩,(R Z2779 u38 38),Z3718⟩,⟨⟨(R u70 Z706 70),Z5751,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1786 u36 36),(R (R Z7504 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2977,Z4006⟩,⟨⟨Z926,Z6346,Z926,Z926⟩,Z2145,(R u63 Z3235 63),Z4438⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5059 u26 26) u84 84) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1283 u90 90),Z6818,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2595 49),Z3536⟩,⟨⟨Z472,(R (R (R Z5429 u26 26) u90 90) u124 124),Z472,Z472⟩,⟨Z1536,Z7289,Z1536,Z1536⟩,(R u63 Z2814 63),Z3791⟩,⟨⟨(R u15 Z733 15),(R Z5856 u107 107),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1871,(R (R Z7522 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z3037 63),Z4126⟩,⟨⟨Z978,(R (R Z6391 u24 24) u88 88),Z978,Z978⟩,(R Z2342 u111 111),(R u63 Z3265 63),Z4550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4642 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z6402,Z986,Z986⟩,Z2354,(R u63 Z3273 63)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5074 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1356,Z6847,Z1356,Z1356⟩,(R u49 Z2610 49),Z3561⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5514 u26 26) u90 90) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1548 u90 90),Z7305,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u127 Z2837 127),Z3799⟩,⟨⟨(R u79 Z742 79),Z5970,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R (R Z7528 u24 24) u88 88),Z1897,Z1897⟩,(R Z3092 u44 44),Z4146⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4750 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1071,Z6615,Z1071,Z1071⟩,(R u112 (R u108 Z2492 108) 112),Z3352⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R Z5141 u106 106),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1399,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1399,Z1399⟩,(R u100 Z2679 100),Z3618⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5560 u26 26) u90 90) u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1629,Z7349,Z1629,Z1629⟩,(R Z2884 u24 24),Z3861⟩,⟨⟨(R u79 Z787 79),Z6118,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1978,(R (R (R Z7550 u24 24) u88 88) u104 104),Z1978,Z1978⟩,Z3177,(R (R Z4230 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1120,Z6747,Z1120,Z1120⟩,(R u113 Z2533 113),Z3434⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1454,Z7169,Z1454,Z1454⟩,Z2750,Z3680⟩,⟨⟨(R u79 Z658 79),(R (R Z5585 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7410 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2943 113),Z3886⟩,⟨⟨Z887,Z6223,Z887,Z887⟩,⟨Z2107,Z7719,Z2107,Z2107⟩,Z3218,(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R (R Z6794 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2550 49),Z3493⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R (R Z7212 u24 24) u88 88),Z1503,Z1503⟩,(R u102 Z2791 102),Z3735⟩,⟨⟨(R u70 Z714 70),(R Z5825 u107 107),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1817 u107 107),(R (R Z7510 u24 24) u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3012 u106 106) u124 124),Z4046⟩,⟨⟨Z943,(R (R Z6362 u24 24) u88 88),Z943,Z943⟩,Z2156,(R u63 Z3247 63),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4662 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z6442,Z1025,Z1025⟩,(R (R Z2369 u38 38) u48 48),(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5104 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1366,(R (R Z7039 u24 24) u88 88),Z1366,Z1366⟩,(R u113 Z2624 113),Z3578⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z5525 u26 26) u90 90) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1552 u90 90),(R (R Z7310 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u127 Z2847 127),Z3816⟩,⟨⟨(R u79 Z748 79),Z5995,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1955 102),(R (R Z7535 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R Z3096 u44 44),(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z6666,Z1076,Z1076⟩,(R u49 Z2510 49),Z3392⟩,⟨⟨Z300,(R (R Z5172 u106 106) u107 107),Z300,Z300⟩,⟨Z1404,(R (R Z7093 u24 24) u88 88),Z1404,Z1404⟩,(R u49 Z2701 49),Z3633⟩,⟨⟨Z618,(R (R (R (R Z5566 u26 26) u90 90) u106 106) u107 107),Z618,Z618⟩,⟨Z1645,Z7375,Z1645,Z1645⟩,(R Z2907 u88 88),Z3868⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6139,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7555 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3195,(R (R Z4246 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,Z6753,Z1129,Z1129⟩,(R u113 Z2537 113),Z3451⟩,⟨⟨Z353,(R (R (R Z5234 u26 26) u84 84) u90 90),Z353,Z353⟩,⟨Z1471,Z7185,Z1471,Z1471⟩,Z2764,Z3690⟩,⟨⟨Z690,(R (R Z5691 u106 106) u124 124),Z690,Z690⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7490 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2953 113),(R Z3974 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6295 u24 24) u88 88),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2133 u106 106) u107 107),Z7766,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3223,(R (R (R Z4396 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨Z152,(R (R Z5030 u76 76) u107 107),Z152,Z152⟩,⟨(R Z1259 u26 26),(R (R Z6798 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2571 113),Z3506⟩,⟨⟨(R u65 Z446 65),(R Z5350 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z7235,Z1510,Z1510⟩,(R u102 Z2796 102),Z3756⟩,⟨⟨Z720,(R (R Z5838 u106 106) u107 107),Z720,Z720⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z7514 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R (R Z3016 u90 90) u106 106),(R (R (R Z4065 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z965 u84 84),(R (R Z6371 u24 24) u88 88),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2295,(R u127 Z3253 127),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4690 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z6563,Z1032,Z1032⟩,(R u112 Z2378 112),Z3318⟩,⟨⟨(R u70 Z276 70),(R (R Z5110 u26 26) u90 90),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1376,Z7052,Z1376,Z1376⟩,(R u113 Z2635 113),Z3593⟩,⟨⟨(R u15 Z519 15),(R (R Z5534 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7314 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2855,Z3830⟩,⟨⟨Z758,Z6015,Z758,Z758⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,(R u63 Z3140 63),Z4186⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4825 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1094,Z6695,Z1094,Z1094⟩,(R u49 Z2524 49),Z3397⟩,⟨⟨(R u15 Z315 15),(R Z5178 u107 107),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1414,Z7131,Z1414,Z1414⟩,(R u49 Z2719 49),Z3641⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),(R (R Z7401 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R Z2911 u88 88) u104 104),Z3876⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6163,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R (R Z7563 u24 24) u88 88),Z2040,Z2040⟩,Z3199,Z4266⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4950 u76 76) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z6767,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2542 49),Z3458⟩,⟨⟨(R u70 Z390 70),(R (R Z5293 u84 84) u106 106),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1482,(R (R Z7203 u24 24) u88 88),Z1482,Z1482⟩,(R Z2776 u38 38),Z3697⟩,⟨⟨(R u70 Z702 70),(R (R Z5736 u106 106) u124 124),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z7501 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,Z2961,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z922,Z6334,Z922,Z922⟩,⟨Z2142,Z7839,Z2142,Z2142⟩,Z3228,(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1277,(R (R Z6803 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2575 113),Z3527⟩,⟨⟨(R u65 Z452 65),(R Z5402 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1520,Z7255,Z1520,Z1520⟩,Z2806,Z3773⟩,⟨⟨(R u15 Z730 15),(R (R Z5850 u106 106) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z7519 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u63 Z3023 63),(R Z4090 u76 76)⟩,⟨⟨Z972,(R (R Z6386 u24 24) u88 88),Z972,Z972⟩,Z2318,(R u127 Z3261 127),(R Z4526 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4733 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,Z6587,Z1048,Z1048⟩,(R u102 Z2394 102),Z3325⟩,⟨⟨(R u70 Z285 70),Z5127,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1390,(R (R Z7084 u24 24) u88 88),Z1390,Z1390⟩,(R Z2670 u36 36),Z3614⟩,⟨⟨Z567,(R (R Z5539 u26 26) u90 90),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7319 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2871,Z3848⟩,⟨⟨(R u15 Z763 15),Z6107,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z7545 u24 24) u88 88),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,(R u127 Z3154 127),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4887 u106 106) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,(R (R Z6734 u24 24) u88 88),Z1109,Z1109⟩,(R u113 Z2528 113),Z3417⟩,⟨⟨(R u79 Z331 79),(R (R Z5215 u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z7154 u104 104),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u113 Z2738 113),Z3649⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5576 u26 26) u90 90) u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7405 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2921 49),Z3881⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6199,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z7640,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,Z3210,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,Z6771,Z1171,Z1171⟩,(R u49 Z2546 49),Z3467⟩,⟨⟨(R u1 Z415 1),Z5316,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1497,(R (R Z7207 u24 24) u88 88),Z1497,Z1497⟩,Z2781,Z3719⟩,⟨⟨(R u70 Z708 70),(R (R Z5817 u106 106) u107 107),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1787 u36 36),(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2987 u26 26),(R Z4022 u106 106)⟩,⟨⟨Z934,(R (R Z6350 u24 24) u88 88),Z934,Z934⟩,Z2146,(R u63 Z3239 63),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5061 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1285 u90 90),Z6826,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2597 49),Z3538⟩,⟨⟨(R Z482 u26 26),(R Z5436 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1541,Z7290,Z1541,Z1541⟩,(R u63 Z2815 63),Z3792⟩,⟨⟨(R u15 Z734 15),(R Z5861 u107 107),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1885,(R (R Z7523 u24 24) u88 88),Z1885,Z1885⟩,(R u127 Z3057 127),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨Z979,(R (R Z6394 u24 24) u88 88),Z979,Z979⟩,(R Z2344 u111 111),(R u63 Z3266 63),(R Z4622 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4646,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,Z6410,Z990,Z990⟩,Z2355,(R u127 Z3292 127)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5081 u106 106),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1357,Z6870,Z1357,Z1357⟩,Z2619,Z3572⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5515 u26 26) u90 90) u107 107),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1549 u90 90),(R (R Z7307 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z2840 127),Z3810⟩,⟨⟨(R u79 Z743 79),(R (R Z5974 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R (R Z7529 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3093,Z4158⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4754 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,Z6622,Z1072,Z1072⟩,(R u112 (R u108 Z2493 108) 112),Z3357⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z5147,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1400,(R (R Z7089 u24 24) u88 88),Z1400,Z1400⟩,(R u100 Z2685 100),Z3619⟩,⟨⟨(R Z589 u44 44),(R (R Z5561 u26 26) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1630 u24 24),Z7350,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2886,Z3863⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z6119,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2001,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2001,Z2001⟩,Z3182,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4910 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1121 70),Z6748,(R u70 Z1121 70),(R u70 Z1121 70)⟩,(R u113 Z2534 113),Z3437⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,(R (R Z7174 u24 24) u88 88),Z1464,Z1464⟩,Z2753,Z3684⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2946 113),(R Z3907 u84 84)⟩,⟨⟨(R Z888 u26 26),Z6227,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2108,Z7755,Z2108,Z2108⟩,Z3220,(R (R (R Z4393 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),Z141,Z141⟩,⟨Z1235,(R (R Z6795 u24 24) u88 88),Z1235,Z1235⟩,(R u49 Z2551 49),Z3495⟩,⟨⟨(R u65 Z437 65),(R (R Z5339 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,(R (R Z7213 u24 24) u88 88),Z1504,Z1504⟩,(R u102 Z2793 102),Z3739⟩,⟨⟨(R u70 Z715 70),(R (R Z5826 u107 107) u124 124),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z7511 u24 24) u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R (R Z3013 u90 90) u124 124),(R (R Z4054 u76 76) u84 84)⟩,⟨⟨Z960,(R (R Z6363 u24 24) u88 88),Z960,Z960⟩,Z2209,(R u127 Z3248 127),(R Z4486 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4669 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,Z6446,Z1026,Z1026⟩,(R Z2373 u38 38),(R u127 Z3299 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5107 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,Z7043,Z1369,Z1369⟩,(R u113 Z2632 113),Z3579⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5529 u26 26) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7311 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2849 127),Z3820⟩,⟨⟨(R u79 Z749 79),Z5998,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1956 102),(R (R Z7536 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z3097 u44 44),(R Z4166 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4820 u26 26) u90 90) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,Z6667,Z1081,Z1081⟩,(R u49 Z2514 49),Z3393⟩,⟨⟨(R u15 Z302 15),(R Z5175 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1411,(R (R Z7094 u24 24) u88 88),Z1411,Z1411⟩,(R u49 Z2706 49),Z3635⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1653 u88 88),Z7393,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R Z2908 u88 88) u104 104),Z3873⟩,⟨⟨Z811,Z6155,Z811,Z811⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7556 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3196,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z6754,Z1141,Z1141⟩,(R u113 Z2538 113),Z3452⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z5261 u84 84) u106 106),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1478,Z7186,Z1478,Z1478⟩,Z2768,Z3691⟩,⟨⟨(R Z692 u6 6),(R Z5725 u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7494 u24 24) u88 88) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2955 113),Z3978⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6298,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2134 u106 106),(R Z7819 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3224,(R (R (R Z4398 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z158,(R Z5035 u76 76),Z158,Z158⟩,⟨(R Z1260 u26 26),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2572 113),Z3510⟩,⟨⟨(R u65 Z447 65),Z5365,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1514,Z7244,Z1514,Z1514⟩,(R u102 Z2798 102),Z3763⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5841 u106 106) u107 107) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2300,(R u127 Z3254 127),(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4698,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z6566,Z1038,Z1038⟩,(R u102 Z2383 102),Z3320⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z5112 u26 26) u90 90),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1381,(R (R Z7054 u24 24) u88 88),Z1381,Z1381⟩,(R u113 Z2636 113),Z3594⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7316 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2859,Z3831⟩,⟨⟨(R u15 Z759 15),Z6022,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R Z7542 u24 24) u88 88),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,(R u127 Z3151 127),(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4831 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1097 u6 6) u24 24),Z6703,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,(R u113 Z2525 113),Z3399⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5194 u26 26) u84 84) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7133,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u113 Z2727 113),Z3642⟩,⟨⟨Z643,(R (R (R Z5572 u26 26) u90 90) u107 107),Z643,Z643⟩,⟨(R Z1657 u88 88),(R (R Z7402 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2912,Z3878⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6166,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z7564 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,Z3200,Z4270⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z6768,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2543 49),Z3463⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5295 u84 84) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1494,(R (R Z7204 u24 24) u88 88),Z1494,Z1494⟩,(R Z2777 u38 38),Z3703⟩,⟨⟨Z703,(R Z5737 u106 106),Z703,Z703⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z7502 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,Z2965,Z3998⟩,⟨⟨Z924,Z6335,Z924,Z924⟩,Z2143,Z3229,Z4422⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5042 u76 76) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1280,(R (R Z6804 u24 24) u88 88),Z1280,Z1280⟩,(R u113 Z2576 113),Z3528⟩,⟨⟨Z459,(R (R Z5419 u26 26) u90 90),Z459,Z459⟩,⟨Z1528,Z7279,Z1528,Z1528⟩,(R u63 Z2808 63),Z3774⟩,⟨⟨(R u15 Z731 15),(R (R Z5852 u106 106) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z7520 u24 24) u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u63 Z3024 63),(R Z4118 u76 76)⟩,⟨⟨Z973,(R (R Z6387 u24 24) u88 88),Z973,Z973⟩,Z2319,(R u127 (R Z3263 u111 111) 127),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z6591,Z1051,Z1051⟩,(R u63 (R u15 Z2417 15) 63),Z3327⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z5135,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1392,(R (R Z7085 u24 24) u88 88),Z1392,Z1392⟩,(R Z2671 u36 36),Z3615⟩,⟨⟨Z576,(R (R (R Z5540 u26 26) u90 90) u124 124),Z576,Z576⟩,⟨Z1606,Z7340,Z1606,Z1606⟩,Z2876,Z3854⟩,⟨⟨(R u15 Z764 15),Z6110,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,(R u127 Z3163 127),(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4888 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1110 70),Z6738,(R u70 Z1110 70),(R u70 Z1110 70)⟩,(R u113 Z2529 113),Z3418⟩,⟨⟨(R u79 Z334 79),(R Z5219 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z7157 u104 104),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7407 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2927 49),Z3882⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6203,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,Z7646,Z2083,Z2083⟩,Z3212,Z4310⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),Z6776,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2547 49),Z3488⟩,⟨⟨(R u1 Z424 1),(R (R Z5328 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1499,(R (R (R Z7208 u24 24) u88 88) u104 104),Z1499,Z1499⟩,(R u102 Z2782 102),Z3721⟩,⟨⟨Z709,(R (R Z5821 u106 106) u124 124),Z709,Z709⟩,⟨(R Z1788 u36 36),(R (R Z7506 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2989 u26 26),(R Z4026 u107 107)⟩,⟨⟨Z935,(R (R Z6354 u24 24) u88 88),Z935,Z935⟩,Z2153,(R u63 Z3241 63),Z4450⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5062 u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1286 u90 90),Z6835,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2598 49),Z3540⟩,⟨⟨(R Z483 u26 26),(R Z5447 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1542,Z7291,Z1542,Z1542⟩,(R u63 Z2826 63),Z3793⟩,⟨⟨(R u15 Z737 15),(R Z5872 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3062 127),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨Z980,(R (R Z6395 u24 24) u88 88),Z980,Z980⟩,(R Z2345 u111 111),(R u63 Z3268 63),(R Z4626 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4650 u106 106) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z995 u24 24),Z6426,(R Z995 u24 24),(R Z995 u24 24)⟩,Z2358,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5095 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1363,Z6873,Z1363,Z1363⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z5519 u26 26) u90 90) u124 124),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1550,(R (R Z7308 u24 24) u88 88),Z1550,Z1550⟩,(R u127 Z2841 127),Z3811⟩,⟨⟨(R u79 Z744 79),Z5990,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R (R Z7530 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3094 u44 44),(R Z4161 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R Z6630 u104 104),Z1074,Z1074⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3359⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z5165 u106 106),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1401,(R (R Z7091 u24 24) u88 88),Z1401,Z1401⟩,(R (R Z2695 u84 84) u124 124),Z3620⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5564 u26 26) u90 90) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1631 u24 24),Z7351,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2896,Z3864⟩,⟨⟨(R u79 Z792 79),Z6123,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2002,(R (R Z7553 u24 24) u88 88),Z2002,Z2002⟩,Z3188,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4914 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1122 70),(R (R Z6750 u24 24) u88 88),(R u70 Z1122 70),(R u70 Z1122 70)⟩,(R u113 Z2535 113),Z3439⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5232 u26 26) u84 84) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1467,Z7176,Z1467,Z1467⟩,Z2755,Z3686⟩,⟨⟨Z669,(R Z5591 u106 106),Z669,Z669⟩,⟨Z1712,Z7442,Z1712,Z1712⟩,(R u113 Z2947 113),(R Z3951 u107 107)⟩,⟨⟨(R Z889 u26 26),(R (R Z6238 u24 24) u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z2130 u106 106) u107 107),Z7758,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,Z3221,(R (R (R Z4394 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4978 u26 26) u76 76) u90 90),Z146,Z146⟩,⟨Z1248,(R (R Z6796 u24 24) u88 88),Z1248,Z1248⟩,(R u113 Z2568 113),Z3496⟩,⟨⟨(R u65 Z440 65),Z5341,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1508,(R (R Z7214 u24 24) u88 88),Z1508,Z1508⟩,Z2794,Z3741⟩,⟨⟨Z716,(R Z5827 u107 107),Z716,Z716⟩,⟨(R u100 Z1847 100),(R (R Z7512 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z4058 u76 76)⟩,⟨⟨Z961,(R (R Z6366 u24 24) u88 88),Z961,Z961⟩,(R Z2212 u44 44),(R u127 Z3249 127),(R Z4490 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4671 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,Z6535,Z1027,Z1027⟩,(R u112 (R u102 Z2376 102) 112),(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z7047,Z1371,Z1371⟩,(R u113 Z2633 113),Z3589⟩,⟨⟨Z512,(R (R (R Z5530 u26 26) u90 90) u124 124),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7312 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),Z3823⟩,⟨⟨(R u79 Z751 79),Z5999,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z7537 u24 24) u88 88),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,(R u63 Z3127 63),Z4170⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4821 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1083,Z6670,Z1083,Z1083⟩,(R u49 Z2515 49),Z3394⟩,⟨⟨(R u15 Z308 15),(R (R Z5176 u106 106) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1412,Z7114,Z1412,Z1412⟩,(R u49 Z2707 49),Z3637⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1654 u88 88),(R (R Z7399 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2909 u88 88) u104 104),Z3874⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6159,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7561 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3197,(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4939 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,Z6761,Z1142,Z1142⟩,(R u113 Z2540 113),Z3454⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z5267 u84 84),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1480,(R (R Z7188 u24 24) u88 88),Z1480,Z1480⟩,(R Z2774 u38 38),Z3694⟩,⟨⟨Z694,(R Z5726 u107 107),Z694,Z694⟩,⟨(R Z1736 u36 36),(R (R Z7498 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2956 113),(R Z3982 u84 84)⟩,⟨⟨(R Z915 u90 90),Z6319,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2135 u107 107),(R Z7822 u104 104),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3226,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5036 u76 76) u106 106) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1273,(R (R Z6800 u24 24) u88 88),Z1273,Z1273⟩,(R u113 Z2573 113),Z3517⟩,⟨⟨(R u65 Z449 65),(R Z5366 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,Z7245,Z1515,Z1515⟩,(R u102 Z2799 102),Z3765⟩,⟨⟨(R u15 Z727 15),(R (R Z5842 u106 106) u107 107),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1854 100),(R (R Z7516 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3018,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2302,(R u127 Z3256 127),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1039,Z6571,Z1039,Z1039⟩,(R u112 (R u102 Z2388 102) 112),Z3321⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1388,(R (R Z7068 u24 24) u88 88),Z1388,Z1388⟩,Z2647,Z3595⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5536 u26 26) u90 90) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7317 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2860,Z3832⟩,⟨⟨(R u15 Z760 15),Z6023,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1967 102),(R (R Z7543 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3152 127),(R (R (R Z4198 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4852 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1102 u6 6) u24 24),Z6710,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,(R u113 Z2526 113),Z3405⟩,⟨⟨(R u15 Z320 15),(R Z5200 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z7136,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u113 Z2732 113),Z3644⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5574 u26 26) u90 90) u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7403 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2917 49),Z3879⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6178 u24 24) u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z7565 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,Z3201,(R Z4290 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z6769,Z1167,Z1167⟩,(R u49 Z2544 49),Z3464⟩,⟨⟨Z406,(R (R (R Z5296 u84 84) u106 106) u124 124),Z406,Z406⟩,⟨Z1495,(R (R Z7205 u24 24) u88 88),Z1495,Z1495⟩,(R Z2778 u38 38),Z3716⟩,⟨⟨(R u70 Z705 70),(R Z5738 u107 107),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1765,(R (R Z7503 u24 24) u88 88),Z1765,Z1765⟩,Z2971,Z4002⟩,⟨⟨Z925,Z6342,Z925,Z925⟩,Z2144,(R u63 Z3233 63),Z4426⟩⟩,⟨⟨⟨Z194,(R Z5055 u76 76),Z194,Z194⟩,⟨(R Z1282 u90 90),(R (R Z6805 u24 24) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2577 113),Z3531⟩,⟨⟨Z463,(R (R (R Z5424 u26 26) u90 90) u106 106),Z463,Z463⟩,⟨Z1535,Z7282,Z1535,Z1535⟩,(R u63 Z2811 63),Z3787⟩,⟨⟨(R u15 Z732 15),(R (R Z5855 u107 107) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7521 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u63 Z3025 63),(R Z4122 u84 84)⟩,⟨⟨Z974,(R (R Z6390 u24 24) u88 88),Z974,Z974⟩,Z2326,Z3264,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4740 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1063,(R Z6602 u104 104),Z1063,Z1063⟩,(R u63 (R u15 Z2420 15) 63),Z3328⟩,⟨⟨(R u70 Z287 70),(R Z5136 u124 124),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1393,(R (R Z7086 u24 24) u88 88),Z1393,Z1393⟩,(R Z2672 u36 36),Z3616⟩,⟨⟨Z579,(R (R Z5541 u26 26) u90 90),Z579,Z579⟩,⟨(R Z1627 u24 24),Z7343,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z2881 u24 24),Z3858⟩,⟨⟨(R u15 Z766 15),(R (R Z6114 u24 24) u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z7548 u24 24) u88 88) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u127 Z3165 127),(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4893 u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1112 70),Z6742,(R u70 Z1112 70),(R u70 Z1112 70)⟩,(R u113 Z2530 113),Z3420⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,Z7159,Z1447,Z1447⟩,(R u113 Z2744 113),Z3663⟩,⟨⟨(R u79 Z656 79),(R (R Z5580 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7408 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2932 49),Z3883⟩,⟨⟨Z864,Z6211,Z864,Z864⟩,⟨Z2084,Z7648,Z2084,Z2084⟩,Z3214,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4973 u26 26) u76 76) u90 90) u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R (R Z6779 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2548 49),Z3489⟩,⟨⟨(R u1 Z426 1),(R (R Z5329 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,(R (R Z7209 u24 24) u88 88),Z1500,Z1500⟩,(R u102 Z2789 102),Z3722⟩,⟨⟨(R u70 Z711 70),(R Z5822 u106 106),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1789 u36 36),(R (R Z7508 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2990 u26 26),Z4030⟩,⟨⟨Z940,(R (R Z6358 u24 24) u88 88),Z940,Z940⟩,Z2154,(R u63 Z3242 63),Z4466⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5066 u84 84) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,Z6836,Z1287,Z1287⟩,(R u49 Z2608 49),Z3553⟩,⟨⟨(R Z484 u26 26),(R (R Z5509 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1546,(R (R Z7293 u24 24) u88 88),Z1546,Z1546⟩,Z2829,Z3794⟩,⟨⟨(R u15 Z739 15),Z5943,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),(R (R Z7525 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3082,Z4138⟩,⟨⟨Z984,(R (R Z6398 u24 24) u88 88),Z984,Z984⟩,(R Z2347 u111 111),(R u63 Z3269 63),Z4630⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17908 ok17908)
