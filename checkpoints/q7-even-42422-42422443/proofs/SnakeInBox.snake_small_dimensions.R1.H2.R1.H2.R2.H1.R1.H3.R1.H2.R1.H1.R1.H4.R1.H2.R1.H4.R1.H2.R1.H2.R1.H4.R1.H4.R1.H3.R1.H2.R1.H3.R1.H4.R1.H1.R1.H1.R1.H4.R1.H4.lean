import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s22070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116971880478769168) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 860268901815189512) (lf 4362346513) (lf 4362346513)) (node (lf 15638012101) (lf 6936804511016068513804) (lf 15638012101) (lf 15638012101)) (lf 16712130805)) (node (node (lf 9740205143287027277830) (lf 1116978477548339228) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959233624260750) (lf 860288694903832612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 7453331363877431509012) (lf 14430134471) (lf 14430134471)) (lf 3350935)) (node (node (lf 1224996691971768328) (lf 864791188308672564) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558553) (lf 107764958068804) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990819) (lf 6936741474914936373286) (lf 1990819) (lf 1990819)) (lf 3408193)) (node (node (lf 10268893321) (lf 102262098198586) (lf 10268893321) (lf 10268893321)) (node (lf 138551150198940) (lf 6789203534629336137736) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943791) (lf 846777891189915704) (lf 16040943791) (lf 16040943791)) (lf 3342709))) (node (node (node (lf 7158066364012550996100) (lf 783709903683698712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1098953083654496264) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 8560172032700990390284) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980599003)) (node (node (lf 5033287691) (lf 864776895999770652) (lf 5033287691) (lf 5033287691)) (node (lf 133603213631667) (lf 882810541465698342) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711753881) (lf 1098959680724238356) (lf 16711753881) (lf 16711753881)) (lf 3326229)) (node (node (lf 12013707411) (lf 105560632983604) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 111063492952138) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16443547845) (lf 9002956955159259398182) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 12550627467) (lf 105560633081920) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 9002857859474782650376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577896691) (lf 9003056044246666379320) (lf 16577896691) (lf 16577896691)) (lf 3539327))) (node (node (node (lf 10000375941) (lf 837753098675372056) (lf 10000375941) (lf 10000375941)) (node (lf 1908901) (lf 891789698409218060) (lf 1908901) (lf 1908901)) (node (lf 16040714383) (lf 6789140490831622602772) (lf 16040714383) (lf 16040714383)) (lf 1056887)) (node (node (lf 5167521805) (lf 1134992876326453276) (lf 5167521805) (lf 5167521805)) (node (lf 33538930286629) (lf 1044940128319766570) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294605) (lf 7231925407792333471780) (lf 51133398294605) (lf 51133398294605)) (lf 3195173)) (node (node (lf 83418980840614172431630340) (lf 1117005965339246644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 6272523563778688778248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 9002857878166480322602) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 86322065875085) (lf 9150512912042392404040) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 7748299120674179547148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 112434676557187077582258228) (lf 9003056046445689634876) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 7084252365015470014480))) (node (node (node (lf 13355786375) (lf 1116976278525280280) (lf 13355786375) (lf 13355786375)) (node (lf 4093992997) (lf 860288693830090772) (lf 4093992997) (lf 4093992997)) (node (lf 1089990970752647314) (lf 9002776801278559600660) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658067569)) (node (node (lf 3154239499) (lf 864786791604420654) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957911) (lf 1044940129259290680) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 8560136017098110894116) (lf 942181) (lf 942181)) (lf 3457327)) (node (node (lf 10268893319) (lf 9150485880549023481910) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 8559955857719852957704) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943819) (lf 7453331380370105925682) (lf 16040943819) (lf 16040943819)) (lf 3342691)) (node (node (lf 188431) (lf 1117012562409111628) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 6936723446222775697420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130803) (lf 9003056058540317540434) (lf 16712130803) (lf 16712130803)) (lf 819734302119346192)))) (node (node (node (node (lf 548869) (lf 8043744265628499492880) (lf 548869) (lf 548869)) (node (lf 417827) (lf 860280996443275272) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 7748461250260765179916) (lf 15638012041) (lf 15638012041)) (lf 16712130745)) (node (node (lf 84122371432581) (lf 7379517370382741323804) (lf 84122371432581) (lf 84122371432581)) (node (lf 1581201) (lf 891817740586237988) (lf 1581201) (lf 1581201)) (node (lf 14430036119) (lf 9002857866071852417044) (lf 14430036119) (lf 14430036119)) (lf 3326217)) (node (node (lf 1187983) (lf 100063074762804) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 1098986074036666436) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 9002812839971183280166) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 12416393353) (lf 1116994970223018042) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 6936804508817045258248) (lf 516155) (lf 516155)) (node (lf 1076488969238724782) (lf 7748515317645549535288) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 900803493190074392) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 738667311078342668) (lf 11745419399) (lf 11745419399)) (node (lf 42336231399437) (lf 9002902897670079692812) (lf 42336231399437) (lf 42336231399437)) (lf 16846250171)) (node (node (lf 11476770955) (lf 900805692481929244) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 105014501277734) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 6936723459416915230756) (lf 67626206978123) (lf 67626206978123)) (lf 3490073)) (node (node (lf 12013756563) (lf 927851479636181044) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1098989367538212938) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 9002812842170206535722) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 1286173) (lf 963875879145603136) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 9002893888271801679880) (lf 581699) (lf 581699)) (node (lf 16577880275) (lf 882808887232200764) (lf 16577880275) (lf 16577880275)) (lf 136347495456820))) (node (node (node (lf 13221666949) (lf 864774696976515096) (lf 13221666949) (lf 13221666949)) (node (lf 1908873) (lf 945832893937762316) (lf 1908873) (lf 1908873)) (node (lf 1695889) (lf 7748371182666264117268) (lf 1695889) (lf 1695889)) (lf 1007711)) (node (node (lf 86321394720901) (lf 8043744272225569259548) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 860288695843356722) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 9002812838871671652388) (lf 68725718605853) (lf 68725718605853)) (lf 3162407)) (node (node (lf 702645114753925252) (lf 117655261069364) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 7231754255613330292744) (lf 1548349) (lf 1548349)) (node (lf 13282196222757368004680) (lf 8560181056392919564330) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473751)) (node (node (lf 846763051944411276) (lf 1117002666804641864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 6567779557548658819084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104933028083) (lf 8560199085085080240196) (lf 139104933028083) (lf 139104933028083)) (lf 702640712344371216))) (node (node (node (lf 13355901063) (lf 1134990677303263256) (lf 13355901063) (lf 13355901063)) (node (lf 164930771042316) (lf 891817739512496148) (lf 164930771042316) (lf 164930771042316)) (node (lf 51132995624981) (lf 7305712375291212873748) (lf 51132995624981) (lf 51132995624981)) (lf 8657969217)) (node (node (lf 13892722831) (lf 927837185985052718) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 882810542942093372) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 7748515306650433257508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 14429905047) (lf 100063074943030) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 6789140484234552836104) (lf 4094074909) (lf 4094074909)) (node (lf 15772246187) (lf 7453367409167124955186) (lf 15772246187) (lf 15772246187)) (lf 3285391)) (node (node (lf 1269911) (lf 113257214541902) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 6789167508031340363788) (lf 40136939708425) (lf 40136939708425)) (lf 16577880279) (lf 7379562399781945344016)))) (node (node (node (node (lf 1106053) (lf 7379400274593406222360) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 882780300131205128) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 7231970430594467725324) (lf 58829979623499) (lf 58829979623499)) (lf 1121531563521933496)) (node (node (lf 13490069641) (lf 9150404801462079504412) (lf 13490069641) (lf 13490069641)) (node (lf 32439150206995) (lf 945846088077295652) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108003719927611542) (lf 8560172037099036901396) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408145)) (node (node (lf 1187977) (lf 102259682132020) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 945864786217418822) (lf 12953526455) (lf 12953526455)) (node (lf 6778560549) (lf 7231970444888118886438) (lf 6778560549) (lf 6778560549)) (lf 3227973)) (node (node (lf 6107144219) (lf 8043681241621995257920) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 8560117987306438590472) (lf 1564859) (lf 1564859)) (node (lf 1657395039200723048) (lf 891813887463702584) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1116976278525083672) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 801717705861644300) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 945832893736435724) (lf 1695823) (lf 1695823)) (lf 14020102025499227619388)) (node (node (lf 11476885643) (lf 8043681221830785957916) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 828755794152849450) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 6789167521225479897124) (lf 138003407855819) (lf 138003407855819)) (lf 3490077)) (node (node (lf 15944596496403) (lf 1117002666804314164) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399583387) (lf 127556167467100) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577798375) (lf 7453313361573549899818) (lf 16577798375) (lf 16577798375)) (lf 3440973)) (node (node (lf 33537050976269) (lf 927851479636213832) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 9002956938666584981512) (lf 1630403) (lf 1630403)) (node (lf 16309182643) (lf 9002902924058358759484) (lf 16309182643) (lf 16309182643)) (lf 105558753935395))) (node (node (node (lf 1543577607) (lf 900803493995544600) (lf 1543577607) (lf 1543577607)) (node (lf 32438747488267) (lf 1044912086343999500) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 6936723450620822208532) (lf 50033618231379) (lf 50033618231379)) (lf 2056439)) (node (node (lf 85771571798154) (lf 95662612316206) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325524299797) (lf 1044940128856637490) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718491165) (lf 7453313358275015016484) (lf 68725718491165) (lf 68725718491165)) (lf 3326247)) (node (node (lf 85771907383428) (lf 1135043453861691444) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311931) (lf 9002641686692668473352) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117020816129425608) (lf 6936804531906789441586) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539291)) (node (node (lf 103364630315148) (lf 113257214492748) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217821735768226848834) (lf 7305649320498383061004) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138555110105330) (lf 9002956971651933814852) (lf 138555110105330) (lf 138555110105330)) (lf 864770297587728400))) (node (node (node (lf 13745036271623) (lf 819740897712701468) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 945837291984273428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 7231952420594004721684) (lf 64327672045637) (lf 64327672045637)) (lf 3219847)) (node (node (lf 7600842263877932630150) (lf 1116988373153185838) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1044940129527726140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 8560181053094384680996) (lf 1876163) (lf 1876163)) (lf 3522871)) (node (node (lf 31338296188949) (lf 864793388674187322) (lf 31338296188949) (lf 31338296188949)) (node (lf 95509714830349899919687708) (lf 738665111853760520) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 2064618) (lf 9002902918560800620594) (lf 2064618) (lf 2064618)) (lf 3457393)) (node (node (lf 1564823) (lf 1117012562409111636) (lf 1564823) (lf 1564823)) (node (lf 1646791) (lf 7748398199865981878284) (lf 1646791) (lf 1646791)) (lf 16577650871) (lf 900799095412162576)))) (node (node (node (node (lf 1204359) (lf 9150287705672744402968) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 945860934235734024) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 9002857861673805905932) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8255332411)) (node (node (lf 1812045835) (lf 9150422815860589019164) (lf 1812045835) (lf 1812045835)) (node (lf 92484965266054652776169490) (lf 1098968476817285156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711868617) (lf 9002920916466635718676) (lf 16711868617) (lf 16711868617)) (lf 3522833)) (node (node (lf 5570256915) (lf 105558217064500) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 1044943978019749958) (lf 16711622839) (lf 16711622839)) (node (lf 15638241445) (lf 9002893904764476096550) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 12550643867) (lf 927847081589702720) (lf 12550643867) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 7453331357280361742344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852679219) (lf 945857082992246840) (lf 7852679219) (lf 7852679219)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 819738700165857304) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 860290892316508172) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 9003056020057410568204) (lf 16040714443) (lf 16040714443)) (lf 139105067245757)) (node (node (lf 15944059559947) (lf 963856087936237596) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299827) (lf 882798991828877354) (lf 64325524299827) (lf 64325524299827)) (node (lf 137453652033738) (lf 8560054952304818077732) (lf 137453652033738) (lf 137453652033738)) (lf 3473695)) (node (node (lf 46732801155093) (lf 119852807847988) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109995) (lf 1099005865245966440) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 9002839863767970807850) (lf 16040911015) (lf 16040911015)) (lf 3490127)) (node (node (lf 85835946946058649289785356) (lf 109958679593032) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 46734412161093) (lf 6124985642184786214924) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528305913909) (lf 8560235109484052758588) (lf 66528305913909) (lf 66528305913909)) (lf 684626313297985552))) (node (node (node (lf 4765048839) (lf 83568521478168) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064422562) (lf 860278798225293332) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 9002758786880050085908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2023615)) (node (node (lf 1140973579) (lf 819750795330633774) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796951) (lf 882806688410271800) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492372788570325020) (lf 9002839860469435924516) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 3391789)) (node (node (lf 3691175955) (lf 864791189650931766) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 6936642379230459625480) (lf 4094124061) (lf 4094124061)) (node (lf 1958123) (lf 8560118010396182773810) (lf 1958123) (lf 1958123)) (lf 3342685)) (node (node (lf 778273) (lf 136347495596108) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 8560027917512914272268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 9003056051943247773766) (lf 2023543) (lf 2023543)) (lf 79170474770448))) (node (node (node (lf 40133852274697) (lf 85767007666204) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452267) (lf 1098983322371915796) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 8560117993903508357140) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 10035172900632860393480) (lf 95665028497454) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515577) (lf 909834889686761540) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 9002956954059747770404) (lf 1892515) (lf 1892515)) (lf 3522875)) (node (node (lf 10330428900450345598984) (lf 900822185693216826) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139101174472861) (lf 6936741458422261956616) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584211023) (lf 7231970454783723536440) (lf 7584211023) (lf 7584211023)) (lf 3178869)) (node (node (lf 2214830097) (lf 105014501302310) (lf 2214830097) (lf 2214830097)) (node (lf 13490512009) (lf 6936777489418304241676) (lf 13490512009) (lf 13490512009)) (lf 13872528070710259515496) (lf 79170474967056))))) (node (node (node (node (node (lf 90117) (lf 981863889644453904) (lf 90117) (lf 90117)) (node (lf 303139) (lf 666607518017028104) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 7231952416195958210572) (lf 13490495625) (lf 13490495625)) (lf 136905775554745)) (node (node (lf 9740205143287027277828) (lf 1134992876326256668) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1581231) (lf 860290893927120932) (lf 1581231) (lf 1581231)) (node (lf 16577650899) (lf 7748479269057321205780) (lf 16577650899) (lf 16577650899)) (lf 3178761)) (node (node (lf 79724190736521) (lf 900819985864507444) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 107758515617860) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 7231889380094826070054) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 12416393367) (lf 1116994970222952506) (lf 12416393367) (lf 12416393367)) (node (lf 138551351550108) (lf 6936777487219280986120) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040911055) (lf 9002857885863061717048) (lf 16040911055) (lf 16040911055)) (lf 3252619))) (node (node (node (lf 1089541) (lf 819738698689445912) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 860268902083624972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 9002893890470824935436) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980598971)) (node (node (lf 5033517067) (lf 7896071240443822080028) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 882796792805621798) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136353804779672) (lf 9003056024455457079316) (lf 136353804779672) (lf 136353804779672)) (lf 3408153)) (node (node (lf 14161191059) (lf 1116998268757737524) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 111057050501194) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547813) (lf 1098969576328888358) (lf 16443547813) (lf 16443547813)) (lf 3342663)) (node (node (lf 14698111115) (lf 1116998268757835840) (lf 14698111115) (lf 14698111115)) (node (lf 12953559225) (lf 7453367386077380771848) (lf 12953559225) (lf 12953559225)) (node (lf 16846332147) (lf 7305793462074738245692) (lf 16846332147) (lf 16846332147)) (lf 900809546141335580))) (node (node (node (lf 11074117765) (lf 837753099212242968) (lf 11074117765) (lf 11074117765)) (node (lf 15637880997) (lf 909832137485139980) (lf 15637880997) (lf 15637880997)) (node (lf 1071970524325265550) (lf 6936714443421567451156) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1056879)) (node (node (lf 5167620109) (lf 927827290783072284) (lf 5167620109) (lf 5167620109)) (node (lf 33538930286613) (lf 1098983323848310826) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398294557) (lf 7305712384087305895972) (lf 51133398294557) (lf 51133398294557)) (lf 3260709)) (node (node (lf 83418980840616371454885892) (lf 119852807913524) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 6567671468958578475016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642313) (lf 7305793452179133595690) (lf 66528037642313) (lf 66528037642313)) (lf 3342675)) (node (node (lf 103914386186389) (lf 981894675970031688) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115943859833552900) (lf 666609716838957068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 112434528969722038816768052) (lf 7748524331441874059332) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 7379400270195359711248))) (node (node (node (lf 11208351879) (lf 1134990677303197720) (lf 11208351879) (lf 11208351879)) (node (lf 2885984269) (lf 860290892853379092) (lf 2885984269) (lf 2885984269)) (node (lf 8929206034056095482002) (lf 6789203541226405904404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067521)) (node (node (lf 5301985295) (lf 900815588086579246) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 1098979471933300792) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 9002857874867945439268) (lf 876647) (lf 876647)) (lf 3506479)) (node (node (lf 12282175639) (lf 927841584031563830) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311925) (lf 9002677715489687502856) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 846774592655032370) (lf 16040943787) (lf 16040943787)) (lf 3178857)) (node (node (lf 778263) (lf 136347495825484) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 7231871351402665394188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130791) (lf 1099005860212703324) (lf 16712130791) (lf 16712130791)) (lf 819734302656217104)))) (node (node (node (node (lf 90119) (lf 702645108243398680) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 860288693024784392) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 828739303424589836) (lf 1663051) (lf 1663051)) (lf 16712114409)) (node (node (lf 10268778629) (lf 819740899189112860) (lf 10268778629) (lf 10268778629)) (node (lf 12886327440) (lf 891802892548751396) (lf 12886327440) (lf 12886327440)) (node (lf 16577650839) (lf 7305793440084505690132) (lf 16577650839) (lf 16577650839)) (lf 3244301)) (node (node (lf 9731940489) (lf 1116992771199516724) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119897) (lf 1098986069003329604) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258149) (lf 6936804525309719674918) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 900825483691229248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 7231952413996934955016) (lf 516151) (lf 516151)) (node (lf 1657395039200723048) (lf 882806688208945208) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 83567984410648) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 860278797688422412) (lf 12282290311) (lf 12282290311)) (node (lf 51132458688525) (lf 7748542315054057996300) (lf 51132458688525) (lf 51132458688525)) (lf 16846119099)) (node (node (lf 13624254603) (lf 7600959364060951412764) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1044940128051331110) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 7231871364596804927524) (lf 51133398212635) (lf 51133398212635)) (lf 3522841)) (node (node (lf 14161240211) (lf 109956800512052) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 115455097012306) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 6936804527508742930474) (lf 7047274535) (lf 7047274535)) (lf 3260747)) (node (node (lf 15944730714125) (lf 981890277923520576) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 9002902895471056437256) (lf 614467) (lf 614467)) (node (lf 16577880243) (lf 8560172059089269456956) (lf 16577880243) (lf 16577880243)) (lf 837769590745808950))) (node (node (node (lf 13221798021) (lf 864774698855563288) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279761125512) (lf 105012756447244) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646737) (lf 8560027921910960783380) (lf 1646737) (lf 1646737)) (lf 974959)) (node (node (lf 702640716170477700) (lf 819750793317351470) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 860290894866645042) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556749) (lf 6936804524210208047140) (lf 68725718556749) (lf 68725718556749)) (lf 3211559)) (node (node (lf 702645114753925252) (lf 1117010363385823284) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738222026805) (lf 7305541231908302716936) (lf 35738222026805) (lf 35738222026805)) (node (lf 16712016103) (lf 9002902914162754109482) (lf 16712016103) (lf 16712016103)) (lf 3490135)) (node (node (lf 86321998758028) (lf 113255335444556) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026930679425286276) (lf 6789140486433576091660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104933028069) (lf 9002920942854914785348) (lf 139104933028069) (lf 139104933028069)) (lf 9150287701274697891856))) (node (node (node (lf 13356032135) (lf 6715398554930970476572) (lf 13356032135) (lf 13356032135)) (node (lf 164930770993164) (lf 891794096455729172) (lf 164930770993164) (lf 164930770993164)) (node (lf 64327135158341) (lf 8560090972305744085012) (lf 64327135158341) (lf 64327135158341)) (lf 3162371)) (node (node (lf 11745222795) (lf 95663149383726) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 882808887433527356) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892581) (lf 882795693092667428) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 7896026202252887867526) (lf 100063075008566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 6936714436824497684488) (lf 8389107765) (lf 8389107765)) (node (lf 16913350884) (lf 882803389674061874) (lf 16913350884) (lf 16913350884)) (lf 3375473)) (node (node (lf 1269903) (lf 1117005965339295822) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 6936741460621285212172) (lf 57729259986953) (lf 57729259986953)) (lf 16577880247) (lf 864770298393133072)))) (node (node (node (node (lf 1138821) (lf 702645109854011416) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 891817738707189768) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 7748479264659274694668) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2056315)) (node (node (lf 13490135177) (lf 7084387479601361141788) (lf 13490135177) (lf 13490135177)) (node (lf 32439284424723) (lf 105014367060004) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761481) (lf 9002893894868871446548) (lf 1761481) (lf 1761481)) (lf 3440913)) (node (node (lf 1204243) (lf 102260219002932) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 945864779774967878) (lf 106115288719513) (lf 106115288719513)) (node (lf 1908965) (lf 7453367402570055188518) (lf 1908965) (lf 1908965)) (lf 3260741)) (node (node (lf 6107389979) (lf 900825486107148352) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 9002839845076273135624) (lf 1564855) (lf 1564855)) (node (lf 202318730371176) (lf 8560181064089500958776) (lf 202318730371176) (lf 202318730371176)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 6863008534118911098904) (lf 2483200005) (lf 2483200005)) (node (lf 1515687) (lf 828739301478432780) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339945998) (lf 9002956940865608237068) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 114852675792889672658288700)) (node (node (lf 13624369291) (lf 9150485866255372320796) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 860288695306485802) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 7231889378995314442276) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 15944596496389) (lf 113254932774964) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001394393259) (lf 127550328922204) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638257863) (lf 7748461266753439596586) (lf 15638257863) (lf 15638257863)) (lf 3490125)) (node (node (lf 51129237020685) (lf 109956800544840) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 1098953083654471688) (lf 1663171) (lf 1663171)) (node (lf 2007157) (lf 8560199080687033729084) (lf 2007157) (lf 2007157)) (lf 105558753960000))) (node (node (node (lf 2617319431) (lf 7896107267041817853976) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 1098983321835044876) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 7231871355800711905300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056431)) (node (node (lf 85771370446980) (lf 95663149187118) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987297813) (lf 1098983324385181746) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492372788973043788) (lf 7748461263454904713252) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3162411)) (node (node (lf 85772108734596) (lf 9150422830154240180278) (lf 85772108734596) (lf 85772108734596)) (node (lf 4094124085) (lf 6051198663690790535176) (lf 4094124085) (lf 4094124085)) (node (lf 1925227) (lf 7231952437086679138354) (lf 1925227) (lf 1925227)) (lf 3178845)) (node (node (lf 270363) (lf 117653516222540) (lf 270363) (lf 270363)) (node (lf 98530627489893313900199942) (lf 7453223273088327909388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355885498596) (lf 1044942872669552708) (lf 136355885498596) (lf 136355885498596)) (lf 900799095143563280))) (node (node (node (lf 40133852209159) (lf 837755296490618908) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594819598) (lf 81370236551188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 7453313349478921994260) (lf 51132995510293) (lf 51132995510293)) (lf 3227907)) (node (node (lf 1187857) (lf 927837186387722286) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1098983325056270396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 9002902910864219226148) (lf 1876131) (lf 1876131)) (lf 3211577)) (node (node (lf 31337759285257) (lf 9150449853951027707962) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 8560027915313891016712) (lf 106115557187741) (lf 106115557187741)) (node (lf 16913350884) (lf 9002920932959310135346) (lf 16913350884) (lf 16913350884)) (lf 3482023)) (node (node (lf 1564815) (lf 136347495825492) (lf 1564815) (lf 1564815)) (node (lf 15638012103) (lf 765688908641288204) (lf 15638012103) (lf 15638012103)) (lf 9150697582724241866934) (lf 900799095949033488)))) (node (node (node (node (lf 1335431) (lf 783709901536215064) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 74773166784520) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 7305793435686459179020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8255135803)) (node (node (lf 2885787659) (lf 9297996768450533867548) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 860285396503117862) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2040009) (lf 945837291782946836) (lf 2040009) (lf 2040009)) (lf 3178773)) (node (node (lf 5570453523) (lf 927847081589604404) (lf 5570453523) (lf 5570453523)) (node (lf 12953526425) (lf 1098987173548294214) (lf 12953526425) (lf 12953526425)) (node (lf 2007269) (lf 7748524314949199642662) (lf 2007269) (lf 2007269)) (lf 3211591)) (node (node (lf 14698127515) (lf 105558754033728) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 7748479262460251439112) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986896947) (lf 9002956965054864048184) (lf 7986896947) (lf 7986896947)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 819738700702728216) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 882810539720867852) (lf 15637733513) (lf 15637733513)) (node (lf 13893197967) (lf 6125057704176870785044) (lf 13893197967) (lf 13893197967)) (lf 16980598973)) (node (node (lf 1946263563) (lf 981870486714155036) (lf 1946263563) (lf 1946263563)) (node (lf 29140480991253) (lf 891817740988891178) (lf 29140480991253) (lf 29140480991253)) (node (lf 137453652033690) (lf 9002776810074652622884) (lf 137453652033690) (lf 137453652033690)) (lf 3490079)) (node (node (lf 46732801187861) (lf 7516815412) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109979) (lf 1099005860212703327) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 7231970447087142141994) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 85837127537679366701088780) (lf 1117002666804346952) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943860034904130) (lf 6789068428839538032652) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68727329169461) (lf 9002956967253887303740) (lf 68727329169461) (lf 68727329169461)) (lf 684626313834856464))) (node (node (node (lf 9597689991) (lf 963853888912982040) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981793255562) (lf 860280997248581652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 6567806583544469602324) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1958079)) (node (node (lf 1140973575) (lf 837765193303277614) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508531) (lf 891817741928415288) (lf 65424767508531) (lf 65424767508531)) (node (lf 778331) (lf 7231970443788607258660) (lf 778331) (lf 778331)) (lf 3457325)) (node (node (lf 3691175943) (lf 864791191529979958) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 7231790284410349322248) (lf 8389107771) (lf 8389107771)) (node (lf 2056427) (lf 9002839868166017318962) (lf 2056427) (lf 2056427)) (lf 3318163)) (node (node (lf 221207) (lf 138546787287116) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 9002749775282748817420) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121147479) (lf 1044946171204436042) (lf 8121147479) (lf 8121147479)) (lf 963849490866274320))) (node (node (node (lf 9739988966106397196292) (lf 85767544537116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419407) (lf 860278799299035172) (lf 11745419407) (lf 11745419407)) (node (lf 47834326425623) (lf 9002839851673342902292) (lf 47834326425623) (lf 47834326425623)) (lf 3293443)) (node (node (lf 1224988445433233416) (lf 1116988373153251374) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 909834883244310596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 1098968476817260580) (lf 1990891) (lf 1990891)) (lf 3178813)) (node (node (lf 10330428900450345582600) (lf 9150485882748046737466) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 105565801365660) (lf 7231889363602151653384) (lf 105565801365660) (lf 105565801365660)) (node (lf 7584210991) (lf 7305757431078695960632) (lf 7584210991) (lf 7584210991)) (lf 3195253)) (node (node (lf 4362346525) (lf 107764958093380) (lf 4362346525) (lf 4362346525)) (node (lf 1646789) (lf 7231925394598193938444) (lf 1646789) (lf 1646789)) (lf 13872528070710259515448) (lf 963849490866470928))))) (node (node (node (node (node (lf 155653) (lf 79172354080784) (lf 155653) (lf 155653)) (node (lf 319523) (lf 860277697908342792) (lf 319523) (lf 319523)) (node (lf 1908937) (lf 7305739392490930634764) (lf 1908937) (lf 1908937)) (lf 16712130793)) (node (node (lf 84122371432583) (lf 6863008536317934354460) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433745) (lf 882810541331480612) (lf 1433745) (lf 1433745)) (node (lf 14430134423) (lf 846758099980615700) (lf 14430134423) (lf 14430134423)) (lf 3211529)) (node (node (lf 9731956877) (lf 100060658843700) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 1044942878508122180) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 9002776811174164250662) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 10268876937) (lf 981886979388637242) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 801715506637062152) (lf 1564735) (lf 1564735)) (node (lf 16040911023) (lf 7305793459875714990136) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 872488965) (lf 837753097467363352) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 666609717040283660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 7748524300655548481548) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846315739)) (node (node (lf 9597722763) (lf 9150449837458353291292) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 891817740720455718) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 6272640672762163413028) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 12013723795) (lf 1135012667535654964) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1044946171204460618) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 6789203553321033809962) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 14698373275) (lf 1135012667535753280) (lf 14698373275) (lf 14698373275)) (node (lf 106115624304824) (lf 7748515291257270468616) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443662547) (lf 7453367414664683094076) (lf 16443662547) (lf 16443662547)) (lf 105557613084724))) (node (node (node (lf 13221601413) (lf 7379562404179991855128) (lf 13221601413) (lf 13221601413)) (node (lf 1515657) (lf 909804096918732812) (lf 1515657) (lf 1515657)) (node (lf 1695945) (lf 7231862348601457147924) (lf 1695945) (lf 1695945)) (lf 1056863)) (node (node (lf 81000833945388945089052676) (lf 85769423847452) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524332597) (lf 1098971775352168490) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605901) (lf 801730899799851044) (lf 68725718605901) (lf 68725718605901)) (lf 3309861)) (node (node (lf 86321931657363) (lf 7516880948) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150619963546) (lf 6789032397843495747592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196226605860044900) (lf 8560172049193664806954) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359063)) (node (node (lf 103914386186381) (lf 109958679658568) (lf 103914386186381) (lf 103914386186381)) (node (lf 125357748953282) (lf 9002677717688710758412) (lf 125357748953282) (lf 125357748953282)) (node (lf 112434676543674628493180980) (lf 891820484533469252) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 702640711807500304))) (node (node (node (lf 13355835527) (lf 83570400591896) (lf 13355835527) (lf 13355835527)) (node (lf 4093992973) (lf 882810540257738772) (lf 4093992973) (lf 4093992973)) (node (lf 51132995625029) (lf 6936777493816350752788) (lf 51132995625029) (lf 51132995625029)) (lf 8658034801)) (node (node (lf 9731956875) (lf 900815588623450158) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669463) (lf 1098983324787834936) (lf 135802102669463) (lf 135802102669463)) (node (lf 942183) (lf 7305793448880598712356) (lf 942183) (lf 942183)) (lf 3162419)) (node (node (lf 12282159251) (lf 100061195894838) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 6272631650169745866760) (lf 4362575901) (lf 4362575901)) (node (lf 16846250187) (lf 9002857882564526833714) (lf 16846250187) (lf 16846250187)) (lf 3211625)) (node (node (lf 778255) (lf 138546787516492) (lf 778255) (lf 778255)) (node (lf 1646665) (lf 7453232280287582666764) (lf 1646665) (lf 1646665)) (lf 16712130775) (lf 9150404794865009737744)))) (node (node (node (node (lf 155655) (lf 6715317487938654404632) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 860290892048072712) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 8560117989505461846028) (lf 50033081294923) (lf 50033081294923)) (lf 16712114361)) (node (node (lf 13490004101) (lf 819740899725983772) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 909832139095752740) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 7748515297854340235284) (lf 135804116164807) (lf 135804116164807)) (lf 3326221)) (node (node (lf 9731940489) (lf 864793387331960884) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023577) (lf 909835989198389318) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852564549) (lf 828753597075750950) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 1269787) (lf 7600959383852160712768) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 7305739390291907379208) (lf 516143) (lf 516143)) (node (lf 202317723713640) (lf 8560172056890246201400) (lf 202317723713640) (lf 202317723713640)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 83568521281560) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 860280996711710732) (lf 15503646887) (lf 15503646887)) (node (lf 51132458639373) (lf 8560199054298754662412) (lf 51132458639373) (lf 51132458639373)) (lf 2072701)) (node (node (lf 11476787339) (lf 900805693018800156) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 1098983323579875366) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 7453232293481722200100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 14161436819) (lf 981894675969933364) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 1044950569250971730) (lf 103916399648923) (lf 103916399648923)) (node (lf 6912794663) (lf 7231952432688632627242) (lf 6912794663) (lf 6912794663)) (lf 3342667)) (node (node (lf 18143888187405) (lf 105560633147456) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 945830694713180168) (lf 680003) (lf 680003)) (node (lf 16846315731) (lf 9002893916859104002108) (lf 16846315731) (lf 16846315731)) (lf 105558217064483))) (node (node (node (lf 7231862348606289805445) (lf 9150449835259330035736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 76972190040076) (lf 1400875) (lf 1400875)) (node (lf 13826064528) (lf 9002749779680795328532) (lf 13826064528) (lf 13826064528)) (lf 909407)) (node (node (lf 702640716170477700) (lf 864786790262145070) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 882810542271004722) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995575837) (lf 7231952429390097743908) (lf 51132995575837) (lf 51132995575837)) (lf 3260711)) (node (node (lf 85772108734610) (lf 1117012562409111604) (lf 85772108734610) (lf 85772108734610)) (node (lf 4362575931) (lf 630578720796672008) (lf 4362575931) (lf 4362575931)) (node (lf 16712016101) (lf 9002920928561263624234) (lf 16712016101) (lf 16712016101)) (lf 3440987)) (node (node (lf 103364630364308) (lf 963883575726948428) (lf 103364630364308) (lf 103364630364308)) (node (lf 125357547602052) (lf 6936714439023520940044) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135043461982863588) (lf 945863680062013508) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 783705505637187600))) (node (node (node (lf 7305658333200028598407) (lf 783712102170083356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 909808494965243924) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9002812830075578630164) (lf 46734814781461) (lf 46734814781461)) (lf 3187075)) (node (node (lf 11745222791) (lf 981880382318805038) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 891817742196850748) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 8560172045895129923620) (lf 1925349) (lf 1925349)) (lf 3326259)) (node (node (lf 1253401) (lf 1116992771199762486) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 7231862342004387381256) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913350884) (lf 9002893911361545863218) (lf 16913350884) (lf 16913350884)) (lf 3408241)) (node (node (lf 1564827) (lf 117655261069396) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 7231889365801174908940) (lf 57729259970569) (lf 57729259970569)) (lf 16577781975) (lf 864770298930003984)))) (node (node (node (node (lf 1204357) (lf 702645110390882328) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 909832137216704520) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 846753701934104588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8389615707)) (node (node (lf 7379382255801213173892) (lf 837755297698627612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 63225878470707) (lf 1044940127917113380) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040023) (lf 8560181044298291658772) (lf 2040023) (lf 2040023)) (lf 3457297)) (node (node (lf 3422724115) (lf 1116994970222805044) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 108864469696582) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443580645) (lf 7748515307749944885286) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 10537361555) (lf 9150485886046581620800) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 7231970428395444469768) (lf 1564847) (lf 1564847)) (node (lf 1990771) (lf 909828285973217336) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 7084369463003828371480) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 860288693293219852) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339913230) (lf 1044912086343974924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 14020102025499227422780)) (node (node (lf 13624500363) (lf 927827290380402716) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 860290894329774122) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855771) (lf 7748398213060121411620) (lf 138003407855771) (lf 138003407855771)) (lf 3359007)) (node (node (lf 29139004497941) (lf 5637767220) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 134153237332060) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257831) (lf 828755796099006506) (lf 15638257831) (lf 15638257831)) (lf 3359055)) (node (node (lf 51131384569877) (lf 963880277192048712) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 9003056017858387312648) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 9002920938456868274236) (lf 68727597867093) (lf 68727597867093)) (lf 5756068777307456864272))) (node (node (node (lf 4764803079) (lf 9150485864056349065240) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 1098955282677751820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102157552558725185994768402) (lf 7453232284685629177876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056383)) (node (node (lf 85771571798148) (lf 1116988373152989230) (lf 85771571798148) (lf 85771571798148)) (node (lf 1499191) (lf 860290895269298232) (lf 1499191) (lf 1499191)) (node (lf 12839352759550854397980) (lf 828752497564123172) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3195179)) (node (node (lf 3691192343) (lf 7379562420672666271798) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 6567707497755597504520) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255266891) (lf 7453313365971596410930) (lf 8255266891) (lf 8255266891)) (lf 3244381)) (node (node (lf 270359) (lf 119852807913548) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 7748371178268217606156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554908754148) (lf 1098986069003305028) (lf 138554908754148) (lf 138554908754148)) (lf 79169937899536))) (node (node (node (lf 13745036271621) (lf 864776894657495068) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745452199) (lf 1044940126843371540) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 7748461254658811691028) (lf 64327672045589) (lf 64327672045589)) (lf 3252619)) (node (node (lf 9346855575561) (lf 963865983540953134) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 891820491177246788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 909817290856939556) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 10330320810210796666888) (lf 9298023806540972556346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139101174472891) (lf 9002749773083725561864) (lf 139101174472891) (lf 139101174472891)) (node (lf 2064612) (lf 1098976173398655026) (lf 2064612) (lf 2064612)) (lf 3506545)) (node (node (lf 104463940632718) (lf 138546787516500) (lf 104463940632718) (lf 104463940632718)) (node (lf 13490512009) (lf 9002776796880513089548) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 9150485859658302554128)))) (node (node (node (node (lf 1204363) (lf 6715398552731947221016) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1044940126038065160) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 7748515293456293724172) (lf 129207314800843) (lf 129207314800843)) (lf 16980599027)) (node (node (lf 5033271307) (lf 7379562406379015110684) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 860288695038050342) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1646745) (lf 9002956945263654748180) (lf 1646745) (lf 1646745)) (lf 3277077)) (node (node (lf 10134659219) (lf 105558753935412) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1098987168514957382) (lf 16711688377) (lf 16711688377)) (node (lf 1876165) (lf 891803991859052582) (lf 1876165) (lf 1876165)) (lf 3227975)) (node (node (lf 12550627475) (lf 963875879145537600) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 846751502910849032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255332403) (lf 1044936275599786040) (lf 8255332403) (lf 8255332403)) (lf 3473791))) (node (node (node (lf 11074084997) (lf 819738702581776408) (lf 11074084997) (lf 11074084997)) (node (lf 1515685) (lf 882782499154460684) (lf 1515685) (lf 1515685)) (node (lf 16040714439) (lf 6272631656766815633428) (lf 16040714439) (lf 16040714439)) (lf 16980549821)) (node (node (lf 1946296333) (lf 85769423781916) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412517) (lf 945860936517435434) (lf 64324987412517) (lf 64324987412517)) (node (lf 137453651968154) (lf 6789203550022498926628) (lf 137453651968154) (lf 137453651968154)) (lf 3522847)) (node (node (lf 83417800140907063963435012) (lf 136347495530548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260044443) (lf 5460866824533992112136) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 846770194608521258) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 927851480038883400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 6936642381429482881036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 112434676557187077582389332) (lf 1044938474623041596) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 702640710196887568))) (node (node (node (lf 10134560903) (lf 981868287690899480) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578863022218) (lf 860285395295158292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 6789167512429386874900) (lf 981902380672499858) (lf 981902380672499858)) (lf 137455464202430)) (node (node (lf 3154255887) (lf 837765193840148526) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 945860937456959544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 7453331372673524531236) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 5838921751) (lf 9150449851752004452406) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 7305577260705321746440) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925323) (lf 7231970451485188653106) (lf 1925323) (lf 1925323)) (lf 3514795)) (node (node (lf 221199) (lf 981902372551442508) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 6272640659568023879692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121147447) (lf 1044950569250947154) (lf 8121147447) (lf 8121147447)) (lf 1116971880478572560))) (node (node (node (lf 9740205138888510980100) (lf 963856087936040988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 860280998322323492) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 7231970434992514236436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3318163)) (node (node (lf 1224996691971784716) (lf 1135002771931168814) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 945863686705791044) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925315) (lf 9003056033251550101540) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 84122774184073) (lf 102260219150394) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551351550138) (lf 7305676339897124077576) (lf 138551351550138) (lf 138551351550138)) (node (lf 7449731119) (lf 7453331383668640809016) (lf 7449731119) (lf 7449731119)) (lf 3277173)) (node (node (lf 2214797329) (lf 860264503768612872) (lf 2214797329) (lf 2214797329)) (node (lf 15638012101) (lf 801717705660317708) (lf 15638012101) (lf 15638012101)) (lf 13872528070710259417144) (lf 981863889644388368))))) (node (node (node (node (node (lf 286725) (lf 1116971880478834704) (lf 286725) (lf 286725)) (node (lf 352291) (lf 860278797419986952) (lf 352291) (lf 352291)) (node (lf 1646729) (lf 7453313345080875483148) (lf 1646729) (lf 1646729)) (lf 136905775456441)) (node (node (lf 10268778631) (lf 7084369465202851627036) (lf 10268778631) (lf 10268778631)) (node (lf 12953444497) (lf 882795693293994020) (lf 12953444497) (lf 12953444497)) (node (lf 16577650887) (lf 8560136008302017871892) (lf 16577650887) (lf 16577650887)) (lf 3293449)) (node (node (lf 9731956873) (lf 100061195714612) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542169) (lf 1044942872669577284) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852597349) (lf 6789203551122010554406) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 12416393365) (lf 102262098264122) (lf 12416393365) (lf 12416393365)) (node (lf 532543) (lf 9002812823478508863496) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 7453367412465659838520) (lf 16040714415) (lf 16040714415)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 864774695634239512) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 860277698176778252) (lf 12282355879) (lf 12282355879)) (node (lf 51132458688581) (lf 8560181039900245147660) (lf 51132458688581) (lf 51132458688581)) (lf 16846250203)) (node (node (lf 10403029131) (lf 9298023790048298139676) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 945860936248999974) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 6567788577942053109796) (lf 51133398278219) (lf 51133398278219)) (lf 3473689)) (node (node (lf 14161207443) (lf 109956263641140) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 1098989372571549770) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 801734198334734378) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 927847081992372288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 882780299929878536) (lf 565315) (lf 565315)) (node (lf 16443662515) (lf 7748515319844572790844) (lf 16443662515) (lf 16443662515)) (lf 136347495333923))) (node (node (node (lf 11074183301) (lf 864774696439644184) (lf 11074183301) (lf 11074183301)) (node (lf 1908921) (lf 945860934504169484) (lf 1908921) (lf 1908921)) (node (lf 13893181585) (lf 7305649324896429572116) (lf 13893181585) (lf 13893181585)) (lf 1007727)) (node (node (lf 86321394720907) (lf 1116978477548601372) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 828760192199360562) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398229021) (lf 8560090981101837107236) (lf 51133398229021) (lf 51133398229021)) (lf 3326245)) (node (node (lf 86321931657349) (lf 136347495596084) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 6936606350433440595976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040712) (lf 9002893906963499352106) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424599)) (node (node (lf 103914386137229) (lf 1117002666804412488) (lf 103914386137229) (lf 103914386137229)) (node (lf 109964384813188) (lf 6125057699778824273932) (lf 109964384813188) (lf 109964384813188)) (node (lf 112434676557187076642734132) (lf 9002902928456405270596) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 7600761199080276983824))) (node (node (node (lf 11208417415) (lf 1116976278525345816) (lf 11208417415) (lf 11208417415)) (node (lf 4093943821) (lf 882786897200971796) (lf 4093943821) (lf 4093943821)) (node (lf 64327672045651) (lf 7231925398996240449556) (lf 64327672045651) (lf 64327672045651)) (lf 8658034753)) (node (node (lf 9731956871) (lf 9150485876150976970798) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 1098979471933562936) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 7453367401470543560740) (lf 942187) (lf 942187)) (lf 3195187)) (node (node (lf 12282159239) (lf 963870381587398710) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 6567779555349635563528) (lf 8389140541) (lf 8389140541)) (node (lf 16846250155) (lf 7305793456577180106802) (lf 16846250155) (lf 16846250155)) (lf 3309929)) (node (node (lf 86441664369572614215221262) (lf 981897974504915022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 9002758782482003574796) (lf 57729259987013) (lf 57729259987013)) (lf 16712130743) (lf 837748700628860944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084252369413516525592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 882810539452432392) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 9002839847275296391180) (lf 58829174317131) (lf 58829174317131)) (lf 16712016057)) (node (node (lf 10268844169) (lf 819740901605031964) (lf 10268844169) (lf 10268844169)) (node (lf 32439284441139) (lf 945860936114782244) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 882786896999645204) (lf 135804116066455) (lf 135804116066455)) (lf 3375377)) (node (node (lf 1187981) (lf 900822184887795764) (lf 1187981) (lf 1187981)) (node (lf 11511308769138242387992) (lf 909835982755938374) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 7852564517) (lf 9002839861568947552294) (lf 7852564517) (lf 7852564517)) (lf 3195205)) (node (node (lf 3959660571) (lf 900825484228100160) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 828737104401334280) (lf 1581247) (lf 1581247)) (node (lf 202318730371182) (lf 9002893914660080746552) (lf 202318730371182) (lf 202318730371182)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 83570400329752) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 860285394758287372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495245658989821964) (lf 9002920912068589207564) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 68727329235005)) (node (node (lf 13624270987) (lf 7896107269240841109532) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 860285396771553322) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 6567806592340562624548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473693)) (node (node (lf 1220629) (lf 109958679560244) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 1098993770618060882) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040927463) (lf 7305739408983605051434) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 51129505521677) (lf 1116998268757901376) (lf 51129505521677) (lf 51129505521677)) (node (lf 1614019) (lf 8560235080896750436360) (lf 1614019) (lf 1614019)) (node (lf 16846315699) (lf 8560181066288524214332) (lf 16846315699) (lf 16846315699)) (lf 105558217089088))) (node (node (node (lf 1105927) (lf 900803493458673688) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 1044940126306500620) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 6789149498030877360148) (lf 1728595) (lf 1728595)) (lf 115457138689183988937637950)) (node (node (lf 79174300680324) (lf 900815587817979950) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299813) (lf 891817741525762098) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718556701) (lf 7305739405685070168100) (lf 68725718556701) (lf 68725718556701)) (lf 3309863)) (node (node (lf 83572884127876) (lf 136347495825460) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738222026781) (lf 8559919828922833928200) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016073) (lf 1098971775352143914) (lf 16712016073) (lf 16712016073)) (lf 3490139)) (node (node (lf 103364630364300) (lf 981897974504865868) (lf 103364630364300) (lf 103364630364300)) (node (lf 47834058006599) (lf 7231862344203410636812) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135043461982863588) (lf 8560235113882099269700) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 819734300642934800))) (node (node (node (lf 1122313) (lf 783712102706954268) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 945860935041040404) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 6936804515414115024916) (lf 64327135158293) (lf 64327135158293)) (lf 3195139)) (node (node (lf 13892968591) (lf 95665028431918) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 105015977672764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 9002893903664964468772) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 31337759301653) (lf 864793388137316410) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107741) (lf 7305649318299359805448) (lf 8389107741) (lf 8389107741)) (node (lf 1917156) (lf 7453376416366379712562) (lf 1917156) (lf 1917156)) (lf 3441009)) (node (node (lf 1237135) (lf 119854284357716) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 7453250294686092181516) (lf 13490512069) (lf 13490512069)) (lf 16577781943) (lf 9150449830861283524624)))) (node (node (node (node (lf 1138823) (lf 702645112269930520) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 909801897895477256) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 8560136003903971360780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389615675)) (node (node (lf 1138699) (lf 837755298235498524) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 1098983323445657636) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761433) (lf 9002902902068126203924) (lf 1761433) (lf 1761433)) (lf 3490065)) (node (node (lf 5570207763) (lf 900825483422728244) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 108858027245638) (lf 12416639129) (lf 12416639129)) (node (lf 15638241477) (lf 882796792604295206) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 10537361547) (lf 9298059838636526469184) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 7305757404690416893960) (lf 1581121) (lf 1581121)) (node (lf 7852679251) (lf 9002920936257845018680) (lf 7852679251) (lf 7852679251)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 7379517368183718068248) (lf 4630814725) (lf 4630814725)) (node (lf 1908903) (lf 828739303625916428) (lf 1908903) (lf 1908903)) (node (lf 13893198023) (lf 1098955282677727244) (lf 13893198023) (lf 13893198023)) (lf 16980599029)) (node (node (lf 1155085) (lf 85767544733724) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 882810541734133802) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407790235) (lf 765702102780821540) (lf 138003407790235) (lf 138003407790235)) (lf 3440927)) (node (node (lf 46731190542357) (lf 117653516156980) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 134148203995228) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 8560118005998136262698) (lf 16040911047) (lf 16040911047)) (lf 3440975)) (node (node (lf 51131384569869) (lf 981894675969966152) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (node (lf 68727597867061) (lf 945859282015502396) (lf 68727597867061) (lf 68727597867061)) (lf 684626311687372816))) (node (node (node (lf 2617368583) (lf 927825091357147160) (lf 2617368583) (lf 2617368583)) (node (lf 837765199679471754) (lf 860277698713649172) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 7748380189865518874644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023663)) (node (node (lf 1171471) (lf 819750794793762862) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 882810542673657912) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788972978204) (lf 8560118002699601379364) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3244331)) (node (node (lf 5838675991) (lf 864791189114060854) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 6789068426640514777096) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181262891) (lf 828760194145517618) (lf 7181262891) (lf 7181262891)) (lf 3277149)) (node (node (lf 270351) (lf 7516880972) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 738667310877016076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138555110105316) (lf 9003056050843736145988) (lf 138555110105316) (lf 138555110105316)) (lf 927820693310439440))) (node (node (node (lf 40133315338245) (lf 900805692213329948) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745452175) (lf 1044916484390510612) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 828743701471100948) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 18143082815497) (lf 981880382318870574) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 891820484734795844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 945846087875969060) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 10330428900450345598996) (lf 900822185156345914) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 6789167505832317108232) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 9003056040948131495986) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 2214830105) (lf 105012756471820) (lf 2214830105) (lf 2214830105)) (node (lf 15638012103) (lf 6789203536828359393292) (lf 15638012103) (lf 15638012103)) (lf 66528306077753) (lf 927820693310636048)))) (node (node (node (node (lf 1597579) (lf 783709903146827800) (lf 1597579) (lf 1597579)) (node (lf 56628540137479) (lf 1098983321566609416) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173398212802) (lf 882782498953134092) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980599019)) (node (node (lf 2885804043) (lf 864776895462899740) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 860290894061338662) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2039961) (lf 1044916484390486036) (lf 2039961) (lf 2039961)) (lf 3293461)) (node (node (lf 10403094675) (lf 963875879145439284) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 945866978798223434) (lf 16711622809) (lf 16711622809)) (node (lf 1876133) (lf 945847187387596838) (lf 1876133) (lf 1876133)) (lf 3260743)) (node (node (lf 14698111123) (lf 981890277923455040) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 8560136001704948105224) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7718199347) (lf 1098979471933538360) (lf 7718199347) (lf 7718199347)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 9150404799263056248856) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 891817738975625228) (lf 1351817) (lf 1351817)) (node (lf 13893165199) (lf 6567779561946705330196) (lf 13893165199) (lf 13893165199)) (lf 139105000128700)) (node (node (lf 42333143965709) (lf 1116978477548535836) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 105014769713194) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126020317460381850) (lf 6936777502612443775012) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178789)) (node (node (lf 83418980732527781374738436) (lf 113255335444532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010609527555859234970) (lf 6051162634893771505672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 8560136020396645777450) (lf 15503777959) (lf 15503777959)) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 8043708267617806041160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 7231790286609372577804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 112434676557187077582389300) (lf 1098981670956793916) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 6715317483540607893520))) (node (node (node (lf 11208302727) (lf 83570400526360) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 828743699524943892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 6936741465019331723284) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8658067577)) (node (node (lf 5301739535) (lf 864786791067549742) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 105015709237304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 846766896073637924) (lf 778319) (lf 778319)) (lf 3408175)) (node (node (lf 10268893331) (lf 7896107283534492270646) (lf 10268893331) (lf 10268893331)) (node (lf 4362575925) (lf 7748299118475156291592) (lf 4362575925) (lf 4362575925)) (node (lf 1925291) (lf 7305757427780161077298) (lf 1925291) (lf 1925291)) (lf 3162467)) (node (node (lf 778267) (lf 1135024762163740748) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 6789149493632830849036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986667575) (lf 1098993765584699474) (lf 7986667575) (lf 7986667575)) (lf 7084369458605781860368))) (node (node (node (lf 9740205143286557491204) (lf 85769423585308) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 860285396368900132) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 7305757411287486660628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326211)) (node (node (lf 1224996691971784712) (lf 837769590141796404) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 945863680263340100) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925283) (lf 6789167522324991524902) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 10268893333) (lf 963872580610654266) (lf 10268893333) (lf 10268893333)) (node (lf 1135012671898730652) (lf 8560054936911655288840) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943823) (lf 7748479288848530505784) (lf 16040943823) (lf 16040943823)) (lf 3309941)) (node (node (lf 4362346521) (lf 630578720997998600) (lf 4362346521) (lf 4362346521)) (node (lf 13490495625) (lf 9002812825677532119052) (lf 13490495625) (lf 13490495625)) (lf 136905775554793) (lf 79172354015248))))))
set_option maxRecDepth 524288 in
private def p22070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0272fc4f70b9d1d2e3ae874a8ddf1e1c3774e5d8782396e38a877e9a3304544b94c5398a6346268ac277015a096a076c1a302a503ae07680eb00410f061d383c098af188431f445f876a117a629cc5318ae11dc68a4c5388de11ac6294e59831e06f26e6c46f1b99395e23b846f1b9d1ace38586b28683188c1a04e55817a38640dd43cb807e0f2a729c39302c60bba3c2c7870f09377e13a82589a4332846ea846d1bbd25ce1d3803502822eb41e0445f8b62117a44cc973114a0d3444c4d1998b234842368d189b7732246dd846d1b59117e096845e86870e441a14e5183d2062a727c1e90399393609184609c9714f429c865c853b082414e497386b20d944b94e49876a048c22f4e478c460d0a708c3b508bd1d9e3b386878eb61a1a36ece110db90d161c883449c8b0e4431183449c8706640e74e418ad202d412e42178416148c10b4e3f8a1215222c0c5850b02140a1dec3a7077938f63f880bd115138ee1f68509078120d641a8e3b1c7a2404186890a9c7b0c0418289229c7720d441888230606209a71cc20b1c711c563ad87148d3f1d6c34f4e398086085a71bc3a7085a06cc33a8cab175b1c5c350c6fd0d412e9e5d68bb308d62e9a71ac13b03790e961c783a49c6715ec1c680dd04e138c63c987950ed938be2bd858e9c5b198c1ce4e2b81aa1972714c6070cb91b963c786e49c4f140c2e4856a9c4b04b423142dd87160b72711c6850e1d388601583be9c3f1e6c36e46ad8f2a1ab270ece110e69035630f861d0a050346068801301a9386e05584229c33077407e4e17832212ba70ac0ab0849384e2898e0f8aba15ba702c3910c5619721e4c049079137f62d8812d054d37e62d085030bc6174a655c2bf08ee04540a147918a1608523bdc52d00b20f5a3b2c07d0e4b1b04342c7910d091c6e08680cc8df7080c35f870d0ec608541e085b90a911bce38c870c8dab00e436a46e981961b9e0e081f48daf0cc40fa46d58216033a33cc6790efa1712369c5f102d20bca34ac0a70d291a76392878f0e191a5600b8013014a043404a817d82fa07d233ac50d006a11dc1e1467188de045c0a1466d875a165c08b84588c531b0c28cc7690d39123e0ab85db02f20dc62fe830f8d521d743c541538c4212ea0a6c153002a053212ac4050aa201d6302865c803f0ecc2b480b5084500263148340800f02a413a825a800b047c08e81f48007035c07980df00ea01dc06e85190e361a546fe802b0052009c0118007000a000c5428c4501aa033c2b881c1038e005c00e801f015202ac31681f519b633ac6598ce70aae383c676830f0ade13d427d855b0ab21b9c32e800905da1b441198cc1199a0ab41918df90daa095433886d30dae1d9433686750df61ba41b8829f053213841818548801300ac0148a8500de32ac140800905163394125831d0622123c2f9430f805600a427584ef0a0a146c6778e1319561bcc187823319991bce2338ce9090a117a187c5f7058a001c00185c71c0a1dec33686710da61bcc12a834d061d384e0158029001233941f8848907c1383e0158029150a144c2b784f50ab61564707865d0bfe154411b83f3195600246724e0f8a261b9e2b8856f0ab618fa364c6e70d911a560158029004a008c34a83c7179d1a5670786949beb161c22146d1842237d2340c6810da100260048007000214b411183d50d9e1c863ad8720878f0ebc1e34e118f361daa4aec78f0e491a5601580250d2a257238cc66d0e31382638c86e78f1e1d8a34ac6951c11146607981a90dce1462705c67d0e4d146628c8025005200ac5e7871b875e008c1e3c3fb078d1466079871b0a3138163b187791c091d0633c87408a3314647058e0f8046380a706c6710ec9382e01580251c1308c45f14e058a9213942de471b83521b9a375c6790dd519f6338871a8a3306a406e807701be03cc0118009000e000428c852b04461b3c33e872107aa381406a802b005200940118bcf17a20fbc703c3af078d38160d485190dce008c34a8e038a4a37da34ac001000e14ac11186c90cda1d8c0158025004608f46018df70a0a148c2a485f718451466011869501aa1462700c3af07952576012802b00462572373c02301a914660158029004a008c28c8bcf0dce2f62365c7910d9537fe28b86e69bfb147c0118df68dcf0ebc1fe83c8879b0ebc29083cc8d2b00ac01280230416035434a46d58dce1b54003800500060a7c27382548a3314645e7851717b137ee3c786c89bf313942718007000a000c14f82550dd21e0c36b4df78416085a4aec20b0d2b085c28cc5190a4a30822bac7730d2915c62ba84ed0ae1059e0b38165004121360b0815f004120fe310819b09750e7e1c3839e8baf048415340f9817a03e22e8c5d709de174241ac83f109a0c2c17f8834909b20fc4ae82fd109920fe18482fb060e20fa4b8c35312e137d609085a7054d37ce0f481ce9b0f361c6c584291b29361e215842d1b0d37c60cb819b084937be0f581ce9bdb11c42328d9a9bd7083427b82a1045d379e6f48deb1bcd2fe65fc8bcd057a30626f5cdeb19c60abc6b24de99bd20b1415682c1199137ae15982c9197d379e6f38de99bd20ae41678cbc9bd3336415a8d5a9bcf332c6a882bd1b05018e031806703e937966f28de7004a00a45db4de79bca2d4c0178b3c9bcb009c0168033167d) (ReplayFast.packedGroup 6 0x1e40aa81791d7f3a4c07f4ebd8332391275dc66306ce3a6a75cce4312293ade39a84329ce3035c0778e710f3917a62f4865c9d6b1034759c57d086516ae2d5865c9d63011c6fb4ea98a9238343604e7b929e1f74440893d017e07e47548283124619a41b28e8303ba39ea754c94f0fba220449e80bf03f2235475489230cd23aba754c8d5129e1f7444081f9127a02fc06e80fd0d1e387c719824d0d261bbc758895100060e9417c8e8f06360c4475789151062242c320834102aa3aa2758c62d0ae13abe06e857b0f393ab60f58e44869f063c1a781be9d33037474c4eab81ba03f2754c28d05b93a9e0c7861706513a962af82589d471484700477d8efa1c02750c433081610344a68e9f8c4239d274dc20101823a0a713c147028a00823d4c24f0651132e3a3847e8007000c3ee894f0692132c4918669089225042bc858f0eea1ddc39c87091cd2075c0ff88310f4f125c4a5844b089224c471b89408997000c14487dc800724f44a78e2706921ea43d384cb06f20ddc49189150cd208040608e691d1e3a0c38386ff0e021c1446a80d703ba036c06c80df0d2e1bd436c877112820404134826b0b1e16342c38003049a1c2c32382810d7e0c9c113866b0526242a265c93d129e0d244a886611d36248c10084ca9d37253c74d89509d3b01e407f4e9b9c4e0d241b989151c2e3a6614188d49c4f253c44083491c4e1f74142828911aa248c744c57b1d01389e44081f906923a244918e6b0e0e1a5c358893d017e389c70c4e899d122204141837511aa245474bc0bd1d1d3a560228e069d0319a47404e938d4a1a4a748c6c70e2d3a3e06e824f01fa38cc70f868e9d1b07bc0c54e8b81c610d273dce6b0e0e1ac40fd893d017e39ea744c88112a20e0c14482830fba23544a781f9017a03742bd86610f3912fe31584be9ccb15e47324e8781be10d41f585909d0b01040664e83873e399c07e4e819cd639fe716858e8f2f069425e46b38d661e5a73ec16305e9386670c81be9cf7389c0df4e798a3a0f1273bce67073d39d60cd84bc9ce714fc1d844cb873e1c04382877d0ee2163c32384cb0c6939c62bc89409c2f185c3c3857b049e1dac70f86f51c2e09c2737c1a50c5612f22c9c6ab0ea116362c986430b1939b621783b9128d39ae0fd8e698cd20e7a733c6970e0d1b6e1cf826b0db61c12732c0df086539563b885909c77188425e4e378af20f3c21a4e2d8e121dda713c4cd128d3886061826a8d531aa438344cb8996251a70bc1dd0651377e3cd80fe9a2b15f413946af820215d43574cab8e821c4a3d0c0151c211e7e02d805d03e91d7e0f3875e8f3b03f42c7879b8d321dda3ccc0df01fd1e5609685b105511e4e008801902a11bee28686fa8f2307e472a46e980821ba23c7c51b1c4d1e1e3308e2e81f307e407c4783805638ea3b9c20d1bbd0e1e1c38e2c8ebb0e9c710475b806a38da3a7c4db1c2d1c2e1018790874300d46554007841e001a14cc20905310e361c383a084e30e34138441b8756106a1e8c3a907a10f5e1d483d685bf0e2c16f4225840a0892111c20504450886102822084e70e34139426f871a09ba20bc3ab082d08561018214853f082414f429b84120a6a1cec38707390e6e1c3839a87330e1c1cc43bf874e0efa1ddc3a707750f0e1d383c288af0eb422b43d387520f4a1eac3a907a90f661d483d888a70eb42294455875a1152257c4db095d10ce26f84328d6f1c2c35b47098e161c2237cc70b0df11bc638586f08d571c2c35546998e161a620f3c75d03cd1ac63ae86b08e671d7439947398eba1ce237ec75d0e9d1a5e3ae86968d531d74354400f8dfa003a363c6fd0d8d1a3637e868c8d131bf434446ed8dfa1bb233dc75b0cf51dc63b987708dc31dcc37046db8ee61b6a3a3c7870e8d1df63ca87928e5f1e5439746f78f2a1bda36cc7950db11af63cd86bc8cff1e6c33f47458f361d1239ac79b0e691bd63cd86f48ed31da43be47578ed21d5a3aac7830ea91ca63c187288d171e0c34544e98f1e13a2335c78f0cd51cf63c7873c8c9f1e7432747618f42193a3afc79f0c9d1af63cc864e89d31d7c27446bb8ec213a20f3c6bb03cd1ae635c81e68d6f1af40f346b58d6e079a33fc6b503cd003e33f800e8cf719ec00746778cee003a339c673001d19be337800e8cd719ac007432787120c9a194c389065112b626d84ac88fb137423e447f89ba11fa21ac4df086910561d5841488330eac20c44138756104a22cc3ad08b10f2e1078d1486830e441a043af875e0f2a723c3911c8d39361da8e4c9c4b16c47124e158766385233ac3a70ce9386e1d98e1a8ef70ea43bd43c9875e0f22004c3910011175e02483c685030e541404257841e095a12dc20f04b509661078258878b0ebc1e244218766108220fc3b3083d118e10885d685e30e4c17842f587260bd217bc39305ed116e1da845a868f0e441a3433f87220cfa117c20d045d0976107825c8547084415142a784220a9a22ec3b508c50f861da845c87630ec41f042ef87260bba179c39305e50aae10882aa854b084415242a984220aa212fc20f04bd0f8e1d883e287bf0ec41ef43db87620f6a1eec3b107b9108e1d98422884b0ecc2124461876a11826f8c3b31be139061078e409bfb08446fe46d387261b4a1e6c04907991a963c386a49cc7070c0fa4e61806a)) (q (ReplayFast.packedGroup 6 0x208c190816d0126281c03f80551035208e55585f5064a206e1f88aa4875f01cc1d78e7907ca2aac285807307260e3c014870b0d8a1b043438e0d103617d4190816d1045206e1f285490a52206a411c07f00aa206e1f78aa48d7b072c1bd435190ea21cc1a888828d730e441c7837c8c3302a412b454f8bea0c821d7c245140d09be1f5852900aa0f5a039c213153a01cc1378aa10a9e000c30c8aab049617dc0498aad0a420eba30cc4010c31166e31482148a9f166c2a786198a2e07c4779459b8cb218440b8824a864b0f9c2948e3e84df09bc52c80370a220854362869f00e605b477a814108e62aa216dc395071e0a2a137c0370a22085435f86e500e62a7477b8a9b04260e3c75f826f155a182c28a80030ba616542d28aa702360a74181891d08ca2aa2137c21300e63bdc54d8511006e085435f86c50e2a06145038ebf0dca05b454e826f07ca0fa4552849f0a66000c2a884ef0b320e3c16c8aa7023611ac14e830312390b662408e4884df00dc28883c11dce11ac0278055154e2a9424083f701c314cc1d84073953a0e4c1c7883500e6182c070416f8076048c0a740e187260e3c54e883500e60b6c2fa8ef71536084c555824b0a161c2c35f86c50d821b9434f8e0d01c205bc52c41718a42100c1d7416f9dea01bc1c9838f106a17d44fc8391070a0e54088816f104e208c412881b0f6e04f416c80dd040203fc0c786b882df0e441c28393072a05bc0b8826f060223fc465829d0f9e139430c859b01ba03fc2a2868f0af619a435e426f87220e141ca838f119a24343e880dd01fe1a3c70f867f064a09ba3d2c393071e193e48188290602245a070c03b029e00640708aa10c9e1b8608880948c9f0f941fc8e3f0a522a92070c03b01c10b6e0118029006e281c55080e18a42100c700407387260e3c54e88350cb218440398023006e37fc5504073953a2ab41c9838f106a19643088eed1df629642a78ef71536166428785f5042a1afc36187690b8616fc0398ef100762a840a7846b02462a9a039c62d153a3bdc54d820313f20e441c9838f140e01cc47f890106a20df454f407387220e141ca838f05b60c0446687a5121a245c49082930c2e01cc2bd86610c9e19ac37080e104e53bb61c9838f106a3bdc54d85990a1e17d44fc8391070a0e544138823104a206c41782db0af619a41248a070052085436187690b7e185c1a88eed0c9e1bfc370839f03ae09ca77dc393071e20d42a6854f1dee2a6c2cc850f0bea00cc10a86c30ed2170c23b83c515413bde1c88393071e0a941518dfd1ce2169c0898aa714b22ab423782d30066143c10a86c50d861a7c3b481411dee05b42fa8321106a2a7277cc63d06f93bde1c88393054a16542d385c315593bd61c88393022604541518a9a9de73804778804903153bc628b83ae9ddf16947264eed8712185c35e4e838cd216be1008e828b5716bc2d54eeb8bb617e2774c66b0d360502759c0e31d653b9e014850f05923b9603f872504293b8e029802b00fe388c1de4ee1834a18ac25d408981ca039c0104085832e065404480850041399e733838c9dbf17bc17b4edd82ae176c23e4edb8a220f0216fc30502aa177416f449182d21242095c5db0bf5049e095812703e90ffe1ff803e9db305540ab89669daf076c0ba4ed5872206640fa4ed380f22352768c22705013b3e7388de69d9b0ca41cf86f70e013b2e0548ec98abe096a75ec3771d793b1e0cc8e468fcb0bec3f24ec38b4e174a75fc187030a092a71ac191098638d275dc61b12953ae605f8eae9d431af47624e1983f21a5c3588e1882f707e409a80791d7e05ea357c6af03713a6602982249cf701e40bc46358c2a18d20b2c16505dd39b60ae8e6c9ce304841514e6d89ba0e242ef828f05ba1bc43b0494b849e38cc4a5832892a300640a4494f8cc207e405e879c8997132c39b494d8d6e1cea0dfc6b3037d252e37b86de928f1a9435a4941830e053249ece0d0e1d011602283c68f3f00ec3cf8020807f00fc70349318d4a1c0c1c64923830a053248ac4ed09f6174a3cbc25b04ae15a43cb4881807a20c628f8df68fbb14542e941bb826e06ea3d3c39f037e1ac438346d19d220f02001c6d1129e11244a085790fba248c33480030f4e1cd476240038da2043c4a787dd124619a422489410af2000c2c787770e1239a41b2834d1d7222023d3c7dd124607fc41881d7129e1e9c368490b832a065c01048d582aa05e23eec2890da11cbe0cd81ce8da31f740018ec3129e1f74368866912463a6473d894f0da219844a886691246190c49e87dd018203f434787351d422504222890a8da324f44a78e7b0fba000c0608eaf11aa1b440f080df128211144988283124615c43978947106201e408086930aea1a9438281751cd204bc1a681cd033224524a3c003092e251c260894d033620fc62b81cd0e631694724472f8e620404348872f1cd91cc603c8831092e252c4a383b9085e1cc439787470eda16342c783eb0c9611fa368c7dd129e24f40608eaf11aa39c41ca8e7b00061e7475d857712a20a0c4918e9b069a24540cc8e470c4607340fa863f0cba0bac3684ebb8fba253c49e80c11d5e235475d828312451ae62ba86b89d8b1dac2c7490b92620a0c4854ec3840207f449188311d830c6c1d2490b8fba000c14583a506360be418888311216) (q (ReplayFast.packedGroup 6 0xfac35c4b1b81e60b6a579ca3b04c62ada572cae50056009451d4ae5941e00c44fe4adf945a3afc5214adb8a52151a039c2151d220efa02fc073046e017a567c955060a2652557c09b013a2adc75f8af8954f0b2410a405f80e608c402f4a6980561c5c38786891c1a01fc1828e3e80bf385402f8a1d943a142c2848a84943b2c142888a9480bf385402f80728d6b1bbc35a4a1589ea15aa509c4eb09ea15ba4b9c391072604841554825821a1e9601d8185080e0252207ca9f13f90c3e0ab812b055b0c3c0bb42398aba386a049c4fb0ae5017e156805f150a024c11c849f00be0ab454280930472183402f82ad150a024c11c8aa715122a541f38a8109361e9211cc393071e08e441a8321150108e6156851b154e2a245428a9507ce3bdc53f839107260e540b6823914ae05bc54085d30ba213dc27d863d045e2a0c00b882504be29f211cc11512e611b42e985a5151d024e5538a89152a0f9c77b8a7f07260e3c54b8a15000617dc540832102da061c4a08a5680bf0ab455383930cb20e5402f809316322bd458d83a7006e103c2fa86110472284c1f682150d8a1b0438a8e0d0f0638fc23584770a4e2c44534822f0246061c008814e881f2a9c77b8acf07260e3c00185f715b608e41908187142605b453483ed1281024e77b8093081e2ce45688a15155e05b401b82150d8a1a7c343871515be0fa450e818514ea11dc08a814095bf05b41e0847714ea061435c8a1c955f0e4c1c7883506422b8250ac659046618424a0c4771a31103e2078239128217d401b8efb042925061f3803707260e3c190816d042a1b14343871507821ae450f8477030e280235cc05500fd103e1f3803707520e4c32c838f0c22000c11a840f00aa085436286870e2a01fc3c1816d106a2b942388ade881f287c2fb8a0a812719645828b090d72283c11c8ad70c2217dc001405f855a2a9c4a0840f00660ab455383a700be2c6404982150d8a1c543c184731629024e5538eec80bf017c1f383e91429017e2d98aaf0126017c01982150d8a1c5457983c08127045402a8b3515da2b84049897315e711cc598409387260e3c0b6809295db00cc0b98ee4881f16cc1568af3155e103c57683e9166a29d40b78ae11dce0d3c5604ee7904a2b245784b3587d2015401b83a70a360e4c1c782151dce1b1436087830d0e383403f832502da17d419085d3106a169456f846515b92bb62d98aaf055a2a9c58c8a6907da0d3c55d816f154e2b6c4128ac915d920961c88393071e0c8c48688ff121e0c0c180800309422092207caa7142a103c7764a15846a2872207caf300bf0f9c7788037074e146c101865503da0e4c1ca82150d7e1b1436087190e2a38341df83250bea174c27b859509f6169411784e90976013c00b805f07aa10942078a1495e72a9c4a0caf5160a3bcc35cc52907260e3c01483eb00aa085436286c10d0e383403f854902da17d441a832115ad0ab677b82ad150a2b3477e82b505760abc5848ae914ca2b5c28d863d1dfd0ab677b8aa707260e3c4a08a95151229fc1f382ad150208e4502802b00aa2bcc54b859905722a0c35c862d152611c41e087170e261a243b4807f0b7a153e0b6854e95e7250477b8a7f055a2a040b78a57056e2a0c564c63d0d710ab61c8838f05660ab454b8ef9150525065648aaf056a0aec1578941166a1ae45794eff87260e542ea85d109ee08bc18f8ea9802200640a74b358c7a2bce56a816f14c5250601b8aa716362ce45798a7915ca14a41f38239143e015475483bf1282071c59a842d14a52abe77b8ad307220e3c1a78aaf04c23be45654ac99dee0af4164823315913bf654282bd15993bee3608e0d06491b4636882149def0e441c98395054a0a8c27b8019045d3bd61c883931612206c5664ef3846a283a778caa707260e542938529045e017c5094eed846a284a773c02907d601541ca838f0e2e1a2403e80f305153afe1c883950ad202d412f4ea987260e3c38b870f0d121b1c706807f0e1615240b6830b0bea0c845724e1587f601cc54d8395072613ac11780111c0d105e2ab84169bff19ac35f8214955b13d4211471f8e821c7a555c50b1d521c2a554c2bd04292a9e1c98395154b14fc035822e9543157470a4a9f872a0e3c087828a953b1b1c10a43d18a520f4254dc3fb078929ee2408a5980c20ec2515c0a30aae1062503c5a50b99145e2008517078927e61c88393119b04b42d882aa919715742b5461987220e5430c434f87220e5475241c9838e0dea039c34f14b201cc53d83910726208c54f81c905a20adc5568a9b1037169c15241c980e629ec1d78a2b14b2208c54f81b103da07241c7881b10e9208e1d786bd872207b41c786bc903701cc53d83af072207b454f836503920d3443943af8a3e38e21a7c07314f60a4e0238830842f011c10b40739dee2a6c03982bb14b20abc54e82bd155a05be1c9838f030e024e306832080e701cc12380731dee2a6c1c9838f1556142c1d78aa1006e1c2c36286c30d821a7c34387150ed23834049829307da281c0c483210bea183455685990b8611dc2358a5902de2a9a149c39107260e3c1e083bf122e240c4878293069e2ab42388aa8869f0be41c9838f0b66183400183210cce17740b68189030e17ec5038a590f16020c09e84730d62080405f834e81272a841c9838f07ca) (ReplayFast.packedGroup 6 0x176c0ab8667061a0e3438186a50e8e1e140bc847f07d617f22cec59d0c2e0a7a516c06b1ce5288e18b82f4943f24f42a34a19824e3842500c059044527ee04e842b1a3127e64fc82bd057e2d4a4fccb5505a62d9a4fbc4e708b1275627d825c88af115c00683d68e3f1c7c22949858c4212e2480c4a713a923fe2af856e91ef09d4764481b8aba108a08cc569084902661d68119013219aa3d3c18303e91dfe295805304451b2e1bb82a88d7714a41f5805507a918662958e988b3f14a41f585488b3711241ef41418e861a840a044918be2124214ac4ed09d610dc1ef80170845086e1bb8e4280af28bc02b82af052905be65583c280af292c288803700be015c56f821b148e16940b782d9146a28fc16b852d00b2085411286cb0d81086e232811b0435015e525865503da102c25e8eef148e119402b429582de28d210ec511021700dc10a4097813e01ec10e8097159a28ec53280330576045414a859b1612042c35f8215143a182c155c63d0ba1042e02f8dfb0dca0a7427285950b3e089457e805300b2283c57a8039021612041558e108b37143c2cc8215053a1b9435f4295813e0a5403d8acd00be0b5c56b8115013e0aec2cd8b0908ea2c022cdc03307220e4c1c7860d06f60c840d4816d048e04f450e859a852b01ec56682bb14760a5403d8acd05760e5446942958c322adc1c8824f1225025e04f8a9f14461aec03d8a2f0efe28b408a82bb0a2200dc1d3839107260e54483891311a60a5410a86bf0d8e025a3bfc11505761aec10dc05f07220e4c1ca89071226086c46946bb88e6292a12fc1fb0f4d094608780d0843709442888037074e081410d8dfe84a7046c2cf8458843b027c03d821d15d228e401b85111596298c15d82150d7e0e9c30c8ab504a611cc577425380be08141c88393072a241c48988d3052a094a10ec09f0efe206a04bc05f040a0e441ca821d04361aec3358553012e097a40dc261069e28b23bfc09f00f61dfc1308619156d1e2e28d88ca8eff0e443c5881b14ba0ad448983230efd206e1c8838f059a244c1a6891c8f1709843bf84730f151a0616b86808f17186455f477f8c32296a384c7090f19027e54f8a2680af129c4a1400f840a027c02b800e8d0323fc1a68900895f1a0438b407b80f612bc3c58a2713f20e441c98395071e0a8c73882a5002a007427d85a704be29f43bf837d151e2a1452b846d07220e541c7837b107e2a4c5508a8d094e261412788f68eff2a5c5478a8514ae11b401a859515060b44049862d0b8a1dfc069869f035219c23c5c39107260a8c152801509de37da37ec5f7113112be03d84af0a0e14345828241150912be03d8391072629bc284881b152e090459c407b851a01ec288850f1de901ee03d82da8557007406741e7802e033a089c1a901a1033600e80cc8143007400a80ce80f71e0403d810f144501ee02f80a101e6079c01b811313f20b1c10a86c50d861a7c343876900f612bc37e82ab08da042c50c42ab80be00dc07982c7042a1b14343807b0d3e0b1c01b810b13f20e441c98a19143e045c2d38143055606a477846fd93f211dc0858a19022e165c0a085c307260e3c182830d12b112be02f803701e60b1c10a86c50d0e01ec527824913f902860f380370f02044c4fc810f13ee291c51180a1070a294a050c2d30141123e2898550870b0e441c9881a83cf1e0408989f9051a27ec57e8a650066280416d8a6f14c2028610a859708de045c1d6805f040a0e1435f86c50d861cf434f876908ae116433881410b8617142ed81570c2a13240c881f70cbe17f4247878b00a61bf40f3866b014212ba530c0f3006628ec530805e94df0a3477a4a61842a1b14343807b0216283a03dc05302e601ea500c2d31de91e061c883931ce1094e10e825309d11d3e54e8780812713bc049471b80be0864125411387220e4c73881128b2707f4208c6651d5d044e77389f907220e4c0898a6f1446164c23584108b2700dc1d3805f0a560e4c1c78e151402014c1f687830e1a1c5c3878dfb0d121b1c706822500fe1c2c71f82ff02da17d41908a608823206c53c41139dce00dc1d3805f0a5627e4102839107263bb438586bf0d8a1b0c34f87150ed21c6c23b86750f060f041f283e7157a104450c8b1100720434030809502da06240a08add022617dc15585950b85104639e81170b2e19c40a084e908ae11642e185c503ee055c2088615098e1d3c2fb859302f12af639e805f040a291c4fe8a3f022e165c03084e908ae116423c841107ba10dc521471b806e1c2c36287150d3e0e9c4fc839107261c6c5238a53022e11b42d387830782050415589fd07ca05b400a80190dc11c6e01b870b0d8a1c5434f8b270c320e9c4fc839107262af4561811708da169c0a18783055606a45048015003a1c6a593c0370e1627e41c88393164e206c5974b278d8a1a7c02f852b07220e4c08b846d028606a459382ab1de3005400e810f01992c9e2ca85a7164d3bb61c8839305a60a942d38a9f14a52c9e1d3805f040a1afc39e84e908b2155c2528aa1164d3b9e146839107263b9c7388ef505a62992773c9f915fa0eb451d805f0a560a34102839107260e541518e71054a3bd4089801d14ca165427d803308de097c3858ab70d7e1cf427484590aae12945508af89c2b0e541c7810b051534662538418966b)))) (q (q (ReplayFast.packedGroup 6 0x363c2378d8896bf3db45ad8b5f08d62d8a7b6cf6d08ee11b45d84f6d975211bc5d24f6b88da33e27b4c5990b893d9e2cb85c49ecb33a4622846f19dd385e029876580521d9410a475d8eba00ac70b412d8b6204b2530c66914c239aa7b1c40504953cee09b885c864f3cec1934f5f86b225ba7aec12707c13cee1868f5c9937150c2c84c8f993611ac6474c278a223c7a555c669071920660ff81748fdf0fa46134761841a082c12541bb83ee06ea384c52b15551be61a08f3b1c8d1bc6334858e864f2244180881885bb0e242ee82ff051e1d8437886f905ba076c193405980b208921aac35506ae229a095c70902551f960ff81f70f811f7e7af8844825b04b423047cf8f9e1f7c3f747cf8fca0c2418187ce8fcb1f940014f2580b23c927b0c03901293c4e0fb81351e250e760fd836107393d7e18589169ebb203c181880c9eb70f9c3be4c2d884e10b46164f5982d2128a0a5c12302953d462d382a6873b199c1ce40e781ce01b2115c53707b5059e2758f508037006c00b80110456059c036495f856e356a44dcd8318de0afc6a8436382ae05544af434b86960d841b1889a9eaf0c3418488289eab0c244b04f538cce19a44e44f5189da16227a7c65b0ca63d1a7a6c0a7014a07d27a5c011002603c231ac5db079e18d423f4f49816207d27a3ce4b045d034e0e080d28b6b0c142da4f45802e0f7a7a1c56304b13cfe0ab85db1e6f0c2c79b45b58cbe07dc09b85b51e7d3d0627b84fb0b113cfe0aa85dd05593cf618380029e77068412d41bd899e06f279cc5590ad9160e2ac856e8aff160c2bf4b11860e07fc5884f37827216e41564b11826a0d845884cf199e20fa46764f358336072a359c0ad04b5132e071815d099506f631986b30379177e2ef88fb0b76000a2efc5b70b6a234a265c3cf0bbe132a156c2ad0bf50bde0b482f69de72dd43be83eb13f1311e7798c4710fd3bce09a81371289311e09c88c4862b0c543084b759de6311c79a8cfc96a701541378b5300f927e64fc8b748b17150c2c54f35857e0b4c6634f3386ea0aa2265c4cb08691146228847c8c83190478a4f3182ae25221dcc3b9099a307a797c15505b919be342866e9e5b0a3416e4ef5897a12e40cf8e10885f0ee4266842e98971aa47734c479de6312a3becef5188d18d60f08434870f0e1c3be863499cb0fb41f58ce49e5700dc1e14f29800a05aa4a3c5dd060a17f20bbc94702ed3c9e09481f49e4b14b41ec4f2382d20bd2790c58708993c6e00c8094940314b45004e2382523c6a679c191037e18d24fcc21313f22d8c15d8b868fbf1f7c17f87d099870afc61e4c4799e6311c15f8cc28197029c0654347834a0d1a70bce2301050dc62ee83711c2d3c7e0298f0e8d9314ac3bf86c90a8d2dd64fc8b74873b0e7438485fc960316dc5804bab97562ed41f38ba89e3b01a424483b09e370cb415441c59922327c65140cb838a032a066c04101993c6636787210ef53c5e24b83da9da7004c769458b8cca162a78ac3cf08fd3c4e0bb81db03711d9e3b3807c819b071c06681489447089c5114f118bba17f2787c02b00fa3c36711875c8b1717742c585fd1e171e143b74f098e2a1d7a13fc27f0b113bee05480ce9da7005c04a4dff80560fb4029877f1bfe01f250fc06107bd1bee50f83be84130e9c37d411b8412046a02bc07b00ad2bb61638aec9c2f07f4769435b86b6385a297c52f1df53bc60948ef09cab00cc72a4adf80622b7a730c5091cc129be0188a6e9d6b038c75a4f058a223c12783c3651cd5288e0b18a228f070e9c3c14f05806e0efa3afc5090ebd3c0e00281509e0300ec0c2814e8217142408545318a5e14c432e42dd8bba0b7277fc06907b93bf60f481ca9df7156428985029df314dc1ef4ef780ca07d264fc47108ee327a111c52b04453bd677a82bd0576325a77acc6905a635c2779cef31aee0b4c6354ef3857a0aec6514d679b8e0af46b3405780ae28ea778c1ed1ddf16ac1544eed81d207d2773c1ff02ed209e7738827123a04d44244827827604dc4134ee7901e21d409c88a09d0f15e406f87070e0a1a5c39c87711d0e03fa2bfc57f0a053b96330858e9d4f02a412e4e738b320a72730c3e71cc1173e2d385ce9cab0b1c10a49f7894e27dc4fd4e39802a3802701c04b1c0538960e38e8494b700cc52d45c388de170a70ac019054d37fe6fd86829a3304845b3c041029d1b4601b86d096ab02a412d40078abe001a5a9c6890e452406232842712012ce601480531dc92cbe28d85d2877724f41dd4b27860e2c460bb86a9073924f649e8e3e960316e44fa4af5803a0522534c28b04660a02531c51b129b18f4531475f87da1d72255c3ed14d110ce2af825c853f253421941af885a00c40d780f70189046e1d5875102360a7a254c4ab09521d7a577c55f0ad91d4625382528e9b0484154459d8abe12b628d863d0ad900f601e8df685bf016429683d4853f1d0433b400f8b321a8428683a7057e0e8408a85c50b8607dc0c8859d053e0a7426484ad06ba05543a687510dde1be435b82df001e3a9a33cc6790e2528562758a1495bf10a41e14add89ee0a9a565c1210b4e0aa255ec293075e072a54ec5231c7129be21683c294c7169c2ea4a619caa1c1222ec12308b9297609183e0876b0ed47124a5b85a6085252bc55d083d28fe03083dc82f3) (q (ReplayFast.packedGroup 6 0xa243dd49539c3a3ad2498c19b1d3e073405581ce903b0de41d28865103a0c74433481d8cca0a0c410857b103a38cc70f8ec4903b09341278ebd10851eae12b80ad815a3d223c0c1f91d2d1bae6cd8c748d9b1b4c251467b8cf63cf4430467b86120c3441545bf83fe24c22b5c55d084915162a5854d0a05015e02b8a26875b3ca40fa43ab842631146b682bb19250a6e2848f6c853313fc279856a852f13d427685508523179c17941c98522072414c809683930e441c7829705322ba40e48a3a85330a4454280b7069e2bca14bc291150a09841a78ab68523017c1d68acd048208fc11e8b05141e2b5c295805305ae089436686eb05220a5c14c829b022a1664532821716110a5e14b823d15ae0eb456682b3153a2c22148c29700be0904582852b075a2b3411e8ad705ae08fc5078053044a1b343758291153a2c241598e72852f017c1208b050a560eb4566823d15ae0b5c11f8a0f00a608943678781040a28ec5728aaf0f560a4433d83ab15f2093c75f8ab68523017c1208b050a560eb4566823d15ae0b5c11f8a0f00a608946fd87630d9a1da43c08291052e04545328217161217dc28385bf06b615123d5ca3b155e08fc572805f04822c1429583ad159a08f456b82d7141e014c11286cf040a0e441c986590f5619ec08a8a65042e2c2430885f712a50eb61d6823d15ad1e0611e805f15ae0eb456682d7047e0a4c5078ad703e20e4c1ca8a65031605cc40e43ad80be0e441c988cd00f60e143c08afd155e2c2453283ad022e11bc01682cb1dd208fc5074ee9840a014c0b98ee8899715f4265429d8a560b5c2a487631bf61b94112800d05391496103809b0cd5012e02585249f5f02a436a4f678a2623fa72dc46b15be396c7b3474f8a1e1d3c7b34fad8a2615b222cc11708de165c22c4fab83360732723c07902e9346665a81991c8634640e6463386ea391a2c2c3950b0a19720d1c53307b5067e0d1819e855b04dc15641bf837e18ca7d4c51b0ad53e9e26e88b89f3f0a243e246278a420f121d9c3b30a363e7a0cfc19f00410dc61828370897f069425f46258c4a189c2814fa58a1e119c31782cf1ecd32ae2868caa95eb004c57a4fa38eae13527d0c55b0aba12e27cfc55d0a0529ee0188f930d3a0efa1fcc3f914f53e7626f84db0146155c20d4f9b848a2b6204ac03b030a0252055c0ab0082033a7c9c4df09b63e4a655c46b078232ac7ccc4db09ba165c2294f9787b214b411b8aa29f2b006470843d189be13741e84f93813a10527c8c1b309a93e3e26d84dd022e11527c6c05507a53a661248b3a9b73009403e44ab8a56014c38684ab1bf63a626a2c0e31b71350e1c985e70cb9046605a811896df01ac5b74cf18bca1842672c063045d311662282d3057a319a5bdcd431a8a0fac5bd4bfd97ae0af45fe4b6d96da33946784b6f8a7e0f7a5b6cb7316da0f9c5b74c45988a0afc6604f8b8b560a922d4c5ad0b521972674c46719d133de2358cf69f1330bc61b8c23120230ca2d1c42d0ebd16862d185a10cb904ae100866702560e327c3c5230ba90e7e1008367073d34560718d149f0b192c2fe4e7b8bc617842814e67871a078438186a5198503fe1008e6701fd17ee0ab85db0cce0e3438186a50e8e1e147738edd08de17ea661c1fd1cf51aa63548aaa8b23192c2c84bb7976e0afc5e44caf998632ba041c1cb016e025a040c08300020202791c3db0456389e29d865c9c0314c42a845258a4a38026f0c46508e23782075c147028a0e5407581f5032e389a72bcf231cae07127c1ce4105010ca611983289f0308047bc4eb38af6326a743c201073d1bde2a1857b0dee3baa73fc2010cd23a1c1cf42738af609cc36e8c9b8cca326a6dcc57d1d6639fc13946358af219942a185910ede1dd43a386349737058c0c546299b4e36e41f68b9a827b00cc10a862902793dfe124824703151f7628a855109ee1f7231ac7390c693df62d2845a9ed713dc2a8497192e20d7c1a6891292e325c448e4f2f8a8617f2791cf6b1bad3b36140828a9d0715e47bc4e779cee04021cdc579073533ce06f8e828def3c2c2c846df83f20dbc05e8cf2809301247034329846a062a0e9c34d049e19a42bd81d304e2075c0ee8ecc83a71b7c70f86f70dfe0ca40e98e689cff1ce4371439b8cd239fc1cd45f988e611b461845639e1617e213fc56304fd1f960fe87e49df30c147974e8b8afa3a2a763c0290e1534fe2f88f22996b0ddc76344a989b612a214fc4df053d2fd66068c0507ce300a5f8c43d1df11d566708c1704c634fa388c4d30eaa1c425eacbed17e232d41328bd508d62f6a5f8c26704c22fc42358bf480e7144401b8072996711bc60e4ca593360d9445b4bc7978e09946524bed97da32ca7b5cde108da328a5f6c26104ce2fb266eccdd179931266248f6b189931262358477189103b677a881b003a38440764e2d9c5a2aaa13fc53904fd3dee29b843d0b113de67168e689eef2d141f68c029eeb059c2c14b4f88e20f0a5a5cb4b07ce2d3a6ecc3ed07d237620bcc1ff02f138b671686f0882f028c20b4cb3996609945e74bdd84ce09845ee4b4184c22d0265accbb196611ac65a4cdd99b610a466e4f7381da206a5d8c47108ca2ec25b2c26516c93dc628e85829edf21340c54f6d8a1a33f263acc7118f611ac63a4d9b9eda11dc2368d9a9edb) (ReplayFast.packedGroup 6 0xfb45a34fb99cf638aa7dbc51d0add122624483dc8df7142437d4fb585a630623ddc18103e918561658ce2819f3d340674105820a07d20dfc1910c2a06fa3dac7bb1f6a1edc09d87b49f6b04dc09c87bc8f771eec3ec81350f913ece0f681ca9f63189425c4f6f8caa12f252dc50f14b53db62d582a6896b12d473b4f6b867a09724fbc62509791a6e08b81b3005a27dc34d81429ed31e5473783b49eb72f2c66a81b318813d266ab811518ed3cf6059842495570e4c0b181f494cb29945558c4297e319740348bf09e57144479547658a0e0af43b24f2f87da1b42013c05507d605cc013807e9e5b34fc22f4c8f803a053a373c6e71e0514b6213852c991b323c7968c9d08e23232796c46508ce324a647cc8f19413ca631183750c7d0c562f383149e33146c1aac3550ad917367b585cc9e2b0c6c59f4f0d805e00b462045c58b2e17124a0c50d12813be627b85d292a300444a84941857e25024fbc95d0e7a27da77bc03502862eb41de4ee98a1e0af47b44ec58a1200d41e14d0187ce1b42654c21d0a223a4479542dd8cca0b7233dc67b1346211c185891898b701142eb81ca97c313ec277856e9537147454d41e78022079a5e3c3910c4614da3d4cbc71a022f841318ca88c8f316c13745c58a2200dc23585c484e309c432387a89d7f2f2c60782bd17ed3aee1698c629d730e8c1454eb78a92153c03f408383da020a034c0691ded1b7e26486de868706943158ee108be0d0a2d7c0bd0b5d3a6e48581ca8c87037c10080c11d36103407e86431d6e1a3a65fcd811afe11946bc4aab99c60afc65f45358c2e2aaa27cc0c7019221321c3c66306ce0e1a19ac4f90a6a14cc036802081a70cd41bf40a7814e034a713c6570c21312e09c830702ae312c1cc4ddf83fa01e46ef8c9a92133c6402c45378a6e389a278c4f11211151627885448c4b13c4312419f89e2067a485c4f1121539ee2788e7a81d713c40754eb589e23dba00dc4f1003515fe278857e8a5f13c4297408589e20212044c4f10111160627885808f3f13c43cf4e2b89e238aa3c7c4f10f1d37e62788df881ab13c406a484d89e22132010c4f10041140e27885029d4f150c7754bb7976e2f6a74bc031077939de0f6865c82df11940b742b786920ada2b4c06b0ad1235633288d494f710a453d4aa78a162a9a10fc50d043d0a6e288829a9ac7142c72a400f89b6003a104c03704110c9e1cb8326873b0c241ce4b5387d62d4a5aac5a51431064e0c98eba8f3b03043ce4aab831e13f21cfc663073d20961008aaa8e8b0bdc25146e984023a0a279c4ff09e615ba34acdbf19be0af46b1464b890e0ec2318c6610c6110d61318bfe879f0f3c39a8745086a192c78a433f86860cfc2b38b5480bb180432e405b904a043434a805d00b61ba2739c47308da36626d5c52b0a1615225cfcb9f172a0fac6d54b9f87d20f9c5cf4e638a1a0f026c2c3eb1b09364e1d58f5b16e92e461f38c048dc306143704b8d971a0f9c5c8495387d20fb46c946f18af6254c3784e5d8ca618fa6a4c3ed1a9104ae2dc830902552ff60158bfc9cb7361c6054db79b5211ac6db4e598ca218fa6e4cdd3184210ac6e448698322131c1b288688cdf19bc03f43718cca150c1b846e58cca1b925eec1ff15552f1e5ee8bc69c13307c618846b186d316e704859e8def199437b4c3d987a316c15e8c609a4f349c15e8d4e9c3b0d7472c4df58cc603fa6dac3cf1d15366e2148db498eb336469c8263181d1d466b98bff085235b212fc0bd04bd05be01b8511084e05bc3a842f18bce0bc2622c4ab0ebd2ff6786807e8a5b129c51540598a5a0162542c0c101f529965428a6496831dc464d4b3f86f20e92590cb4716822cfa2ddcbfd186d13f609d85bb037913c627884fd0add2c260778df4960b0a0c12d4afd8a1a396a2d6c5ad08b52be628d856e856f0adc1678a64856f0adc62682b9187d0ade15b82d1199112c632e84b1156d2bce21b881a95d318ec50a4313862634fa4adc42d08522c821d5cc450755212e2ac855b0cb9205e6238817027620ba41ec83d10960c0417e8920921317242e58502909720bc17d884a907b242441e830712b5171672e85c481d300d41df40e581d203942114ae58a1214ac37d4ad78b4a0eca424c35b10911b4628886d0959b157c753429d8b320acc14e42f78be20bda49ec3ed127a1d7a1d5c3ab19dd1c7e38f826e8ad314fc11986d3045d02d605a856904b52ade2d48460955f13dc2778550950b0af416782d318c9299653282bb059a3592532cc89056a31b251dcdbf08ee36a2507c20106ca02f473b48d58bb63cba35ac1550d6a3be2372c1f91d71162e182858a89d30c04716435589da13ec2ea4351860223521a5c35106960d54449421f88e229ba102c6e5040a166408a84e90cd6087c73948698186097a421c005029e05440ebc17f1cc50406232851114dd03ee07d81d70201164633287030e0a1e143b885910bf920761c581550d6d0d6e432828310420a243dd835b102a02f440e886703f20c741d287811d56210c34b83750eea1e1c434481d85121eec432835b102a199405e81f91d5e0a0c41046ef89d613dc2ea435b85062164410881d10d20a243dd8865018219841ad8e2f1d5e210c3b7876b03aa06641b986ef1c3e38cc1d2824d05f20c4418e833f10763cb4433481d903a))) (q (ReplayFast.packedGroup 6 0x2d864c589b30fe226ec4da812b124d240e5bf800312060c0c48b46d78d661b5a4cac17f1e9a3a124aac1211ddd1f0e3e18e3c90cf219c42483091059254e24a83dc914b2e2c4a98b8c8963120c25848459bde3d12078c01901e204922f1c5e31c61193e3278fdb108a0bf44aa48559b461fa23efc7df1eae21540014327991631c45b08c7a860b0c9c443880f060a22923efc7df13292e2e6c68d851715354e15f8d529ecb02bc0fa4c6385720b446314f2d83d601b2793c5a908b5233600c88cc9e133c2406180c10f913c2645b80bd0ff1397e5b78e5e9db7049415346398c723f3432e4d2784c6349a27cc4f309f13a9e2c38b0901de3e0a14fc579053d2f3e5e781f49cbf34fc1ed8eff0a760bd272dc8ff0b060a026ffc77f1bfe1b3c0608f089bab161c6ea4e318bca0ec26eac0ef0501233600b81a700c5171e79688cc8b83099465844e18b8e13842e046df8cc21b7a318c51b17c2174a1b5c36b0c6238c42c6434582520d12665cfbb199532be09282a8987b30f465782bb05a634a2496c92d124e245c467892f0de224a2624cc491ec916062c082809ad733ac6ea82bd1ad5330609d81391025299653282cf056a35b2532ccef0572330215bc2b714c9392e31b888c9b8b0aa47a08eee824b04947934c8d800a053a55ecabd191a11d46e24cbb8cb21842657ccaf1975339e15d82d31a1115b66c38e5b19ce109c60345618a36212c31b856c883f158420f4bcf896a3f9a5a5c129024a397c15241c5838a2d2c5e7485190a224ac09a88ac8acb3d042d045618ac21592715c66503fa3cfa492c36f06ca2492689c5cb1c5533d61c985e71095339e6c38c02993f344c68b842b17c52d2e0e28c9f08e6378a556c437155a287a446c393169513a644688a1102a2314274886e8237026c08d4bd391d6275c4cd896509d221625e7cdd708ea374a554c51b0b5f212c2b742ed85da16bc675842b179d16be213842917ad0bb65e98ce7085a33d2033c06705d914d60148aa8898b0d942d7435786ae14d21c3c4c5070d016e203805a89d307fc27445fb83fe17ea439c35f10e537463328ea6904700dc76d46ed8526208a27ec2191c95003e376800e855b07dc156436d86da13f235ac38b0d6913a62bd84e8964f07fc5934d1986ee346212fc36504bd0b3616682cf18f5331616782b919890f06335870d078137162348dc51ba13fa618589ae9eab0c24183886690ab0c1c42a4b7f96fe0bec7aa4fdb8c9e0bec18388369f633f6c0fa4dcd89e60222690c5a91f612af66908abd1b9a3232265c95711be26744c584cb13313f9e0938ab6820f041c0fa45e98bd219727f2c3831daa0df27f1c47708de369a1a3cee108be0d1a725c05f1c953d667ac81f4989707fc6254fe189e6073c0e8803b12153dbe0f68f6e96f3098c5bc4cb797ae099465b4bf384ce09845f9469b88d21a6a441c8a710ea0d9c4414ab5869e2ad27efc35910e934f61a68365112921ce1a6836510e530566008ccb04c634aa04bcd3d182a098c66f405780ae025a7eecc111832304c2e28bcc956b2a0c51c826315693f6e0cf8f3c9fa7007440d4fd1808a025a666cd2d1806098c6664e5f872207d2244c4eb1cbd01a6034848903e935162508cf11e4525d62068d448c5725d41c9862b06623f4a4bac39304b21eac2b38fd086970d2c1b2836f06b225d27a2c06d12152b3e12c825709ea3d124b0c96110aa20dc1818844914f0d7c1b4836b114d05ae2f2816a92c32b3c180830d12c13f660f8818a9faf144c6234fd58a2615ba58ace2303e917f633285fc909b144c2478a150c763802053c041014d040e2888f0e810b040c01c8085018e213236bc6d70f552c3658a842716191eee3dd8ed2988f212c2b6462b8ace311a1a3c62b068d3ef600b8fbc9fa707d47e8c2e50cb9311e199825896bb16a47084ae996ba2ba41ef4817988e205c4324fcf80d20ec27e6c5a10ba613ac2f94e1589d63ac256ece151bee004400a8add07bd385627584ef1c2a0f7a7e5ce4b19c93f2677a845a969717bc32e432f8ca20cbc1794b4999b232f415f8c408fdf2d245a583ed0fdd3f1e03483dc97a32f445e74b49983630841f58b489b8b11cc6464abd991a11dc69045ed83d62af22f4c5e90bda140a5e8cbd107ce2f626e1c3ed07d6370c6e384671b89122e251848b03e9191e2fb86469f8b11b423b8c32992b16a450c4c91977e2f142358bc09917322c23984751b1d322e6c584771b3d2d862388c7696bb14dc1ef4b5b96b632445b083e919292d6e5ad83ed07ce2d725adcb5b07d6322a2f7c5ef0bd6140a426c84d03e930a60cf84bc8acb159432e46038c061972612cc2908d630927e1cccd19ae0f9c6674fc18be619727dfc55f0a053ef600e816a9b5f00140e18dae9eef0cc405884329af718ec32e4d4d8c1219726a4c4870cb9305e24782550ab635325bfc95505fe26525a3cc17168e30425becb891af20fa46bd4b7b96f62dfc6a48b7c96ff0f9c1f48b7e8ae715cc30e85028f87030c06087c29b4702f444e4b9f82fe07d25cbcb9f172e368a19fcf7718190a762fb8507053902a6054833f04ad3ee62f386109a9b3ee42b64d478432017c2d582e91096140a29ecd471a9a109c6a744a18ca21842176c48b0a7a0bb40b584a10be536be0b581f4972f36bc1f68b969f77360c1698c6e968f) (q (ReplayFast.packedGroup 6 0x1b462af86f91d49164e077828a800f1274003400980da3ef42b540078012001c0a64009893a164c2b88009071e001c5098be1074a0c4414186e50da214742b7884b092617ca375c55f1d4a1acc76d86f88da3315c249845b157904a615382a5025239122c9c571142613cc2c9851f1bb9164e0048be10ae20adc1668311054e0a9400e81291c8a157c5824009800e2f842b883e50b26147c6fb8e03002a0024368872f106a0c843758c5708c11cbe1f280070b26380c00486d10ae22f8439740098b26147c2b78df7002a23fc0038be1001208f428f8df7002a23fc5f0857104620a2c3f38e5b1d5a0aa2004c83506420a9c44d8009113225c443985b91b4d1f9e11382ef03de396a2c9c3fb0b251f86113828a8b27001c5f0857107ca164c3688c570e5e20d419086eb0926116a3dbc8731fbe2432397cc570fc2000c068872f05f21edc22d823305ed1ede0688c9109261eda3f0cabd0c7e188409646d181a221ec3ec8945123a3c240fc866906ca1b6c3688c108e5f1b4c22d8c910e5e1baa3dbc87d017a1eda397c0030cf6030c690464390f6251449a891d128619a4434461581821ef22c9c0070ae20adc31f86210c46124c222812d157a25c46d28cdf1006131c461454788663b32036cdb31eca15aa003c49d00da001c0a7c0410142053a003c49d000d0a3e18b8b9a800f01b405083af016e2f842b88007196a0adc001828f167e0a0c1238233048a315c02283e508c2151c1ad89130fb2251446981fd1d1d151e14d8c4916be395c6298029042a14ac59c8e170d7e1b046fd8e0d0efe164c2a3428f80da0ebc00382b70ae232d40508be11f56118422283fb157a24fc4b8891d0fb224d43218942800f01b405083af17c215c415382a91d7a3b2c47f8efb000e09dc289808d04960b8476a406d893a0744149812f0ae218b45f083e509e6185459f8311050624c417c8463048e08cc1228cb51d4a073c31f84450926175c0368e4d031a36cc309829b00460a3c1878911126a234449d87d50d6b2f544a5430f85da0854361876905ba0c3c1338e30861f30ac7ee42dd97e6025a147c2b50e5e0b7414787f70fce1ffc3fd87e10af21994736428f81ba0a3c3328e2f0ed6387c719824f12fa21044bf85b9061d0a3e4e889691302217c26f828f03fa1ad216ec8ed11ae23a446d88ef09b615e41a982dc8e5f1cbc4c188f113c6252c40042b597f20ad4176472f86a62f544c4461583a20a4c5f0857105160e54397821b1bde33140e78e5d1cb2124c2eb884b191e36cc12e82810466089c6f38835000615b4676893485a3089c69f42cd859a0b0616082d10c2a310a168c2c505863132166cccb059a33641688c40974f037435a42c1858e0b041648c88974b2e945d34b8b9716226a6dfc2371a7d36c60238f029b4f209c63d4da593ae276442c899b116e274c33281571621348643a830d101533b649b882b0bf6246266fcc8519be0b4c6df4ceb89ee3dbc6904bcf9c46072a4a4c7f913ae376c4cd487d90fa202c2fd88748ea311d44a443bb802a3c6a14dcceb053633bc2838cec86ff12142418bce859f14241dd42a387220a8a15ac2cf056a1d42069c37f0722034a6b0ceed1f8d34ee2248f169a2311c465440d383ea034c32e4cfd9b5a36c41f48ba08f6f1edc3ec4ce197f610ac6b44cc78c6e3802187c1fd061d0ae66638ce1057233f24e1c4c1115226cc26189b6898313044e184c71159130626084cd1161279e499893b0faa1ba448c47db8fb636b24d5c093142a146c1d98f390885174e2b285d2929311c463e482f991211cc6d644af895e1862401c9e7100626ac37489ee903702bc40d45fd8bfa24844178179129117f62a1858d1e1617f219dc2e105c60cec73b81f486970e3c1c8834a823700946888d3b1aba36946d38053023533767488a6e97f333745fc8cdb08521f6c15e8d609bc3378432e4cf990963dec32e4c2b99f2109c6158fa5185d2f665ec8ca9184130764dc898b11523a244714bbf983e2efc2348c1c94af3dcc52b4d9b88b638447e98ef48fb7366c60c47b78f6e1f442fd87da991f004c6474de189fa1622523ca4708d6294a372c00310f61f6446989450dca24d26eec0d50c7d336e66d8d5d057a36b219dc1f5067632ba461c8c511421f2437488c29baf12047934dd390f624d426389429b9f18842d64dbd8b222f7267ccc1118463e9460e4ceb8536143c2858dd699d333ac67c8ce89b6f24744a2839b127d36a61518f8b054a04942208f408b5316a47244b9d973a36a41f68dbc99ef378467b4ce999d233ba67bcdcf08ce375a675ccfb19ee33aa5d8cde31ba611ac6ee4ba99b6e36fa5d2cbb1174a119c5d44e31885610b46d24ddb8dd2272a51dca3b190930d66e98c350852376a662c1d11c861d3234accc50d2933e6238846519f1376605f80fa99032ef42148c809b8f116c7a08f26998b331467d82b51ae936ce2ae8f3c96972d2c1534da3945a37526c6c55d08763ec25d5c21704952e365d58dd91b8e0fac6eb496d9b1a2e3418482fb12d932ce5cc83ed1b6501b66f981cf1bde242c1f8806c992332cc6484d8d971a256417f89ae99673f146598c229b0b262c4dd8309124d34f669e8f5f113d211642281ce971b000c48e8303120d2e2e5c582cb056631925c5cc89056235925bfc03500562d622f7c5ef1cf9) (ReplayFast.packedGroup 6 0xea402a807d0d061a146fd86c10c3208841318525194e045461d42a18036000c2fe814483af19a459340c981920bdc1ed8eff0cda35820a2c01b122e20a4497892903fe3a0a064c2e1024a37141508b14811f006c25140898896166a042c485143100861b1885302ba20da00fc7670a91006e00d801f030e0a4c047805f04321fdc010824a803f021400d8fb3003d021600d80b7075e3f4200dc01f028a0324044801b003e051406380c909e6021475a401b848e006a0a2c01b09f205140a3c60b0fb9051600d81450a9a152c0eb831f0ae105160eb84f9069a006c084808f003e13cc0a2814710e637cc00b8335091d075e00f810903ae0d32373c2c91a2113e6202801a869b006c047801f048e1b9a00dc08f0035060e4c78979069a0a1a044c14509f1006e087844b030601243ae818302fe061c00f8145028e112c142876101122e7c76a88430336242c3d5844900362dbc69d8e150495006e00f8ed505121d841428845003608c447886791259060e00f81830dcf39440e54183803e07442258e790212060c18d8fe5047a08cc00f844b092e1124373863b1e451b9e27989e289f313e46e686e68d9f14dc1d84287938a0a1c4c7466d89ee388c76f45b9937616e44d9452180a62e22212cc35185a37221e4c4430166109473b439b9aba2e0c1f48d5e803f023c00f433d957a0adc321401f821e007a181c96513b20c0c4cd4287873626f20a0c1410cd9069e29083c88043127c0d0401f8d9e042401084970892127424f801f069e23fc73c857117c2146c19b8287114e00145cf80b11eee069c19e863e914f0cdc22d8b9b157a229c4b6856c850f0a1c7948ea4914f26cc4e589d713a618d44ec48839b1639cc63b48038a3e23fa3ffcbe3053a2fea367c49d093e0684367875d893e18c2367c49f093a008424b8285142634ec3ae82930ae211245f08497050a1d747248a570512092c24b857117c20cdc5098e790cf21b3c31f80970c46130469e8c1c8d9f39e414d8497066e11240b680f30f6e17cc174892d0d9e0bb42b684c105920abc6ba46cf936622a44db84c30d9d1ede10c805f109609f23aeca1317c22e6c7288fd90be63394425824b0c53147c2b744b78af23a02212c4b7084909f631d8d7b04fa37822d6c4eb1df10e0e31e8f18866f188477a431f89e637720d0ca13091d039e0738b96833b2e745a38629033a2e645d08afd17290676314819d07da32cc57e8dc0833b36b4233811a81cf2dec13287ee809b02c419b89d5195d0086010823d030e042454d831f06360c5c24b857117c22d2c5978c570c7e0adc2d68abd0c85008618d837b02120e443d3819d03420e0c311823d030e060c54d804d0466127422484971e46039c27980208e43229c44146e986be0da444e46cf93021d746b546c98da22bba25ec439097919e65b68b7b04c61fba2e2c8a516da0b245c645bb8a1a19e22b0c6510ac116463ff87b68a7b367463c81b31819143e2a18590898f147425cc57114263772210c51d11fd10360d984d887ab12cc21043ab848a028216fcd9b14ad08865db8bb914b62f9a050c0a10c1a18c4050c49b093a2ab40038445044215c431d834907e20a2c136823d048e08cc1f2832105aa124c5f08d9b14ae12e40508ce9157a2e94647814d029e086c219874d05be27441d58d67184a2dac13185b91a950eae674829b075635ac67b83d512121b2462587eb1c56268a1eacbe304c6340a1d5cf0516d61c342dc8dfb1f1201641318d0485bf33a416f8d6b19c20af45b2853c85bf33a42dd8471085a3e22050ca570c7612e45f083491006252416f80d10142053c1bb82a913f22dd43be83ab00aa14a43c1870d0e3237ec1ea877f081a32b46738c5485bf200c52b8be105da131c647814d043610cc3a685bb16be0b7c6b389e7084e0af46b742df94021b3c6fd87210e2a1afc16f8823081a35a46e5850f174516ee69385ba898f0bb440184f313c6230c78484c71f120b4c5e14221893a15c4003863b06922ab4145826d047a091c14d823306420b54374862d07ca2f8449284931b3633a455e8ba514ae053c01482150d7e37ec1108b5f1a2e348c2e28d1e8dd325143ec891d0dd2111449f4b6b9e0a1c3c7068b6b19ee11946d583251a352dae5d88dab064a3472532ca6519b52d96611826319dd0886029822093cf14f41318c37084e30ba492c44513cd220e492888285470a8c7b64b5f993e109c2168be4960b0104067414983860522556c3a3000d278e0268efd03963cb474d49d190ae217c42386e90f71260e2348d8893032dc45d982bd1709108e64784228b0b13c473d858492ff13f4117496999ee2ec24a5c14d15790b7647882dd1bce0e442d54931906a15b21aec35d12fd24366408c7c91e33b3c166453587ea2ab2287c50f0a6917ee18685fa91df083c7df400f806a003a102c2bf040923b665d8d44837f13240df48e98422351a373c0410dcd173628a85cc91b7099469a48999132306244dcdef191a074244ccd4104c6338a16ec2cd08c6379a04bc2dd196e025a0dac72f036e06d45dd4893978630dc2378c3090fb303c6c182651a7121ee5b28b6a90e7242c0e747ff86d221cc1a988928fef101c7b147e7846637541454345854e0d14152472f98de36040d98c008df337b46c745c1982a099c2e046e584ce2fb4130842717dd))))) (q (q (q (ReplayFast.packedGroup 6 0x193c5ad8b8d059624744a1893f0de2234a041cbe10086001403283af03963ddc28f85ed06f2082c14582310b01019654d804306f2008c032844b080e124c24d80a117c2284c14587f7044e17cc3db4065800a2a6c04180430c76019428985310b060952032ca9b00860014041863b00460194791848719f20a142264065800a2a6c021863d0c760de41bb802300423a7c5f0844d00ca12546cd8abd021e113400d8be10692072c77e8f771c46023c17c80ab0522193a055c1110cf1023e6db8d93050d0196226801b0692023c08781cb032a118455e849112da0c840e98286808700140e8810f0046113424d8631000d008e0028065039a06540cc819703da07ac22281d11d2a393c22484f300423a7c3168be11426192c0f38335019e1b542218ab70972008c02183b1157a144c24a8497195e0adc3ec8945125620b400180790a862dcc5da874f175d01962228449004200141bb83790c7601940f68f770516029e5848dd50b0e35245164065888a11240e58c5b159a0ebc041828b16122fc42438da280c71f644698943128a064c4894021800a15746f881cb18b62a8470d883f08762f841d7808301110016010855d1be20194055821b039e0de431d8e4105b60a2c5f080a7088a10ec21c8dd5173e00140fa865d00c605ac24540a79036295c044c08503e90196010855d00361124211402180ca061c044844b0042029c1bc81c306420e4c0848f58814f192c087844b030e086c14481cf06423bc411987448043022403281870c1a3aa4010863f0caa029c7f0814480430224224844b092a01940c38ea907ba3a7c52e8d19191e183c30682f90526175c097834906f2071c2198319048a051433c81c9050e00844ad8a46811301940c382db011207a40f78105092a3aa418c83ac820b02240f48065030e041417b82db030e0de419082e505163c846bd4105829e073a075c84f0676262a044c06501121834318408980ca061c75487a5191e053c04485d705260b6c74f80eb0ca6187c30e895504ba393430f86530c2618ec7ea889b0046073c0c68def05ee18b45348a13089a110c1d88283012e0b8c0d485690f5204140838a65023614ac1f686fb13661fc447186b512ed046e14d82b912d20852083c11b124d041614d82b502360c3a075c2db0c7e0de40e182f703ea164c226408987222c1410d406580ca0614082810705262cfc0bf801b09e60a2c0758229049501960828b3f0526019422584930c623aa400381c305161fdc11382db04f60eb2032c1050c62022403281c70c7e19540534089820a18c459f82930692192c31f86550c4625546f480890bae128c05386d3126102260018919105624ec493854307c501965f0821b0e9a0414366821b14262f840828107167e0a4c2eb8e9f025e20d42b680651d52323c3188e4d0b3610cc0e1863b18ea02240e985b9124d0226243808905b62fc2032c835142604740e983b107b628b400b8065089210f42a341d3914a08d408885cd0899041e20281a0820b2cfc14985d71d3e04bc24f849509363aa46478d19086604141a481c7020e144c7ea860501c22f842c18cf510961d3408e839503e60724221824905e20f7c0e984ca85e32c344ad83e913f9041e14981050c7618f40e181c70692127c68c8c8f08663aa424d8495167e175c09786111976179c1d686cf03de041c33c811d8c9e15b40104105893e047408281ed039e043c0a7410590963f54082411d8c023962082caa90c21029e0538b67029e047408241d38cb624e4415891112760ea430d81d305e2089c468465b860e0bec420885f10ba20e430d81d305e2089c40f464b8cae196c5548e5c83af397c2484021924e26e4010884f03ae262a26cc4490b25041e7808407030a041c1dd4215842613643ac87570d8e1c4c10a8f2b14c918e676885f28c57302c61b82c917ad181e0fc80bd0d5d17f61318d368bb3195431f45cd9d4e0a2a2d7c24b028a3ae22cdcd7d1afe36044808d788acf086402f820d1a2505ae6a1816a8a9b143c412454982ae330a27cc6390ba1121606e857b1bbd0f8e1868dbc81ff07f403c8667061a399c07f419d8aba2be208dc0970ae218b40ce811b0dca0bb21efca351502098c55943a986020c1c48243638fea02f4459434d8c1610142e6433583ce146c2268a131552160c325844285ef0fec1d5411b85c6025c0ce8bd502350b8e590887b04ce2de208dc11b07da32a45ec875504ca32e208dcbed02362d1a110c9510441060e5d28dc312d1051611e80c905ee0d3419a810f05c60a1418c828905f215c45f08a1308c61bac2eb8cb518ae1124225849507b6371c0a28bd512e105165cb814503061a54532847111310d362a686070b5d0cee0eb89b8866b032417b831905c6006c24a8ea9021236ba171c2e301910bde5f0801b0892112c1428f75051208cc084832106761d12171c01b02990b862b3825a85432ef47da8bcc8193091c064422187be124c1f140e7884e32a2064c23d08961124064857117c2284c62b82851eea043c14482330212088419d82b705ee1b4449683db1cf2039a110c57118ae284c5f0801b0dd62d2c19082b7092a24b41ed8e790cf10326224844b047a0be400d80f3069215c431d8285021e3794144823302123dd46a68d7b0642176417185f105aa032431582a10efa27e45ba8ef3187a) (ReplayFast.packedGroup 6 0x1964245425b89622d7211cc299135508a632c8fcc844b146c725421d967a2d0c15f8b508437101424741b5912606c60d8805108d230ca0d8c46708ea2f02009c285002615c20a5cdeb0a0608b415340138222004a064c1b50e5e302c0d88c76802703240098ea50c46157c12d8017069e112c31f8f470296200c2d740c98abe096c05886b3069e004c7b3821b1f72112c06481f48437004c1a78144842b157c1a786d68027167428d855f041e004c7d6834f0c6e14c428185a7050a1b42009c2850b3a146c57780131d861b22009c20f0a36157c31b858509e213f408886c904b6004c00e8df71ea20c6412541f389263f020f4c38f03e615c45f083a50622249c0f482830dd507a60f981e906d20d4c4548ebd12ed07ce14485710fe20de41ba88a912ee0a0c4718781137107a603f8be10ae20a2400287c317d60e9414188e3062204a4127834112ed079e55a809f04ca29f20e9c5590b11042e2fe8cd68207109c76240eb81d619a433189e481d7268433089a481ab035412a4067886e287a028c05100ce0ebc5e2406780a2086c0e98a9b1926014411f8b630ebe07cc1188c5880a33134085810f178a2a6c649811116c6079c65183ed00ce074c00d80f3020601cc144805104ce03aa0e9ca9b03a5079e0338a790297144c2798a130b06305a033c40502162f842b88447021e2f140888b630212313453c8ca303ce098c1338c6119123ddc47b827f1af607d400e8066821707a4626810b0a260872085cc4d02162d8c65181e70ae2052c1318267043a318464484ed06ea1dca0a5c10b16c631340f3828b04ea098c63040238ae2113401187c2821701fc5e2810b192e052c54d8c930ae21134509843719320fe46508c9d130a2402085ca9b1926092465183e7189a32842168f050e1a1c5c3878dfb0d8e38341228c7b021609246518a9b19260c9417f80590429087613188ff18c1086e1208ca2842b08d462c414b8296100c649414b846a0edc11f8091029507ce255823d18f5079e1098c590a8201bc0f3807f178a099c1318c8918c2157c7db8c9307da37fc613826d01e602920f4c07f1789079e03f8bc504c6318421081d3994210b464941cd924e0c1c42741c78da623a469f40858b4a02120e1c1c30df2367a0e1c1c31b3211ac6c541c39bda119c6c441c18ca2195c0824143845a17ba01ac473006a050c5d683c2833f146c66341938a2628540c985508333129409641978c6e0ecc28d88ef014d065613a824a832718147eb41899c06092a0a4c39507220b6c2248ace823f047c0a4417d8a42342a0b4c19f08c1053e2ae8fb6827b1744160411d8b2e170a089c5450941033628d805d0ab615ca038c00d00e204f2040cd6302e61c9404040cb87e22dba052c28b0746092a013ca9b004e01fc5ff40279ada009c694814f04c63322013c0270d8a1c547b38d771aea053c6648511085a29bc2d18f0508e62e1c1f3811d00c235c2013c0271aee053c664807f17fe144c13188ff1a5101fe1288039800a15c2013c027029e33242a081131ada08740b48bff031200e45c3807f1aca0294125407f821e053c664826100fe34a2052c10f0746064c6ba84271ae608e403f87e68073043c1228039029e33245698d5b1bce358c0658c6d019a3894052817c8313043c0a78cc907ca0f9c1f68d71170e01847b0811d031206520b4c1131ada053c664816907ce0fb46b88b8700c2091408e81959ac6356a0b4c1131ada053c66482671aca35d42168169043a00dc0138d090a56142c1df870d0e1e37ec7068e3f03262e1c1228d5b1ac60bfc6368225009e1e920c9c14f199200dc28583bf0e1e383438b86890e1a37ec0138d090a56014c62286191ab60b541d18eb682d3009c684814f199203cc0888b8707da309a0a5c3ab0fed044e0a78cc9008a2ffc13184211a5102a601d8185029501fe56680d1196a15c2035c05507d236e2013c027046e35da013c02704ea34a40a78cc9086a009c14282331ab608d45c382751a52053c664806b18da09840c98d6480d7053c6648173058e044c03f402782d201ac63682371aee053c6648233004e356a035c06b17fe053c66482631a5223dc6478ad300d62ffc054814f1992099c6b282631a52157c47b819500360a2a0cac33306620dcc57a86d702c63f2a054c14f1992098c7528d2880d709440a7806b015208cc6f340a98352053c664806b1aca06540e080a904c234a20cac235170e08dc6bb8c6d00fe05cc1198d5a80ff053c66480330a163b1c09e86c5001a1a1c03f83e507da3a546b6406b80d6064e0e3825080d708cc6ad8235170e08dc6bb814f199231b4013cd630d8a1a1c013806b1ae105ae00d899480d714fc035856907e20ec20b4c235170d053e0a783af17fd053e1208d77047e2e1c118823d1ab6380c6b68d09188a10b46ba411d98da046e08887a4820f02cc3dd41058cba017448a8df881ff318c4af8c7a819f219c0678f551fd1033e001830d123903260b48163094502ae47d89d913d625d44f840a1979e0742047c859136627643fc80ff1335020e3f588df13462684242884680cb0fec313404389ba136c4ee402184520a2a002c00500423a7c011804306ee0de431e8a9b00ca0ebc440851f0dda37dc77e8011002a020c00d844b050a03245f08ae91b8a090411882ef08c22af45e9856d107a)) (q (ReplayFast.packedGroup 6 0x7c5544351803e35ea1a7c01f0bd101a600f80688697007c7e74341803e213219dc01f0c050cd600f853680bb007c02e4333803e212a198c01f156d01d600f8074864b007c3d34323803e3d72190c01f1ddd0c3e00f8e0085e3007c2d042ef803e3bb2172c01f1e050b8e00f853085c3007c2d54127803e049a16dc01f0f3d0b5e00f8e2884ab007c12a42ad803e19720fac01f03e90a7600f8c948113007c0444249916625ec4e487f50f02239a02cc47300b1090e15782c718d6319c1f38c68842b07e409a80791dae181a0fdc2c900a103c600f8dc5003a03c20f8c7d3125e21dc4878781119d07b60fc841083cf15e471b83cf0e6e1dac3a386410b1d073e0fe8e9c839304a41a0419783fe0d420a5c2890622052c4828005032e222a0a5c0050636052c4158813032f0da418d814d016e05120a5c31b063a065c0018005029622fa0cbc19712760c6c002814b03cd065e0e781970391079e0e788bd032e21e20e7c1fd03ee00143e241c98bba05543ea8371124e199418e82f9000a21e449a82ad0b662ab20cbc5dd02aa199479b8005063622dc0a5c14d06d204d40a2c3a3002d04f60fc81fb108e006c3f540b7835202dc42c8cc1105502de09a81371269024600f848116a9023600980d080e7007c28985ff0a96212c2788c4680b311c4028403f803e305a00bc07300fe016400b8b59007e31f45de842d190901ce00b840716b1016600f801716b208fc621807f177a00bc02c8c8709e60244039803f18fa04442268be1142615c401183a50c5a0f9c1458c7f032e0fe402882cd19062af43a74073802e2d6411f8c43012231bc03f8bbd07ca02341318c5f078e31f403982c10a3623fa048c017048a2d6200bc01700fe2ef200bc059190e024463e80171886147c05b8e0f121a08f41188c6f188a3142048c0171c06310a00bca9b00b2321c63e83ed0a16084c03784f3190a10b4039801704c6309c7878c5f18a201542af827518fe08cc7bd8aa5059a08947d440598a2e144c7078249046e090403f8c7d121a2d646288c4300b20f941f48c7f0a66123c305860f00a20b3465484711909016600f8c430a222d640298f0500e62ff43868dfb048e31bc16682fd0c16016409e8c7f07ee067a00bc3b716b2005c6288c4518de02440a2401796b2310c78287170d8e3b1c27981c9177a098c62f88f704ea157c00b801d04663a9463782cd055e146c0a58c64839303cc0a4c571000a03420a2cb590ebe1c5c5bf870f1c1a1a243868dfb07da1424029852b0c320b540f48eb6812331f41f283ab01e602445ac83f118fe01540a28f0f0a12144464382431885051600f83ab012205240ce8144829305241d541a3803e05120a4c10f12190496374891706ca21da043c087031504760fe86a91985039e2978e26814b007c092409f8bee014203dc6c30ed2047202fc5bf1dcd007e00f8e7907f6007a02bc18500bd007e04f807b00ae007c0d181f1072a0914502821504c6282204fc07b003e2a7c12289fc80f7015c17081ec80bf3aa43d24057803e068c0738393071e08fc11e8a0b05b6006c02b88350d7a2a7465d401f83461bb400f405787260e3c10b8cbb1069007e0e4802b01ce017c1c9838f143a007c03d8057013e2a7c5278a53145e0fb415e829d16721c242a78a34803f039c02f81c900de08641c9838f02920294079801b003e17d4190824a814b039c0d1806f00be08641ca80a482932a5458d805f039e309c13183e507d22b040a48b18839f10b459841a3839e0d3c0d180e7039e079c02f8053039201ec02b809f153e293c5298a2f07da2c6c3b241e7869e079c16b8a0b05c3044416d42d7869e073c1228a0d140a098450441e79636079a167c4070775079e0e780e70346079a0f6c0e70e35079e17c8393071e015c65d883500361f3a0d1c0b70346079a0e7c34f047e073c5068a0904ca103a0e7c23d069e073c5598ad504ca2a7c51a41cf8392039c1a7823d05b603cc00d81cf07260e3c0f683ed089625820f6caf11582099454f8a4e839f017c2fa8cbb042e0e1400f81cf15c1007e029802b0a1214ac1f6801e839f017c1c8839315e22b0453a8ad102e60b5c191883280af2a7c02b40e784820b8c167824715020b840738a9f080a2abc541805f03e20e440f68393072a0e3c0e78a93036e0c1400d8f7f12e629fc16b8889111e22143df886b11220c8c71986dd1d650b8e16780e715062a7c0f6860b039e17641a542e1859e090404f42cf81ce2a7c02f839107260e3c10982cf00ae294c51c807b145e0af4123868114690b3e0738a9f0347084c1338ab481cf2a7c0e481f1072a092416d824101e6039c5138a050a2608547078a7d15262a3417681a315922a5a0d1c55700be014c286821f1e1e1c341f283e912ba2a244fd8417151e10c424081a281cf092454f82db01e6090412381c903e20e5428982151c1e0b3c02b8a53146a292c52184710592039a167c05f04c6256c5048ab3157e309c1f283e9157614cc247860b0dce2b0a15cc3a700aa0fa41e0407d8ebe1c5c344870d1bf60fb429580530efe18641678ee3174e01f2153c3ed15c9050608b814085373f8c6dd42998b76398a114c6570451040e239810282d72a7c0b5405b953e016a148c2e10f2d019e1fa8066850f02cc1ea427f80263bea13dc55f0795003e23b800e84bb) (q (ReplayFast.packedGroup 6 0x257439e8757082a104c7cc84d30016138c524862d07b201a452040d5884e3cac1498a28815f00ec370408d804600a403f8a451cf22bec02d8a6d011a2c8a04ac5130ae2284c2c180d4811b136c10f842d08e21c3438987190e7a1d5c7cc84d5163e06a40468b0f084602a450b408d805e11c410f870d0e7a3e6458f862d00d3024c16c405b9cf2008c03f802909b6016c0348afb08ee2c8c10f842d012901a6014807f004639e402d808d0a0e01a4057808d0a0e016c03481010e56040e7c9842b1605040602d808d0a0e01a43ab8b030167136c2158f9080b7023451e8a4500b61c4c0818a4c80b71d5c23b85710c5a016c526408d811a0394528408d816602340728b24812b025438940e58a263f5450985830ab60952059c477015f11d4581408d811a1434040408d813a0234583409583663e8a046c51309be136c2b88fd50b0618b42a9855b052e106c2fa82d70e562b643b482cb09c101a623b80808047157403f80291faa383c28e85710c5a008c5288b07166600be26d821f085a11c43884023805201fc707851f0a3a0a5427784dd00d228f45438af7011a2bfc0118a110222041c226856b087612cc0444023805e0fac5a980f30045023601784db09ba165c0468f990e3e1d0c50886c7154e3e6a046c467160501a6046806908e211ac595406980d2290404a8a2880d300c40348a8b16263e643a0871302022c5a046c08d148229345148471012b00dc034408d8ae218b426d8031011a01a458b821f085a1c42046c55d08e2010458b8e4d07ce12cc01180e5011102062148f930d3a2b7a034c3e71cc6018637983d080b7136c21384d2808311c423b8a72805300a403f8a548053018426f80290082016c594806900b22c7451083e91362112401140718a3e383a030c061161501a60308b0b085a2cda030c0291cf1016e014805b1cf22c2a02dc041144210a47c9895d0e1a1d7c59d8513048223fc54c8263158901060348a550052010402d8b2907fe2c2c11f8a990a22018426f84db013a10a420a872d02220914363809515ce39540284069821a052202dc041005201665798045886e02bc05980688083110c74c8b1d07fe2c2c1f383d10e321c34782882307fe2c2c59b842d00b2016c52a40298052101c510402980520fc458e402980822cec2238a990052142c1f2864d03b2079432284dd07a22d4c391871901e61a243638763166a3b1c2cf8adb0bea0c2c3ce8e2d000e2b9c1d1836c808301047098b28808301145858041167610241f9851314422c74211871d0e5223fc7ce8ac480830ff452a83e5008228841fa8faf163a2b141e88e0b1f3901060228b0b088e2a641f28041158a3e744ae870d1e0a109c59b4041888e2a640228b0b0a220ff452a83e50026023413f83ab035201045738051058e2bb40388080808b0ff40228a5487fb111c54c83e509ba00bc2458b0b07fe0fbc1fe8a21163a2cec1e88b530e3a1ca40608f928917144453d4447888a147c70783af14aa2ca411f8a2109be0a4c11e8b37093a0144573842b02e6215a221c23f1531108e26f84dd00aa0fa41e94107815e041a1b6c4dd133a0db424b884686db137c4cc8445131607640f181e50c8a0db44d28005113e266c09b837308921faa1b9c079039e3a4c0ba436d8c92077c0ec8039113e266c1b6891886470c8c1db84410899085624e849f003626cc4cd89d913ae15343fc417b86e620840bd82150846238210ac21506e620840bd88d305f215c459f886f026a053420887cd06d2005c1ba88dd031e181c03c844282f708540bd8443893623920bdc44711fa001443788d3088610443e680df06e605ec4104447888610443e680df06e620840fe88eb11f215e4330879c888723cc4758373104210443e68215088a239403c849511ea152421ac6a70aea2a121b9c49f042b23e41b58821042a0dcc22288f286e710443e681fd11f6199406f85790f3a23aa1b5c49d042b23e4472843511c223ec2a18447074a0dac22188f508221f3443783a50692234c2c6876f0d4a085424b835a86d7234c1b9837911ba23f42ef861706d5111e20887cd06220c6c46c83711041110e47d85db0a8619941d2844306ea23f42c685df0ac5110e43784110f9a02f41a481f911a6150c33288dd031e23ac2c6876f0eea1db43c286b10db23bac0dc82d31c4110d620887cd11ca23ec2a6830911a510461428410886710cc41d82fb105910ce1838301120d10462198411003620840ff88f91d061124479443388220d7c469438f855a18841c74423860e234a210c3671ef1107e4a28b0113e51046144828511c10a8e44682a2855f0abc1648026881f334466984a719a90af65a482bd00a20aec01342bd857a3aea1fccc7505a60fde62e8263177507ce3ec8945123a33cc49f401f803e07ca042c01f0109070600f81c08327007c0c940d5803e03520cfc01f033d041e00f8106815b007c05643e3803e13e2082c01f0209033600f80cc814f007c05343df803e1b3a1eac01f0ba509f600f827c809b007c02643cf803e36c2036c01f00d9002600f80088797007c375437f803e0dfa1e3c01f0b510f0e00f8dd68783007c6c643bf803e36a212dc01f04b50eee00f8954876f007c79343ad803e2d721d4c01f11990e5600f8c468727007c2b04391803e28621c7c01f083d0e1600f856486a7) (ReplayFast.packedGroup 6 0x14345a7401d80fa0c8400e8091014902be21e822a814f029c22640a98fee1132048c27704ad023621e83da80fb09e47a14001800201f2040c0011d4101ce000817680d3000440e4065800219fa030c0010d6d015e31183ba808b128431f403f9426144c01f402b8ea220ba006c4c503ba097a000c07f0001002e1f8805880030184022802b001a002c018800109b6015c5918a6d036611cc26a87570e263b141de8b2507ca051a02bc045001a002c01880011f261cac4ae87570e1a015c1de83e5028e002c00680810a1200ac59980b314ed015e00680451f262574386802b0016000402b8a7308ca29c40348a770a121d7c53d8a0307ca0f9c0328a6a80d301040004057808a002c00084db08e611b4595806916660d3402b80051efa125c79d88ba80d3011400580010a121d7c0748a1b07ca0f9c58b8065890228fc21f809080af14541a684050c1618841874043892e3922015c02b008600e4030800100ae125c3988985025e00042d9864903be076432284dd0e62274c7d389df097e0d740de405780c20112015c0430072006c00684970055010e030800109be136c26e8043088a01144e68057139d011600580450019010e030800b001a010c022c429085a2c8a021c04309be26c422484db136e13744da8061001a000402287c280870184097800109be137402180650892015c4e64065825e010c030800109ba019402b885a80cb04bc02181d903c607941b984dd0ff601840008057829a011674f84950ba1010e26f84db03b2078c0f289cf10ba11241b987fc805300e43c9400b8016000401483e50c4d00be25684ff00e60a5a005c02907ca00340008b0300862c1c28a82371546011457d842b005e1cac39387570cfa002c57b85330aa217fc02b83331f59011600083e509e614542ae804511961e3c31b82e280872c0c01483e5001a000428d804314220fac57b805915f610ac7c9872b0eae0d5402bc00109b618b431e84d7036e2baa021c0011e3218f4575851b047e23fc5f6402b89b613744648043017e2022014c00d005200ac02b803914ce137c222844b00d222d44e5813b00c901a626f80c301821f1a02bc0290056299c006800109be136c26e8069160606cc45588b10f4622a4224842b15f6107428d88cb0c42015a034c06900562c0c014800d09be136c0e5819b137e10dc4db842b15f501a6014800109be136c00281cb03d6066c11c89be805f10ac7c94029801a0004014802f042e2a1c000826704c62bac2ce8ab880cb137c22587d7018224ca017c3ef034d00a60008029079a2bda014c001005e01a428a802900ca2bec465863709e60b8c56b83b314ae10e41784029801600a406a4069805e2c1c1e880010a3601947078afa80cb1c74394810280af11340028439069e22ba017c3cd00010036000802f144a00341e68a3c8047044402b400d805e2894000851b001a008c31b8a4d08ca292439884830b060ab2011cf1900010036000851b005e289400687310b4a120c03286370046293415684f3084e15fc522881b050e0222032c02f144a00043988495140d008e006802f144a000439884811482136c3168005149a02a426989ff00461d4a006c0010a3600bc51284df09b61374524806900ca1c3438c895d0e7a114c129845509ce13942ca8a31001a104c1088acb07b229141d985d50c460cd452040698002146c0348a45011a18dc52b84f308720412046c78b000101a62138a4c80cb00040178a251e56085c5144061833a0002022c55d033e3eb2017c001005e2944020c405028d00be5268041148200ac51e8473005d0106526800107e201042348473149228f42d284810f423a8a020c04513fe0fc452680010082189c51e404187da0102022ca4d000213740b88a3d08e60114762870d0e7a3e3c524848113a501160008171147a0fc42138a45008a14d2020c4df136626f42138437148900be1f380611cc100ae03280008053137c26e8f8c80471c64211400b89be13747924001805201fc00583e50082008c286802f000200c453d8cab163e1574709856f165a147c54883f1162614a41e88719041100061f284df09ba29242358cab1f320004015873f13fe19f41fa83d3148100be014807f00160104011802f0a1a137422583ab146e10141f8840714a2290432389fe80b7016c249833708b500be005802f17c2111402dc81b09260e42017c0290082008c286800b07ca29ec2b8862d005e2c8a020c3fb0015008e005802909ba10141f88407160e2bdc50885070c8e2b640d182f6801739e400580290046023403f8a3d00b6299c581842b1f261cac39387410eae19f4057804115fe119c7cc40418246010457b80690a2604041e88b0680d3010457b84df09ba01a41e883d30ef62c1c02a80d5954608ec50840af841e082c55c8263150d01a60208af7160601a405780d48203144c58383eb1e02284206ac12308c2010457b85030c4a156473a803f01522c1c1f58a10815f137c26e852707b2013c02a80af142101a626d8069142202a40d484d70c5a024a034c4df09ba0fac02a8f97160d010609182d9090213dc277850107b60f8421e8cea80170234014850d0016020453d846b08e2010459584f3012a2f8459982d907ce2c5a005c08d00b601fc0148a25001611c4526400b949a137c26d84dd084e035438687130e32)))) (q (q (ReplayFast.packedGroup 6 0x1c46c3823f00ce028c064815108e600dc6958207013608c40be802d022e04546bf8d510b4a0d1469f8f68805b0e9c01686730cee19ac34585190e1a031409f80791d2d00de03382651a62014c118803680a709945588241010234da000ce03001e00040a8851f00a63ac403f40a391b63602029c00110fa003c11f80671c0601c46c3812f0cea032438b86a107420904118812300a600da033cb7704ca2e22029c00110fa380c00780711b0e19d438987571916014c6958d350c5e1032029c053000221f4701800f00e2361c33a870d12ba00c41d382650a4a35f408b8a2b033235fa01bccff04ca342a000ce03001e01c46c3851f047e3ac403f8327005a00dc0d981ab017606b46c58d35171e36546cf82070aae19d4386895d082e10c4033828d048214f411880011a19019e28683a700fe3d246ab82b9040a36440658d0c806f147c758807f1c0601c411f800f048208c401b80670146048c15f8da11a1e2b8c6cf8b930102365a091cac7170235546ab8d591a0e02061f680808147354c6c740678a3e003c0388e030ae237dc00a8d8717c21b2c05640378a3e3ac41938d87126900ce28f8194801f2fa40198c03031e303c6058471001e383c709855d00e213ac2778571181a2f2c3168261180200dc05183f91e5e2d140338d01180900de5e58037181e3afc5fb8f2f0b322d1414c80671721028e09084631c463ccc16a82a906ee028c5ef80ab12462d12051c2e90fc20b9c177827c801f302c6078c0317d2301c2b6800f00fe028c1498bca8147155c05184711e561c34389895d0ed2106429684a51812048c096846117ee024c3168ee8801f15b46078c030cea1c5c363800f047e04aa007cc03181e15b433a87170d8e003c095ca5b1795003e6018c0b180e2fa4607856d0cea1c344ae852d1812028c2ab8419094a1c4c3b487171466090419f812b17ee003c4a0412b876a04ac6fe418f8066146c707856d031e2f2c10b8383019207440564195872618f41558f3900b9063e28d8e0f180e00cc605839318060984600863d1e7201742e78a0717ee05bc60440339ee215c42798a131c062f2c1308c010c7a380c5e58c0b0a3a303c1fd85d7014a01fc0da8033181103b651685e30ace33c203dc07b14b502ae257878280b70a24141805b0a72074a02dc2830466016c05584eb09de113424d83a50c76007a055c44d0506016c1198b3f01560dd431d835109fa25fc1d480ed0ade2f847d084830be503b61a8863b0932178407640ab84660e9202dc237046608c4116818f09da071c47483a5046208cc11b822d031e157467a844d09f612741ba863d069208cc59f823104320e5c02d8337029a0fec055418f83a608341128315031e18ec003844c831f08341128f29062a2cfc10c8397055a223431f85eb05d214741a4844d00b6295c4c2849d029a02ae55e80ab00c6212418582bc82ef16343cd8dd88207040c42841718c2a02b20a8cd7904ca34b20a4c5e706a63ee20a3c2c5058601420a1c8831ce6260a09cc1c3055e33a2041c083131504ae1188d3e820b12fc2468e0480ff04ac09c812b0a3e383c639810516ae01fc5dd814918e231dc52f81470286020604e85a30e2e1a340d7870d12ba37ec2848031085a14ac02982a71e3e1864111893d17fa199407a81550bba15ec04084a90aaa10620a4c3fb009604ae03f8bbb025631020a3c3ed047e2d5a0a1c231189d04e61208c78820b08fc6208139020904ee27984eb09ea050a09cc23f011104ae131808918b9041603f83f68207040c082881082330324056410d82ae1142083c18f049e09c2058c245034502b6058889f021a204c05681071172006c3e288b7025621e2086c107015a22e42fd88b68163041c05688b90bea0464409887905121f140fe88bd0cca3cfc45b40ad815a227c083849710260c3433381ff071a124c454850f117902b67cf84931152041c0588813117a121405640b18162041e45f8107093e204c45e810d113e04e445e844b1152127c409810d113e2f743838739092a22e4142844910da36d445a4107917e22f43e28107093e204c086889f092a22e40ab811d02730c1c43c410d893e204c08688c105120c7414187c5074a21b41ba80dd112a093c71986e309361a5c0e788a8823322fc058c49d01610436141828910da1f1406e857b1dca1dd434b849f1026073c083c49b115102c605888a9117a150c332801b05061f1443680dd1d6609cc3b782190f0a235445c83131e22222a058c8bd115202c4409801b05061f1443680dd1d6609cc3b7876b04321e1470f8e33020e093c44a41078162204c17c83a50a8619941ba887911820bfc2db888b1dd60c4c45c40b185120a0c3e2848510d902b6141886c815334fc6fe4089811215c476480b100260a2c2af8259020e18ca044c2750fee3d9c0ca827904f6157c47f84eb0112296478e8487015a07d47b582ac811309d400988ff050602a4277827b1612173408c8ee1034a0222083c6230026157c107832b020e0a2c13c82ad0c7e146c6fc410786560e92082c137027620a2081c137027221da080cd4f186e098c67d40e9808e3e1c002815081ab12ec0a986ef0c4902ce32b83331fa9029671c80b2806700cc05240b384b60eb419889f7090612d2052ca5b0d8a1a7c35f873d05a61d3c22c84c90ce1024616381fa80fb) (q (ReplayFast.packedGroup 6 0xe8c1418be1079604a40e4800501a2053415b807318ae00140f88e5d012e19e41e181b11ba503fe1fd80f281ef0e4c19d40f58b22188c390404390ee249c49584cd17c230dc7048c1f08ee2f0c021814c8193187c30e811280df05343da807e80770c2c0644037807626cc225803900de15c407b8037194a266c4eb803b13661fe47848cf301e900de0a5803681ef00ec24e89b281eb11144e5406f93ae01bc4cd80f500361fe4141817b01ee3c5476080ad06ea1e044be40f782f615ec00d87f901ba276c4a7808e81eb03d44ec803b093626ca07ac021061624d2037c06f0ff2006c07a802080df275c037808f807202b2037c669040200ec4d98a0f1e0e02f426283650e0e077435881b902e61274010403b87ca275c07b899b0cd203fc3fc82010076023c01c80ad1e12283c0858f07098a01bc38381dd0d6206e40978215051e0c0a01dc49f004203dc4cd80ff0ff201e44eb86690076283c056403b800a276c07f87f913ae03dc4cd8935060e00ea085c0f7133632941b3800513b503fe4eb84110af6006c01080f7133619a407f8005015a3294530854313b212544e98157162224d207fc0f71336006c01081ff13ae10442bd842113b503de07b82890ff103de4eb828302f603742bd80ff004200e418d80ad074a1e044a780f681ff0a0c0bd80dd13ae073c242868f0d2e276470f8775063a38cc1d2824f0f0e03de4be837513b503d61838934807f144c2c1803e81e7112c1d540ed83ea049c0b440d587b60f7427b8f94819701e42a486a70aea3762064c14500fd01f61238dbe80e705c40358072804f0af401382c900f9028e0518b8a816f0a0c0bd408185261274025849f092e006c1d2844d047e394474680b701020aac55e40818526006c24e823f1ca200e424b8f090102284c1a540b781960212040c24105060a4c00d849d089a08fc0c5815f1ca200e4068804b093e125c10587ef019202dc291808101aa2efc4e185f9178502de0da80b701970c8c32984bc8193006c3e1836b115a1fcc4e281ed138d015606e80551d5503163a5869708fa07840ea80fc81770fc421f844c806b00d417a40b7875a3242054c14d0f6a005c054835f06ca1ef2054c7d106d21f02052cc230ffe3082043c161010d028e0a380fe813b07dc09e404d83d6013204dc3170275007e24d801e813313cc263408d83d60f22042c37f053902060f7808480fb0acc1658c3e804f014401382b1057900be75f82af005e2f6a039c0bd0fa901ae061817080b3030406187ca809f11bc0a0403b80f237d40f0811c8047008c05640218ae20164423885f000a02b41b28a9b142612dc42b844910be00ec4278059108e02b41b28f070e0a1dc438086d9027a19a43dc80d1017a3e0402784c5141e163436d8577049a035c03783eb07da15042a1821314d2092c60d8861004203b2033c0bd1c3100ee02c884710be00140568f070e0a1dc433484450896215c01d87b8806f02b40a6803680b3052c59f80ad05121ee442f83a506ea0a0c4208781103d008e0a6802280ab003c3474053817a03f2027c365017a09a201dc57901be3b94262805310c500de05b807e806b394c2f5874c8063127c0a6402f85662f22016c651065e0eec1794023816e005a007ce1f0dea041a000c00f000217040008023070631d2011c001005a175c666800f005e098c69a821f0e1a1c644ae80350216008c2a984fb0aba34c44fd80371a65008e10f87130ed21c5c344870d0e7a1c642388263004600ec27b84ef0a02024c30e8e0f0c5a34c47748d25024216c41518d330062129c697845307e211e4046403b92ba1c642168263006e34cc0188d2f07e20164698809d094e05bc20a8d250862397c23140318e7a1c641318ab1040600c409783e70a52115c23d804f013200ec5bb806b01ea1ae407b8072807704440c2803b080e0b3c76984f3023e0b6a027c04f00aa046c5bb40379c920b6423c8d2f07ce14a413783d716ee013c08d40238b2a165c6998e4905b211e4697802304de2dda01ac21f0e261da42388511080a064c1a0862d0bea18142de83330b2a13cc2a2402f80023354007802d0bae33342168cb10ae22f8431e8c7508e2087c386871912ba00bc289810b006a00dc6688a2b094a393420740378a26000466a800f0bae333421682951f8626ca01accd5080e0fc45b48ccf0d7609bc21884791c92334c52b852d19a100be2b88be11c1e160c668835114561294207848308b900b6000800f005a053c2b8863d005e33547ad8cd10856014a017c001001e284c279851d1ee2053c03f826307f234d4698869b1a660fec052402d80fe00040078ccd005a14441318d3508e629bc38b86c7005e296c63a402f80fe098c69a84730366146c4a68d25022a0aec017402d870600b2017c42d006a3bdc28483e5005e042a016c001199a003c66a842d1962026c7ad802d1e1a01fc63a807d0eb61c3438b8cbd12ba1a3406280f3006e383c033403789de00da033ccd114561294096840e806f15c4056837906ee1f84152402d80023334007802d1c1e384c282851b0ae2042c193803719aa3d6c2168053800a02b201bcf0d07f2098c3858cdd1a6900b60008ccd001e01fc6c3838318ea19d4386871712ba1b1c52d8cb119aa3344296875b19a632f40548f68800300041c18001042e01fc1c98e03001e) (ReplayFast.packedGroup 6 0x29a081c4f3054503fe00881f280c7004403140f980220922078c01101e103de00881f081cf13cc07340f589e60702079c4f31851001e008800681d313cc1e040e580221f0a071c01116c1035e0088f0881ab00443f240d180223d2a066c4f30afd031e008828a818700443ec40b780221f4205ac011100d02c60088800813700443ea409580221faa044cabd006d019e008844c80270534009404d9786302c0b98b4c807f10cc424895905fa247200dc4f3007d003601c812505f2240c3ef82d10072089c729845f1446195c00d800d00ee013476880d703d6019c18480891381019e3f48993113a21544c6898f00ce15e44a780fd132e1a440a986ad1c6a2642026c90305f21f7c729804d04ee2aaa044c3090fea27241b18cf280ef03bc6ea804d155500363ef803900361f4c48b892b10ee3d4c00684cd1b0901be51683b10a7639f2033c1f904022272027c0230495012e0118088802f0a6c00b40199a7e117c0b28e108027040c00b40118222112422582850046039403b84950026012c70383c5002213ac1258067045d004e01180e500ee125400c806f050a043c22582890892044400d85711eea0014009809b0fde02542f8804e812b02542b8409b8ae20014509801b1cbe121c240822112da0d4c55e40778896006c03b84a2812b0d4c1c782ad06a22e3421286230dfa2e5a03bc10f022201bc0728a9b0896112450983db0fde008c2b88005050a3dd45f084f300320a2400d8149019a12846cd8183018613a2027c0c306090066072806f00460a142258449022201dc54d8495006e026c04a88a516de254c47680d5049600641c280e9009d026e03b84490896008c0728495050a0a240a484ca812b1124144828500de01dc24a809500360084180809b12ce3b6446b896301c6079a04dc0e500ee008c0a44095803600844d08307127501de03b8023021e004a03bc289003619ea037c28908960a1403788e3089226c42be89b91316006c01081ff039a38b2037c2890896008c00d806f09e602543ef801b0292193a037c06f089639e2037c023021e017a033c1090036128c1e281d702ce021201dc2890075017e2b6855d0ade147c04480008027004c000405580aa21d4405830110e1015602a880f05f6203202ac30705fa221a028c03902d5013e0a1807e807715c418e8005093e0e5c424800f007601bc3ec82fd0fc603940a4403b872e212400283a506920dd4784803b03ee03440a6828302f6037407e868f0d22387c36c8e33049a3a3c1358001122618f4048403b8f92225c0fe8e8f016d003e007849f007223144a28369001e017c40280bd03f2219440b802301ee00ec4d6828302f6126c06e89c500f203e434986910d4a1ab476b81b88077003c183849f10c9003e01d862d00a200e4462803b06de27cc32f862d00be201405e81f9009e26b4141817b01ba3aac347800f130e107c0df89ef1cde125c05a8346809f00ec01c88c5009e134401b404f8076017c402839f0e0e00e4462836f00cd00ee4fa8039118a25141b489f3007626b4184804f004603da01dc039118a00dc02a8039118a25141b48865029a205c01d40518072107c2e8814d102e014202ac94506d2017c40280bf03f23b04141837502f601544c3404f80be201401c88c5017a127c4f9849713da176c24e89c50072231404d805f100a08040b684c5141e3a1c0ee81e100ee1c0c38387470f0a1ac4062847f037200dc1f588691dd60e74027409b8cce127c4f9405f889602c424a80f30036219414489ad013627d433189ed02ae017c40b812f006e07fc208826d070e27bc7d58f3506fa031c07a40b1851226b44e2801b10ca27cc058817913d902c600d886513e6026c4fa8289135a198c0ff80f3138a10441c687030e0e1a943c28739016225ac4a3819707d63a2c07f40b18226026c69f85d10161044e04d89f501e60a244d68663003621940ff838d0dfe387c20882191a2a03fe22489e881e7006c079409b8036219414489ad01360a244d68005118a25141b0801b10ca07fc01b83990e061c1c35286b101863c4a07bc14d102e01fa07ac291068d03ce4328289135a026e183894480fb026c3f6844b0892269c079898f135a10442bd801b109226bc31a89a900fa162c4ac40f3935a006c42484110896263c22489a701c612544d4815703cd026e4d68541006e026c01c81771141026e202898f00f2212424b89a9080a263c4d68541093e26bc04d80a98f121dc42c6409b91aa25b404d821a812f1a5c03dc7750b19010e2e38abc80630d2407a863e804703dc28d85710226315c28e80f3012e001428f84ef0c7e39743118023062e125c0c382a5076e0cf2011c0f70ae2001407f851b0a3a03cc04b81130c7e03d43118e5d18ae034428f84ef0a0a010c2fa8495063200c401180a9076e002415280170182304c17687db056a01ea021c0f70ae2001407f851b0a3a03cc04b81130c7e03d4068851f05f2008c0a680a9002e030441388170542010c2a680028227044c07b80ff0a3a03cc7908eb8822703dc28e851b0ae203cc04b80ff06a23ae4304844d0fce03bc7bb832504b903fe07b851b016103de07f81130b0603dc224828507a9044e05880fe8217126c00340ff81fe03cc2b888ff089a1f9c18e8631012d03fe07f8e78812f0a2418e8311063639e40d08245047a))) (q (ReplayFast.packedGroup 6 0x2ec5e38489002f0f3c16e4011805201240088017052618c41a085c4802f0ec405780bb178e14ec0694007802a00e405680290092127c0c2849700de005c012800700230dd42b8400780a2012400880070fde22941848058800f05fc0038513061d009601b83a50686004452e8361197e2e5c184804113c2130c5d44017830a125c014806f002a01240bf8039006a005c1d28d3d046e2e5a00bc17f006a061424b802900de00540248039070200e41bd8081046e18f42e24015893e125c0f480e2802302542b88005015a005c00887490aea00544c58079017a03ea00ac4450ae2001405680110e9215d404e804f0129004600a89a30022267400b85710bb63b74227802502a6267c0868036804b00dc0c68011133a005c00a89a31dba113c4d0815702da15c400280ad013a176c04a810d133e06944c284a312de102c22283891332037c14f40179342008424e898b002a268c2a18097012a00544d18571004200dc4d08011133a12744c58005015a005c6e885430bb601ec00fc0bd0d62031423784670f21005e2a180a8802b00b400f80948023125424b84931342268c0108011012a262c041801705f20b42008c039134200540128011092e124c0414011812a00440164025804a02b2016c49b1315009600a88df0af6025406e802c802b00f44d08957012a0054022899f007e0f9422289991cca15e439d87350ed6009405680051dca2692012c09501be0e2c3d687af013a06443cc80fd00c201a401280b902b600ca01fc045131600e401f80ad1316267c4d0809500220132022c08f008a00dc02989a5099e027401e8957012a055409b85b51346179424d898b00f2391c3cc86a313321ab42c38e1d1c0a25ba029c09d007a26844ab8095092e0084029898b088a013a029c09500220dc44d14015807a025401c80ad013a0054027c99901be014a00ac039081611144c58015007f00fc4d1404d8dbe269201fc9a112ae02541b88044802b11144c58b090b0e02b404e809500222694075803f133e041401b896f06ae005201fc4451316025400889a5015a1b7c4d0403d807200dc01e899f007e011624b8020807f02b404e89a10d1e1cd434986a512ae0e2c04a8155026e391c4c584451332037c732857900ca102c0c68e3b005900f605680370d221ab404a84c30322125c01080bd037500ce0ac866e805b253c4d24015802a247405b803910ea246405f84cd093a209c0a682511785005600a843100cd005648d8015088a02dc48b801f802215c200ac01f0006248448b854300f602dc01c8875122e1ccc48c80bf0029007e222891a802f150c33280170eee1e347c28c9a802f1a6435581cf03c2330a00ac42f12390046011849f0022001400b814d092a00542a086050a2e007c55e8dcf016601d200fc005003a0d2440a8849001e29842bb8350802b005c7dc8011004200141288a9b00be030401f83b900a9004600280d5092a004400a88a302ae02b403c80d502da209c21a8174802b01e4002801d06920054383869701f603040564015873239a4183887e802300741a4800501aa125400f8011005a04dc00a402d80f200b434985750d4a1c1440c8e691e6100b603c81cf1bb2078440c86a50e0639a449d40118022036406d81dd003e125403c8005003a0d2400b862d0c0e01e42fa8137026604c44d487b10f6619ac05e86bf0ef203ec128803700fa138434880cb18721b646b1826a8023007c24a800502da247c41381570021007e03c801d069204d400f801103b6181a00fc01d06920774303401d8046005c064863e802f18dc02e85cb0b9203340004015806e24740078e6b0e0e1a5c24f882d018602fc6ec80ff00f2111449540138046039a008c1fd06e500361ac8106800f194c0164001800e007c53180010046019c02787f6800f15c4000801f0046001c02682cd1cba015c31f4007803e01340028023074a315c0088e5d0c7e00c404c812d05c2188c3a6801700b50006000801f0a3e00f41498e03075e008c1208007002a004c01980710fde003406340158526380c1d7804d0ae22f84019849d0936124c008863b1b363244067400784820a4c70183af00ce01342b88be100e2124c003863b1b362af406b40139cbe2b72006c0130019000600f8045018e20c400a83af0a3e008c000855f003a09e419c810280e3001404980a0808b007c019c8310a3e008c1d28283006603c4068832d1e52024c5a5804503e9004e24f80230c9e04947dc80330025016e495800f018624fc73f891c805700ac51d401f80ce007c026804f9536008c24d85710022124c24e863b000a2f8416f8fc904a205340588abd00b6033a00fc01f009b146c07a8352803f101c2b8810b009e008c202807105260ebc28f83e5021e028c31d8089084a017c5098be10b06001424d8493093a007c6cd82d5157a035c433821d009a02940558b5e8113042c027829300460ebc038810f014618ec5f084931b360222087c10b00460044249849d000a18ec5f080731dea3f2455e882d1ba60132027c405009d042e011840108060622022c2eb0729001e0118045000d0426042894a8163017c0e1803680b3016405680bd0161027e2c38f4e80ff027c03f40118022042a064c4f3019103b627980ec8177004405d405980220162035c01100d5020e008808280e7004403940a78022) (q (ReplayFast.packedGroup 5 0xb043214003801218f4794800504a22a6c01182830016004c24a800306b600dc06b817b00be0034061830b0169003600781fd01ba03f4757868f0cca387c37a88c7001a2622001c013092a002c01180090506005c010801b000e18f4794800504a22a6c1938abd038a120c3ca84810666000c31480110bee01fc013806b184611cc0804013801600245f080010042001c54d863b0c7a001425180130076042455e843b1f91002e01180090506008400d8a1317c20004003863d1e522a6c31d8349093e125c0408087001608bc1df85f30496009c1a881810116110421c80f301da0092005c0210012001c011808701020a0c5f080010c7a3ca40028251153618ec1a48163002a0ca40458e53003203a40798043016200dc031809105d9002601080c70012127c24b806717c2284c2c380ef002e18e41a84009818e00840028251153618ec31e802300ce006c2c380ef002e02141408ed1014e02c411a800b00521254004834706f500a64b68183120500862228000802300440104025957a018a003c005000e0532008c30b01ee24ec46884850135000e128800300b2004407c401f80be046200bc803009500560b18007031500463f78bf5047e090c5e84007830e125c01c817f00a2001c008875d0ae2019c024802901ca2f8450982931c920ec400a8b09130a031c26083a51e523824315834900c500565f080e500ce10ec03681f51dc2315c711837b005e0a0c07b4011893e0044318801480230044014849f092e00e403783df002e18ec2b840158022012424f818500720054040801e802b01240338015008e007e0d085c4802b136417240118052125c0088a13076100460288049093e061401c807303421fba003c49f092e00e40568037000e026c49d8927126e000c2ed801111a23acc37b87750d2e007a008c039030a019c24f8051000e125c0bf8011005201bc00a8927006e01242c383c7030608dc03b8e52802b249c02487dd00e61fba008c003126e249c49d802900ce00442d985ad122a08a437b83b111a203bc2c3808d03e9004649d8927126e000c482815d002a150c01b8029009200440d08182802b176c22783c708fa15dc5a087488023038405783c712d1001e01b8029009205fc24f8185092e00e400a8007002239c401283b1015e02ec2d683c7079e04e2012c039030a125c24f8029002a001c0bf8011004a019c01687dd07c6027c5d5402d8072061424b849f00520054003817f00220094738803700920dec04085c502722abc72440259ce201241d28d3d002e2e5c5be839b00820acc67e4017876202bc05d85ad002d004605680290092004401283b1015e) (ReplayFast.packedGroup 1 0x2b88003003a0014011825100020e942228a9b142618c40038c57063e00c400f851f0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22070 : (runProg 6 (evenMask 217) (s22070,get4 s22070 0) p22070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h102 h104 h106 h108 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4874 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z5958,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z1858 108),Z6971,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R Z166 u20 20),(R Z5113 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1181,Z6186,Z1181,Z1181⟩,⟨(R u108 Z2217 108),Z7120,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3328⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5510 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1400,(R Z6554 u110 110),Z1400,Z1400⟩,⟨(R u113 Z2538 113),Z7296,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3615⟩,⟨⟨(R u108 Z600 108),(R (R Z5677 u102 102) u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6806,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 Z2847 127),(R Z7639 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4959 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z6027,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),Z6998,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z207 1),(R Z5141 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1274,Z6254,Z1274,Z1274⟩,⟨(R u108 Z2288 108),(R Z7169 u110 110),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3420⟩,⟨⟨(R u65 Z440 65),(R (R Z5539 u90 90) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1443 u90 90),(R Z6614 u110 110),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2575 113),Z7387,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3649⟩,⟨⟨(R u79 Z658 79),(R (R Z5722 u102 102) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),Z6838,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2940 113),Z7686,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4993 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z6067,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2013 104),Z7041,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u22 Z263 22),(R Z5164 u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1299,Z6338,Z1299,Z1299⟩,⟨Z2353,Z7217,Z2353,Z2353⟩,Z3489⟩,⟨⟨Z483,(R Z5564 u90 90),Z483,Z483⟩,⟨Z1495,Z6716,Z1495,Z1495⟩,⟨Z2647,Z7443,Z2647,Z2647⟩,Z3703⟩,⟨⟨Z702,Z5766,Z702,Z702⟩,⟨Z1736,Z6895,Z1736,Z1736⟩,⟨Z2988,Z7731,Z2988,Z2988⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5027 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1081 22),Z6122,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2134 u106 106),Z7081,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z314 15),(R Z5457 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1370,Z6482,Z1370,Z1370⟩,⟨(R u49 Z2511 49),Z7245,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3540⟩,⟨⟨(R u79 Z543 79),Z5615,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1512,Z6745,Z1512,Z1512⟩,⟨(R u113 Z2738 113),Z7580,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3774⟩,⟨⟨(R u15 Z735 15),(R Z5809 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,Z6921,Z1815,Z1815⟩,⟨(R u127 Z3045 127),Z7841,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4829 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4889,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5970,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1863 104),Z6976,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u108 Z3107 108)⟩,⟨⟨Z178,Z5117,Z178,Z178⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6198,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2224 108),Z7127,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3359⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5518 u90 90) u120 120),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,Z6566,Z1407,Z1407⟩,⟨(R u49 Z2544 49),Z7331,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3619⟩,⟨⟨(R u108 Z611 108),(R Z5691 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6818,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2855 u120 120),Z7646,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4969 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z949 84),Z6035,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1931,Z7008,Z1931,Z1931⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z226 65),(R Z5148 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R Z6278 u110 110),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,Z7177,Z2303,Z2303⟩,Z3437⟩,⟨⟨(R u65 Z449 65),(R Z5543 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6627,Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z7422,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨Z671,(R Z5732 u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6847,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2952 113),(R Z7693 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4415 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5005 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z6079,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7047,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u63 Z3239 63)⟩,⟨⟨Z284,Z5178,Z284,Z284⟩,⟨Z1303,Z6402,Z1303,Z1303⟩,⟨Z2358,Z7226,Z2358,Z2358⟩,Z3498⟩,⟨⟨(R Z506 u90 90),(R (R Z5574 u90 90) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1500,Z6721,Z1500,Z1500⟩,⟨(R Z2671 u20 20),Z7458,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3721⟩,⟨⟨(R Z718 u80 80),(R Z5786 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1761 u102 102),Z6904,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2992,Z7745,Z2992,Z2992⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5041 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z6134,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2143,Z7098,Z2143,Z2143⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z335 79),(R Z5473 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,Z6494,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z7251,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3557⟩,⟨⟨(R u79 Z557 79),(R (R Z5622 u102 102) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1517 22),Z6752,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2745 113),Z7589,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩,⟨⟨(R u79 Z747 79),(R (R Z5820 u106 106) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z6934,Z1822,Z1822⟩,(R u127 Z3056 127),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4911,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5991,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,Z6982,Z1879,Z1879⟩,(R Z3119 u128 128)⟩,⟨⟨(R u84 Z186 84),Z5125,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1241,Z6211,Z1241,Z1241⟩,⟨(R Z2241 u111 111),Z7134,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3393⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5523 u90 90) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u84 Z1425 84),Z6578,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2551 49),Z7343,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3635⟩,⟨⟨(R u15 Z622 15),Z5712,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6826,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7656 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4977 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z6051,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1977,(R Z7023 u110 110),Z1977,Z1977⟩,(R Z3199 u54 54)⟩,⟨⟨(R u65 Z237 65),Z5152,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,Z6301,Z1291,Z1291⟩,⟨Z2338,Z7190,Z2338,Z2338⟩,Z3456⟩,⟨⟨Z460,(R Z5549 u90 90),Z460,Z460⟩,⟨Z1481,(R Z6690 u110 110),Z1481,Z1481⟩,⟨(R u113 Z2622 113),Z7426,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3674⟩,⟨⟨Z688,(R Z5753 u102 102),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6873,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2958 113),Z7704,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4525 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5014 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1037,Z6091,Z1037,Z1037⟩,⟨Z2084,Z7057,Z2084,Z2084⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5422 u90 90) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1307,Z6438,Z1307,Z1307⟩,⟨Z2368,Z7230,Z2368,Z2368⟩,Z3506⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5586 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1504,Z6730,Z1504,Z1504⟩,⟨(R Z2694 u120 120),Z7567,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3741⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R Z5793 u102 102) u120 120),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1786,Z6908,Z1786,Z1786⟩,⟨(R (R Z3014 u90 90) u106 106),Z7758,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4815 u90 90)⟩⟩,⟨⟨⟨Z146,(R Z5102 u90 90),Z146,Z146⟩,⟨(R Z1153 u24 24),Z6147,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,Z7108,Z2153,Z2153⟩,Z3320⟩,⟨⟨Z349,(R Z5479 u102 102),Z349,Z349⟩,⟨Z1389,Z6522,Z1389,Z1389⟩,⟨(R u113 Z2528 113),Z7262,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3579⟩,⟨⟨Z577,(R Z5656 u106 106),Z577,Z577⟩,⟨Z1523,(R Z6760 u110 110),Z1523,Z1523⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z7604,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩,Z3829⟩,⟨⟨(R u79 Z752 79),(R Z5845 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6940,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u127 Z3063 127),(R Z4859 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4919,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z6006,Z917,Z917⟩,⟨Z1896,Z6991,Z1896,Z1896⟩,(R u63 Z3137 63)⟩,⟨⟨(R u1 Z199 1),Z5136,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1256,Z6231,Z1256,Z1256⟩,⟨(R u108 Z2276 108),Z7151,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3399⟩,⟨⟨(R u1 Z424 1),(R (R Z5533 u90 90) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1429 84),Z6590,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2571 113),Z7361,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3642⟩,⟨⟨(R u79 Z647 79),(R Z5717 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),Z6831,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2921 49),(R Z7674 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4982 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z6058,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2006 104),Z7035,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3210⟩,⟨⟨Z249,(R Z5159 u102 102),Z249,Z249⟩,⟨Z1295,Z6311,Z1295,Z1295⟩,⟨(R (R Z2342 u110 110) u111 111),Z7199,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3464⟩,⟨⟨Z475,(R (R Z5554 u90 90) u102 102),Z475,Z475⟩,⟨Z1491,Z6706,Z1491,Z1491⟩,⟨(R u113 Z2633 113),Z7433,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3686⟩,⟨⟨Z692,(R (R Z5758 u102 102) u120 120),Z692,Z692⟩,⟨Z1723,Z6885,Z1723,Z1723⟩,⟨Z2981,Z7720,Z2981,Z2981⟩,(R Z4742 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5022 u102 102) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z6106,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,Z7067,Z2108,Z2108⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z302 15),(R Z5436 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1344,Z6455,Z1344,Z1344⟩,⟨(R Z2374 u48 48),Z7237,(R Z2374 u48 48),(R Z2374 u48 48)⟩,Z3528⟩,⟨⟨(R u15 Z524 15),(R Z5601 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u22 Z1508 22),Z6737,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7575,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3749⟩,⟨⟨(R u15 Z730 15),(R (R Z5800 u102 102) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,Z6914,Z1791,Z1791⟩,⟨Z3018,Z7795,Z3018,Z3018⟩,(R (R Z4819 u90 90) u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z5106 u90 90) u102 102),Z159,Z159⟩,⟨(R u88 Z1159 88),Z6166,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,Z7115,Z2189,Z2189⟩,Z3324⟩,⟨⟨(R Z374 u24 24),(R (R Z5491 u106 106) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1394,Z6538,Z1394,Z1394⟩,⟨(R u113 Z2533 113),Z7282,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3596⟩,⟨⟨(R Z590 u44 44),(R Z5665 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1542,Z6782,Z1542,Z1542⟩,⟨(R u63 Z2814 63),Z7633,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3842⟩,⟨⟨(R u15 Z760 15),Z5891,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1853 108),Z6960,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3092 u44 44),(R (R Z4869 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4884 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5959,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1859 108),Z6972,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3101⟩,⟨⟨(R Z167 u20 20),(R Z5114 u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z6190,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 Z2218 108),Z7122,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3351⟩,⟨⟨Z380,(R Z5511 u90 90),Z380,Z380⟩,⟨Z1401,(R Z6555 u110 110),Z1401,Z1401⟩,⟨(R u113 Z2540 113),Z7297,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3616⟩,⟨⟨(R u108 Z601 108),(R Z5678 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6807,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u127 Z2849 127),Z7642,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4966 u90 90),Z35,Z35⟩,⟨(R Z940 u20 20),Z6030,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u102 102),Z7000,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z213 1),Z5142,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),Z6255,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z7171,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3433⟩,⟨⟨(R u65 Z441 65),(R Z5540 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R Z6615 u110 110),Z1452,Z1452⟩,⟨(R u113 Z2576 113),(R Z7394 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3651⟩,⟨⟨(R u79 Z659 79),(R Z5723 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1643 88),Z6840,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2943 113),Z7688,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4995 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1011 84),Z6070,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2029 u111 111),Z7042,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u22 Z267 22),(R Z5165 u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1300,Z6346,Z1300,Z1300⟩,⟨Z2355,Z7218,Z2355,Z2355⟩,Z3493⟩,⟨⟨Z484,(R (R Z5567 u90 90) u106 106),Z484,Z484⟩,⟨Z1496,Z6718,Z1496,Z1496⟩,⟨Z2664,Z7444,Z2664,Z2664⟩,Z3706⟩,⟨⟨Z703,(R Z5769 u106 106),Z703,Z703⟩,⟨Z1737,(R Z6897 u110 110),Z1737,Z1737⟩,⟨Z2989,Z7735,Z2989,Z2989⟩,Z4758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5028 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1082 22),Z6126,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2135,Z7095,Z2135,Z2135⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z320 15),(R Z5464 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,Z6489,Z1371,Z1371⟩,⟨(R u49 Z2514 49),Z7247,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3542⟩,⟨⟨(R u79 Z544 79),(R Z5617 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1513,Z6747,Z1513,Z1513⟩,⟨(R u113 Z2739 113),(R Z7584 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3793⟩,⟨⟨(R u15 Z737 15),(R (R Z5814 u102 102) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,Z6922,Z1817,Z1817⟩,⟨(R u127 Z3049 127),(R Z7850 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4831 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4907 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5982,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R Z6978 u110 110),Z1871,Z1871⟩,(R u108 Z3111 108)⟩,⟨⟨(R u84 Z181 84),(R Z5118 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z6199,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u108 Z2225 108),Z7128,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3375⟩,⟨⟨(R u88 Z391 88),(R Z5519 u90 90),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1410,Z6567,Z1410,Z1410⟩,⟨(R u49 Z2545 49),Z7332,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3620⟩,⟨⟨(R Z612 u80 80),(R Z5708 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6819,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7648 u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4970 u90 90) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z951 84),Z6038,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1933,Z7010,Z1933,Z1933⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z227 65),Z5149,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z6282,Z1287,Z1287⟩,⟨Z2304,Z7178,Z2304,Z2304⟩,Z3439⟩,⟨⟨(R u65 Z450 65),(R (R Z5544 u90 90) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z6659 u110 110),Z1478,Z1478⟩,⟨(R u49 Z2598 49),Z7423,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3666⟩,⟨⟨Z676,(R Z5733 u106 106),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2953 113),Z7694,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4423⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5009 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),(R Z6086 u110 110),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7050,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z294 u86 86),(R Z5418 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1304,Z6406,Z1304,Z1304⟩,⟨Z2365,Z7227,Z2365,Z2365⟩,Z3500⟩,⟨⟨(R Z507 u106 106),(R Z5575 u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1501,Z6722,Z1501,Z1501⟩,⟨(R u84 Z2682 84),Z7460,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3722⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5789 u102 102) u106 106),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1762 u106 106),Z6905,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z3002,Z7747,Z3002,Z3002⟩,Z4766⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5089,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z6135,(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z2144,Z7104,Z2144,Z2144⟩,Z3317⟩,⟨⟨(R u79 Z340 79),(R (R Z5474 u102 102) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,Z6495,Z1383,Z1383⟩,⟨(R u113 Z2525 113),(R Z7253 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3559⟩,⟨⟨Z562,(R (R Z5635 u106 106) u120 120),Z562,Z562⟩,⟨(R u22 Z1518 22),Z6753,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z7593 u110 110),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩,Z3826⟩,⟨⟨(R u79 Z748 79),(R Z5821 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,Z6935,Z1828,Z1828⟩,(R u127 Z3057 127),(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4912 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5994,Z864,Z864⟩,⟨Z1892,Z6986,Z1892,Z1892⟩,Z3124⟩,⟨⟨(R u84 Z187 84),Z5127,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1247,(R Z6218 u110 110),Z1247,Z1247⟩,⟨(R u112 (R u108 Z2273 108) 112),Z7136,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3394⟩,⟨⟨Z406,(R (R Z5525 u90 90) u106 106),Z406,Z406⟩,⟨Z1426,Z6579,Z1426,Z1426⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7354,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3637⟩,⟨⟨(R u15 Z634 15),(R Z5714 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6828,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7657,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4979,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z6053,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2001 u40 40),Z7026,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3200⟩,⟨⟨(R u65 Z238 65),Z5155,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,Z6302,Z1292,Z1292⟩,⟨Z2339,Z7192,Z2339,Z2339⟩,Z3458⟩,⟨⟨Z470,(R (R Z5551 u90 90) u102 102),Z470,Z470⟩,⟨Z1482,(R Z6691 u110 110),Z1482,Z1482⟩,⟨(R u113 Z2623 113),Z7428,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3677⟩,⟨⟨Z689,(R (R Z5754 u102 102) u106 106),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6880 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2965,Z7709,Z2965,Z2965⟩,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5015,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z6098,Z1038,Z1038⟩,⟨Z2104,Z7058,Z2104,Z2104⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5424 u90 90) u106 106),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1308,Z6446,Z1308,Z1308⟩,⟨(R Z2369 u48 48),Z7232,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3517⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5596,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u22 Z1505 22),Z6731,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2700,Z7568,Z2700,Z2700⟩,Z3742⟩,⟨⟨(R u15 Z726 15),(R (R Z5796 u102 102) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1787,Z6909,Z1787,Z1787⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7763 u110 110),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4816 u90 90)⟩⟩,⟨⟨⟨Z150,(R Z5103 u90 90),Z150,Z150⟩,⟨(R Z1154 u24 24),(R Z6155 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z7110,Z2154,Z2154⟩,Z3321⟩,⟨⟨Z353,(R Z5481 u106 106),Z353,Z353⟩,⟨Z1390,Z6530,Z1390,Z1390⟩,⟨(R u113 Z2529 113),Z7264,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3582⟩,⟨⟨Z579,Z5661,Z579,Z579⟩,⟨Z1529,Z6761,Z1529,Z1529⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7611,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩,Z3830⟩,⟨⟨(R u79 Z754 79),(R (R Z5850 u106 106) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1850 104),(R Z6942 u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3068,(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4952 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z6015 u110 110),Z934,Z934⟩,⟨Z1897,Z6992,Z1897,Z1897⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z200 1),Z5137,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1257,Z6242,Z1257,Z1257⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z7159 u110 110),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3412⟩,⟨⟨(R u1 Z426 1),(R Z5534 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1437 84),Z6598,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7364,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3644⟩,⟨⟨(R u79 Z648 79),(R (R Z5718 u102 102) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),Z6833,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2927 49),Z7677,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4984 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),Z6062,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2007 104),Z7037,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u118 Z3212 118)⟩,⟨⟨(R u22 Z255 22),(R Z5160 u102 102),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1296,Z6314,Z1296,Z1296⟩,⟨(R (R Z2344 u110 110) u111 111),Z7201,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3465⟩,⟨⟨Z478,(R (R (R Z5556 u90 90) u102 102) u120 120),Z478,Z478⟩,⟨Z1492,Z6707,Z1492,Z1492⟩,⟨(R u113 Z2634 113),Z7434,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3688⟩,⟨⟨Z693,(R Z5759 u102 102),Z693,Z693⟩,⟨Z1733,Z6889,Z1733,Z1733⟩,⟨Z2984,Z7722,Z2984,Z2984⟩,(R Z4744 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5023 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z6110,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z7069,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z305 15),(R Z5445 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1345,Z6458,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7238,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3531⟩,⟨⟨(R u15 Z529 15),(R Z5605 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u22 Z1509 22),Z6738,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7577,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3756⟩,⟨⟨(R u15 Z731 15),(R (R Z5801 u102 102) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z6916,Z1812,Z1812⟩,⟨(R u63 Z3024 63),(R Z7812 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5108 u90 90) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1161 88),Z6170,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2204,Z7117,Z2204,Z2204⟩,Z3325⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5492 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1395,Z6539,Z1395,Z1395⟩,⟨(R u113 Z2534 113),(R Z7289 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3598⟩,⟨⟨(R Z591 u44 44),Z5670,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6783,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u63 Z2815 63),Z7634,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3843⟩,⟨⟨(R u15 Z761 15),Z5915,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6961,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R Z3094 u44 44),(R Z4870 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4886 u106 106) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5962,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6973,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z172,Z5115,Z172,Z172⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6194,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2219 108),(R Z7124 u110 110),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3352⟩,⟨⟨(R u88 Z382 88),(R (R Z5512 u90 90) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1404,Z6558,Z1404,Z1404⟩,⟨Z2541,Z7306,Z2541,Z2541⟩,Z3617⟩,⟨⟨(R u108 Z606 108),(R Z5688 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1553,(R Z6814 u110 110),Z1553,Z1553⟩,⟨(R u127 Z2850 127),Z7643,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4967 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z6031,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u102 102),Z7003,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z221 65),Z5146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),Z6258,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z7173,Z2295,Z2295⟩,Z3434⟩,⟨⟨(R u65 Z446 65),(R Z5541 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,Z6619,Z1464,Z1464⟩,⟨(R u113 Z2577 113),Z7411,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3661⟩,⟨⟨(R u79 Z660 79),(R Z5724 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6842,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2946 113),Z7689,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4379 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z6071,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7043,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u63 Z3235 63)⟩,⟨⟨Z269,(R (R Z5175 u106 106) u120 120),Z269,Z269⟩,⟨Z1301,Z6347,Z1301,Z1301⟩,⟨Z2356,(R Z7223 u110 110),Z2356,Z2356⟩,Z3495⟩,⟨⟨Z486,(R (R (R Z5569 u90 90) u106 106) u120 120),Z486,Z486⟩,⟨Z1497,Z6719,Z1497,Z1497⟩,⟨(R Z2669 u20 20),Z7450,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3716⟩,⟨⟨Z705,(R (R Z5771 u106 106) u120 120),Z705,Z705⟩,⟨(R (R Z1759 u102 102) u106 106),Z6900,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2990,(R Z7737 u110 110),Z2990,Z2990⟩,(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5039 u106 106) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1084 22),Z6130,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2141,Z7096,Z2141,Z2141⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z328 79),(R Z5466 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1377,Z6490,Z1377,Z1377⟩,⟨(R u49 Z2515 49),Z7248,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3553⟩,⟨⟨(R u79 Z550 79),(R (R Z5618 u102 102) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1514 22),Z6749,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2743 113),Z7587,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3794⟩,⟨⟨(R u15 Z739 15),(R (R Z5815 u102 102) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1818,Z6924,Z1818,Z1818⟩,(R u127 Z3050 127),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4908,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5986,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z6979,Z1873,Z1873⟩,(R u108 Z3113 108)⟩,⟨⟨(R u84 Z183 84),(R Z5120 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1235,Z6202,Z1235,Z1235⟩,⟨Z2229,Z7131,Z2229,Z2229⟩,Z3380⟩,⟨⟨(R u104 Z392 104),(R Z5521 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1413,Z6570,Z1413,Z1413⟩,⟨(R u49 Z2549 49),(R Z7339 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩,⟨⟨Z618,Z5709,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6820,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z7649,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4972 u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z6042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1942,Z7013,Z1942,Z1942⟩,Z3177⟩,⟨⟨(R u65 Z232 65),(R Z5150 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1289,Z6290,Z1289,Z1289⟩,⟨Z2318,Z7180,Z2318,Z2318⟩,Z3452⟩,⟨⟨(R u65 Z452 65),(R Z5546 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,Z6663,Z1479,Z1479⟩,⟨(R u49 Z2610 49),Z7424,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3670⟩,⟨⟨Z682,(R (R Z5735 u106 106) u120 120),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6870 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2955 113),Z7696,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4517 u102 102)⟩⟩,⟨⟨⟨Z87,Z5010,Z87,Z87⟩,⟨Z1023,(R Z6087 u110 110),Z1023,Z1023⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z7052,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z295 u102 102),(R Z5420 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1305,Z6410,Z1305,Z1305⟩,⟨Z2366,Z7228,Z2366,Z2366⟩,Z3503⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5579 u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u22 Z1502 22),(R Z6727 u110 110),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u84 Z2688 84),Z7467,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3737⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5790 u102 102),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6906,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z3012 u106 106),(R Z7755 u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4806 u106 106)⟩⟩,⟨⟨⟨Z139,(R Z5093 u102 102),Z139,Z139⟩,⟨Z1129,Z6139,Z1129,Z1129⟩,⟨Z2145,Z7106,Z2145,Z2145⟩,Z3318⟩,⟨⟨(R u79 Z343 79),(R Z5476 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,Z6498,Z1387,Z1387⟩,⟨(R u113 Z2526 113),Z7254,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3561⟩,⟨⟨Z565,(R Z5636 u106 106),Z565,Z565⟩,⟨Z1519,Z6754,Z1519,Z1519⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z7596,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩,Z3827⟩,⟨⟨(R u79 Z749 79),(R (R Z5840 u106 106) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,Z6936,Z1834,Z1834⟩,(R u127 Z3061 127),(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4914 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z5998,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,(R Z6988 u110 110),Z1893,Z1893⟩,(R u63 Z3127 63)⟩,⟨⟨Z189,(R Z5129 u102 102),Z189,Z189⟩,⟨Z1248,Z6222,Z1248,Z1248⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7142,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3395⟩,⟨⟨(R u1 Z414 1),(R Z5530 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R Z6586 u110 110),Z1427,Z1427⟩,⟨(R u113 Z2569 113),Z7356,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3639⟩,⟨⟨(R u79 Z645 79),Z5715,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6829,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2912,(R Z7663 u110 110),Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4980,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z6054,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),(R Z7031 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3201 u54 54)⟩,⟨⟨(R u65 Z239 65),(R Z5157 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z6306,Z1293,Z1293⟩,⟨Z2340,Z7196,Z2340,Z2340⟩,Z3460⟩,⟨⟨Z471,(R (R (R Z5552 u90 90) u102 102) u106 106),Z471,Z471⟩,⟨Z1483,(R Z6698 u110 110),Z1483,Z1483⟩,⟨(R u113 Z2624 113),(R Z7430 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3680⟩,⟨⟨Z690,(R Z5755 u102 102),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6882,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2977,Z7711,Z2977,Z2977⟩,Z4733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5019,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1049,Z6099,Z1049,Z1049⟩,⟨Z2105,Z7060,Z2105,Z2105⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5429 u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1341,Z6450,Z1341,Z1341⟩,⟨(R Z2370 u48 48),(R Z7234 u110 110),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3519⟩,⟨⟨(R u15 Z518 15),Z5598,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,Z6735,Z1506,Z1506⟩,⟨(R u49 Z2717 49),Z7570,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3745⟩,⟨⟨(R u15 Z727 15),(R (R Z5797 u102 102) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,Z6911,Z1788,Z1788⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7765 u110 110),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨Z152,(R Z5104 u90 90),Z152,Z152⟩,⟨(R u88 Z1156 88),Z6158,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,Z7112,Z2155,Z2155⟩,Z3322⟩,⟨⟨Z354,(R Z5488 u106 106),Z354,Z354⟩,⟨Z1392,Z6534,Z1392,Z1392⟩,⟨(R u113 Z2530 113),(R Z7268 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩,⟨⟨(R Z587 u44 44),Z5662,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1530,Z6763,Z1530,Z1530⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z7629 u110 110),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩,Z3831⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5851 u106 106) u120 120),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u104 Z1851 104),Z6945,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3071,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4953,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z6018,Z935,Z935⟩,⟨Z1911,Z6995,Z1911,Z1911⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z201 1),Z5138,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,Z6246,Z1259,Z1259⟩,⟨(R u112 (R u108 Z2286 108) 112),Z7162,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,Z3417⟩,⟨⟨(R u65 Z434 65),(R (R Z5535 u90 90) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1438 84),Z6599,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7366 u110 110),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3645⟩,⟨⟨(R u79 Z656 79),(R Z5719 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R Z6835 u110 110),Z1629,Z1629⟩,⟨(R u49 Z2930 49),(R Z7682 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4988 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z6063,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2009 104),Z7038,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u118 Z3221 118)⟩,⟨⟨(R u22 Z261 22),(R (R Z5162 u102 102) u120 120),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1297,Z6326,Z1297,Z1297⟩,⟨(R (R Z2345 u110 110) u111 111),Z7215,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3467⟩,⟨⟨Z480,(R (R Z5557 u90 90) u102 102),Z480,Z480⟩,⟨Z1493,Z6713,Z1493,Z1493⟩,⟨(R u113 Z2635 113),(R Z7440 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3697⟩,⟨⟨Z694,(R Z5761 u106 106),Z694,Z694⟩,⟨Z1734,Z6890,Z1734,Z1734⟩,⟨Z2986,(R Z7727 u110 110),Z2986,Z2986⟩,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5024 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z6118,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z7070,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨(R u15 Z308 15),(R Z5447 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,Z6470,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7240,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536⟩,⟨⟨(R u15 Z531 15),Z5606,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z6739,Z1510,Z1510⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7578,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3763⟩,⟨⟨(R u15 Z732 15),(R Z5802 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z6917,Z1813,Z1813⟩,⟨(R u63 Z3025 63),(R Z7837 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5109 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1162 88),Z6174,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2212 u44 44),Z7118,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3326⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5493 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,Z6546,Z1397,Z1397⟩,⟨(R u113 Z2535 113),Z7291,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨Z593,(R (R Z5673 u102 102) u106 106),Z593,Z593⟩,⟨(R (R Z1548 u86 86) u90 90),Z6784,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u63 Z2826 63),Z7635,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3847⟩,⟨⟨(R u15 Z763 15),Z5954,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1856 104),(R Z6967 u110 110),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z3096 u44 44),(R Z4871 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4887 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5966,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6974,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z3106⟩,⟨⟨(R u84 Z175 84),Z5116,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1216 88),Z6195,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 Z2223 108),Z7125,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3357⟩,⟨⟨(R u104 Z386 104),(R (R Z5514 u90 90) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1406,Z6559,Z1406,Z1406⟩,⟨(R u49 Z2543 49),Z7320,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3618⟩,⟨⟨(R u108 Z607 108),(R (R Z5690 u106 106) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6817,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),Z7644,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4968 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z6034,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1929,Z7006,Z1929,Z1929⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z225 65),Z5147,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),Z6270,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,Z7175,Z2300,Z2300⟩,Z3436⟩,⟨⟨(R u65 Z447 65),(R (R Z5542 u90 90) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6626,Z1470,Z1470⟩,⟨Z2594,(R Z7419 u110 110),Z2594,Z2594⟩,Z3663⟩,⟨⟨Z669,(R Z5725 u106 106),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6844 u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2947 113),Z7691,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4413 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5003 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z6078,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2063 104),Z7044,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u63 Z3238 63)⟩,⟨⟨Z275,(R Z5176 u106 106),Z275,Z275⟩,⟨Z1302,Z6401,Z1302,Z1302⟩,⟨Z2357,Z7224,Z2357,Z2357⟩,Z3496⟩,⟨⟨Z496,(R (R Z5570 u90 90) u106 106),Z496,Z496⟩,⟨Z1499,Z6720,Z1499,Z1499⟩,⟨(R Z2670 u20 20),Z7452,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3719⟩,⟨⟨Z714,(R Z5772 u106 106),Z714,Z714⟩,⟨(R (R Z1760 u102 102) u106 106),Z6901,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2991,Z7740,Z2991,Z2991⟩,Z4760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5040 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1093 22),Z6131,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2142,Z7097,Z2142,Z2142⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z331 79),Z5471,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,Z6491,Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z7249,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3555⟩,⟨⟨(R u79 Z555 79),(R Z5619 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),Z6751,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2744 113),Z7588,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3799⟩,⟨⟨(R u15 Z741 15),(R Z5818 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,Z6931,Z1821,Z1821⟩,(R u127 Z3051 127),(R Z4840 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4910,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5990,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,Z6981,Z1874,Z1874⟩,(R u108 Z3117 108)⟩,⟨⟨(R u84 Z184 84),(R Z5124 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1236,Z6210,Z1236,Z1236⟩,⟨Z2235,(R Z7133 u110 110),Z2235,Z2235⟩,Z3392⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5522 u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1420 u20 20),Z6571,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2550 49),Z7342,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3633⟩,⟨⟨(R u15 Z621 15),(R Z5710 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6825 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z7651,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4976 u90 90) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z6050,Z969,Z969⟩,⟨(R (R Z1950 u40 40) u54 54),Z7015,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,Z3196⟩,⟨⟨(R u65 Z233 65),Z5151,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,Z6298,Z1290,Z1290⟩,⟨Z2319,Z7189,Z2319,Z2319⟩,Z3455⟩,⟨⟨Z459,(R (R Z5548 u90 90) u120 120),Z459,Z459⟩,⟨Z1480,Z6670,Z1480,Z1480⟩,⟨(R u113 Z2621 113),Z7425,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3672⟩,⟨⟨Z686,(R Z5736 u106 106),Z686,Z686⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2956 113),Z7702,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4519 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5012 u102 102),Z88,Z88⟩,⟨(R u22 Z1025 22),Z6090,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2083,Z7056,Z2083,Z2083⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5421 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1306,Z6414,Z1306,Z1306⟩,⟨Z2367,Z7229,Z2367,Z2367⟩,Z3505⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5584 u90 90) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1503,Z6728,Z1503,Z1503⟩,⟨(R u84 Z2693 84),(R Z7485 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3739⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5791 u102 102),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1770,Z6907,Z1770,Z1770⟩,⟨(R Z3013 u90 90),Z7756,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4813 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5095 u106 106),Z141,Z141⟩,⟨(R Z1150 u24 24),Z6146,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,Z7107,Z2146,Z2146⟩,Z3319⟩,⟨⟨(R u79 Z346 79),(R (R Z5478 u102 102) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z6518 u110 110),Z1388,Z1388⟩,⟨(R u113 Z2527 113),Z7256,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575⟩,⟨⟨Z568,(R Z5654 u102 102),Z568,Z568⟩,⟨(R u22 Z1520 22),Z6755,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z7597,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩,Z3828⟩,⟨⟨(R u79 Z751 79),(R (R Z5844 u106 106) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1845 104),Z6938,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u127 Z3062 127),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4918 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5999,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1894,Z6989,Z1894,Z1894⟩,(R u63 Z3128 63)⟩,⟨⟨Z194,(R Z5131 u106 106),Z194,Z194⟩,⟨Z1254,Z6230,Z1254,Z1254⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7144,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3397⟩,⟨⟨(R u1 Z415 1),(R Z5532 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1428 84),(R Z6587 u110 110),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2570 113),(R Z7358 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3641⟩,⟨⟨(R u79 Z646 79),Z5716,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z6830,Z1606,Z1606⟩,⟨(R u49 Z2920 49),Z7666,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4981,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z6055,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2004 104),(R Z7033 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u118 Z3208 118)⟩,⟨⟨Z247,(R (R Z5158 u102 102) u106 106),Z247,Z247⟩,⟨Z1294,Z6310,Z1294,Z1294⟩,⟨Z2341,(R Z7198 u110 110),Z2341,Z2341⟩,Z3463⟩,⟨⟨Z472,(R (R Z5553 u90 90) u102 102),Z472,Z472⟩,⟨Z1490,(R Z6699 u110 110),Z1490,Z1490⟩,⟨(R u113 Z2632 113),Z7431,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3683⟩,⟨⟨Z691,(R Z5756 u102 102),Z691,Z691⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,⟨Z2978,(R Z7719 u110 110),Z2978,Z2978⟩,(R Z4737 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5021 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1070 u86 86),Z6102,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,Z7062,Z2107,Z2107⟩,(R u127 Z3257 127)⟩,⟨⟨Z300,(R Z5434 u102 102),Z300,Z300⟩,⟨Z1343,Z6454,Z1343,Z1343⟩,⟨(R Z2372 u48 48),Z7235,(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3521⟩,⟨⟨(R u15 Z519 15),(R Z5599 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,Z6736,Z1507,Z1507⟩,⟨(R u49 Z2719 49),(R Z7574 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3746⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R Z6913 u110 110),Z1789,Z1789⟩,⟨(R (R Z3017 u90 90) u106 106),Z7767,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4818 u90 90)⟩⟩,⟨⟨⟨Z154,(R Z5105 u90 90),Z154,Z154⟩,⟨(R u88 Z1158 88),Z6159,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,(R Z7114 u110 110),Z2156,Z2156⟩,Z3323⟩,⟨⟨Z364,(R Z5489 u106 106),Z364,Z364⟩,⟨Z1393,Z6535,Z1393,Z1393⟩,⟨(R u113 Z2531 113),(R Z7279 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3591⟩,⟨⟨(R Z588 u44 44),(R Z5663 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,Z6781,Z1536,Z1536⟩,⟨Z2806,Z7631,Z2806,Z2806⟩,Z3832⟩,⟨⟨(R u15 Z759 15),Z5879,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1852 108),Z6959,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3086,(R Z4868 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4957 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z937,Z6026,Z937,Z937⟩,⟨(R Z1918 u102 102),(R Z6997 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z206 1),(R Z5139 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1260,Z6250,Z1260,Z1260⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z7167 u110 110),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3418⟩,⟨⟨(R u65 Z437 65),(R Z5536 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1440 84),Z6607,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z7384 u110 110),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3647⟩,⟨⟨(R u79 Z657 79),(R Z5720 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z6836,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2932 49),(R Z7684 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4989,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z6066,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2010 104),Z7040,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R (R Z3226 u110 110) u128 128)⟩,⟨⟨Z262,(R Z5163 u102 102),Z262,Z262⟩,⟨Z1298,(R Z6334 u110 110),Z1298,Z1298⟩,⟨(R Z2347 u111 111),Z7216,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3488⟩,⟨⟨Z481,(R (R Z5559 u90 90) u106 106),Z481,Z481⟩,⟨Z1494,Z6714,Z1494,Z1494⟩,⟨(R u113 Z2636 113),Z7441,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3699⟩,⟨⟨Z695,Z5763,Z695,Z695⟩,⟨Z1735,Z6891,Z1735,Z1735⟩,⟨Z2987,(R Z7729 u110 110),Z2987,Z2987⟩,Z4755⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5026 u102 102) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,Z6121,Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z7071,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z309 15),(R Z5455 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z6478 u110 110),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7244 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3538⟩,⟨⟨(R u79 Z539 79),Z5611,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1511 22),Z6742,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7579,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3765⟩,⟨⟨(R u15 Z734 15),(R Z5806 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,Z6920,Z1814,Z1814⟩,⟨(R u63 Z3037 63),(R Z7839 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4827⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5112 u90 90) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1168,Z6182,Z1168,Z1168⟩,⟨(R Z2214 u44 44),Z7119,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3327⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5509 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,Z6547,Z1398,Z1398⟩,⟨(R u113 Z2536 113),Z7295,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨(R u108 Z595 108),(R Z5674 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1549 u90 90),Z6790,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2846 127),Z7637,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3848⟩,⟨⟨(R u15 Z764 15),Z5955,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1857 104),Z6970,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3099,(R (R Z4873 u102 102) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22070 ok22070)
