import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s39686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 882780299661443080) (lf 57349)) (node (lf 16174669969) (lf 1080973869248479267) (lf 129755526299716) (lf 16174669969)) (node (lf 2007261) (lf 1008916274136809512) (lf 2007261) (lf 2007261)) (node (lf 1657395039200723048) (lf 860280996443275272) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944059559947) (lf 3457393) (lf 134149814779916) (lf 15944059559947)) (node (lf 16711622839) (lf 1008885487810969616) (lf 16711622839) (lf 16711622839)) (node (lf 12839492372788972978204) (lf 864791188308672564) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 66528305946681) (lf 122606553071652) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 105564055535644) (lf 1098968476817227812) (lf 14698111115)) (node (lf 56630687948871) (lf 3489988636) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 9150485880549023481910) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 1099000916973879352) (lf 2105595) (lf 2105595))) (node (node (lf 30239724199943) (lf 119857706909748) (lf 828760193877082162) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 1117004865827602460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 9298239982621621616704) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 1044950569250971730) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 8117513223126915891208) (lf 2483101701)) (node (lf 133603213631667) (lf 1008919579315667022) (lf 8707773038774536716358) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 1008926169741606952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 990896930509520904) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3539321) (lf 9002758795676143108132) (lf 5301739535)) (node (lf 8389140539) (lf 864770297587728400) (lf 8389140539) (lf 8389140539)) (node (lf 778319) (lf 927847081589604404) (lf 778319) (lf 778319)) (node (lf 1121531563521933496) (lf 1004418176765280294) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319063) (lf 136352529055772) (lf 7453286337776762372134) (lf 1319063)) (node (lf 7896134315035445444742) (lf 900815587817930780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 8265006138411358617658) (lf 16443547813) (lf 16443547813)) (node (lf 8658067577) (lf 1098986074036666436) (lf 8658067577) (lf 8658067577))) (node (node (lf 31338833174537) (lf 1008913531129298998) (lf 7305793459875714990136) (lf 31338833174537)) (node (lf 121509793849541) (lf 1135043453861691420) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 8855419050058031251528) (lf 15772246187) (lf 15772246187)) (node (lf 3309863) (lf 1099008066416705644) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 9002749775282748817420) (lf 11208417415)) (node (lf 31339772796967) (lf 1135030262339436640) (lf 134153975529546) (lf 31339772796967)) (node (lf 51133398278219) (lf 1008901980485484590) (lf 51133398278219) (lf 51133398278219)) (node (lf 13724936101522781798452) (lf 909832137485139980) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224996691971784712) (lf 89619861667856) (lf 8117396144929766834212) (lf 1224996691971784712)) (node (lf 516143) (lf 8043618164838932889616) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 981896874993221684) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846250203) (lf 1062972119015325738) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 119857706909736) (lf 8707745999584586399782) (lf 4362346525)) (node (lf 12101532526851584983048) (lf 131948911951900) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15503777959) (lf 7527172407557188288576) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 13556768842) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550791339) (lf 1135009371618508858) (lf 9002920936257845018680) (lf 12550791339)) (node (lf 61028197556295) (lf 113254932578344) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726093) (lf 9150566957436944203852) (lf 15906726093) (lf 15906726093)) (node (lf 3162419) (lf 8560027915313891016712) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3342691) (lf 107761535320076) (lf 1138699)) (node (lf 1515577) (lf 963849490866077712) (lf 134155988795496) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8855337970971087274030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130803) (lf 1004400584444756004) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 891802892078989348) (lf 12282159239)) (node (lf 1614019) (lf 8855337954478412857360) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1135026961187029044) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 1062972119552196658) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368227) (lf 1008913530592428078) (lf 8707908129171172032550) (lf 1368227)) (node (lf 50033081278475) (lf 1008911876090232860) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807751456828358694338600) (lf 8043708263219759530048) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227913) (lf 14764728412) (lf 3227913) (lf 3227913))) (node (node (lf 15906152589) (lf 1008911876090257472) (lf 9003074058645175894072) (lf 15906152589)) (node (lf 12470512453668972421186) (lf 1008908577555300392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7449960495) (lf 9298239994716249522262) (lf 7449960495) (lf 7449960495)) (node (lf 3506497) (lf 6789203534629336137736) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 891787498916200456) (lf 548869)) (node (lf 131954281660560) (lf 1135017065582231587) (lf 9002956971651933814852) (lf 131954281660560)) (node (lf 48934106587207) (lf 927853678659469352) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194345) (lf 1004403881100640264) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797105876965343236) (lf 3178869) (lf 8560280119092047478796) (lf 9887797105876965343236)) (node (lf 3959840811) (lf 783705503489703952) (lf 3959840811) (lf 3959840811)) (node (lf 14832853197) (lf 1008906378532012084) (lf 14832853197) (lf 14832853197)) (node (lf 113643749955258445950812216) (lf 1062954526426628132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6241394717) (lf 112161125400604) (lf 9003056033251550101540) (lf 6241394717)) (node (lf 98531217785703672605851654) (lf 109955994943516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 8855355989767643299894) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 13153894463) (lf 2105535) (lf 2105535))) (node (node (lf 100617059360903) (lf 131952334995508) (lf 882803389405626418) (lf 100617059360903)) (node (lf 59928551710789) (lf 981902372551442460) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 8265060189303468556360) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 1099000918718709842) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 1098953083654438920) (lf 4630814725)) (node (lf 133053390676130) (lf 1008923977362178134) (lf 120959567364166) (lf 133053390676130)) (node (lf 999917328870719638) (lf 1117015860944044072) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315731) (lf 1062954524547579912) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 3391869) (lf 6789203550022498926628) (lf 11745239183)) (node (lf 4362510365) (lf 981863889644191760) (lf 4362510365) (lf 4362510365)) (node (lf 1827023) (lf 1080969471201902644) (lf 1827023) (lf 1827023)) (node (lf 8389615707) (lf 1099000915765919782) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269911) (lf 100059182333987) (lf 8560090982201348735014) (lf 1269911)) (node (lf 1646665) (lf 1008901980485435420) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 7527172404258653405242) (lf 7047274567) (lf 7047274567)) (node (lf 8658034801) (lf 13289119814) (lf 8658034801) (lf 8658034801))) (node (node (lf 57728185999397) (lf 864793393975787578) (lf 8117450199120411656248) (lf 57728185999397)) (node (lf 121509793849485) (lf 918829986595848232) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930661) (lf 9150593976835685220424) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457321) (lf 7231754255613330292744) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3318163) (lf 7453232280287582666764) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 1135039060579942512) (lf 14093582418) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 7527091332868290822190) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980549875) (lf 1004418175020449804) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 7305793448880598712356) (lf 9731940489)) (node (lf 1564847) (lf 7379562399781945344016) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1135019264605519924) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 1004403883919212594) (lf 2072701) (lf 2072701))) (node (node (lf 6510092321) (lf 131952334995496) (lf 8117477210822571278374) (lf 6510092321)) (node (lf 110514274869385) (lf 864793387331960860) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243881) (lf 8265042170506912530496) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482761497348356702400) (lf 1004423676739420234) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15772115115) (lf 918839882200645667) (lf 127555697705016) (lf 15772115115)) (node (lf 12322920488879339945998) (lf 131948911951912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517101) (lf 9298167931624653324364) (lf 16980517101) (lf 16980517101)) (node (lf 3424567) (lf 6567788562548890320904) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3260777) (lf 7453376395475658784780) (lf 5033517067)) (node (lf 35737953558569) (lf 1116971880478375952) (lf 1062970465587003480) (lf 35737953558569)) (node (lf 68725987057755) (lf 8043699246124900122670) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577880279) (lf 1004410480049553444) (lf 16577880279) (lf 16577880279))) (node (node (lf 1515671) (lf 1135014318145765392) (lf 909817290588504100) (lf 1515671)) (node (lf 1613893) (lf 8265060158517142978576) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1117024657037197364) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 1004413779926663224) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 29139809902597) (lf 102265520603188) (lf 8560118005998136262698) (lf 29139809902597)) (node (lf 99740291233316286277107722) (lf 918844280247222300) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404873) (lf 9298086860234290741312) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195149) (lf 15570108511) (lf 3195149) (lf 3195149))) (node (node (lf 11142328850567594852390) (lf 1116999922857476160) (lf 891820484265033796) (lf 11142328850567594852390)) (node (lf 14698602707) (lf 900825483422728232) (lf 14698602707) (lf 14698602707)) (node (lf 16175194319) (lf 9150666044325327929434) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 8117369107938839773192) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 8117477194329896861704) (lf 77978150488493595035746308)) (node (lf 63225610018867) (lf 963882483530252364) (lf 1098986069003272260) (lf 63225610018867)) (node (lf 48934106488855) (lf 1117004865827602472) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 1004411577682149384) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940491) (lf 3309941) (lf 6789149506826970382372) (lf 9731940491)) (node (lf 138001260109979) (lf 7600842263873569800208) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980386013) (lf 900822184887795764) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554793) (lf 1004396186532397094) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270351) (lf 113262784528412) (lf 7453250308979743342630) (lf 270351)) (node (lf 127007486189767) (lf 119852807553052) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 9150593966940080570422) (lf 6778560549) (lf 6778560549)) (node (lf 2056383) (lf 945863679390810175) (lf 2056383) (lf 2056383))) (node (node (lf 819750800901554310) (lf 138549404860468) (lf 120958225186866) (lf 819750800901554310)) (node (lf 59928551710733) (lf 1008926169741606940) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 8855365006862502707272) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 129757338239064) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 6125057699778824273932) (lf 4764803079)) (node (lf 3557187621) (lf 1135024766928781398) (lf 9002956972751445442630) (lf 3557187621)) (node (lf 53332287348809) (lf 1135043453861691432) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 1004393985764278284) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 3441023) (lf 8560090981101837107236) (lf 11745222791)) (node (lf 1423172670513905692) (lf 1134986279256490000) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 12987084341976450695256) (lf 963880277192015924) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8255135803) (lf 1004411579963850794) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 105557613084712) (lf 101166210285606) (lf 1237135)) (node (lf 57730333745223) (lf 100059182432284) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 8265060181606887161914) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 122608834773062) (lf 8657969217) (lf 8657969217))) (node (node (lf 10920940896786378440712) (lf 918841538850160698) (lf 108863999754296) (lf 10920940896786378440712)) (node (lf 130305886822541) (lf 1080959575597105192) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 7896134317226884448332) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244331) (lf 6272631650169745866760) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 93467883945996) (lf 9740061023700435124228)) (node (lf 135802102669479) (lf 79167521783824) (lf 14764703832) (lf 135802102669479)) (node (lf 138003542139083) (lf 7379562416274619760686) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549861) (lf 1044957718492545036) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 864770297789153296) (lf 882795692824231972) (lf 5570453523)) (node (lf 12953526433) (lf 8043645186436697161744) (lf 12953526433) (lf 12953526433)) (node (lf 843843) (lf 1135020364117164084) (lf 843843) (lf 843843)) (node (lf 8389566573) (lf 1004411580500721714) (lf 8389566573) (lf 8389566573))) (node (node (lf 15100813457) (lf 138549404860456) (lf 120957419880486) (lf 15100813457)) (node (lf 110514207752328) (lf 1080966172666970140) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731139051561) (lf 7600977398250670227520) (lf 57731139051561) (lf 57731139051561)) (node (lf 3219847) (lf 1099000918181838922) (lf 3219847) (lf 3219847))) (node (node (lf 1400997) (lf 927847087293972544) (lf 1044936275599753272) (lf 1400997)) (node (lf 999912930287337614) (lf 900819985864507432) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906676941) (lf 9150593980134220103758) (lf 15906676941) (lf 15906676941)) (node (lf 3211577) (lf 8117315064743311228936) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13624254603) (lf 3244397) (lf 111060070252556) (lf 13624254603)) (node (lf 66524816023605) (lf 819734300642836496) (lf 9003056064037875679324) (lf 66524816023605)) (node (lf 68725718605853) (lf 9150512897748741242926) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577650871) (lf 1004413778584485924) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515657) (lf 95668450738204) (lf 120957285662756) (lf 1515657)) (node (lf 11953940559313576148996) (lf 9150566924451595370512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 8855274924974350483510) (lf 1925315) (lf 1925315)) (node (lf 1153060609204256988) (lf 105015709204536) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10773348921001831055364) (lf 107215269134388) (lf 111062083518506) (lf 10773348921001831055364)) (node (lf 113813212455051) (lf 1080973869248479260) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899593) (lf 8265123235300205346880) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375377) (lf 15839518828) (lf 3375377) (lf 3375377))) (node (node (lf 11745452175) (lf 1135014321366990912) (lf 7748542345840383574084) (lf 11745452175)) (node (lf 14832787653) (lf 981890277923356712) (lf 14832787653) (lf 14832787653)) (node (lf 16040911055) (lf 9298240000213807661152) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 101164197019656) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 127552476479496) (lf 1335435)) (node (lf 92484965266054652776169490) (lf 1080976073842098252) (lf 9003056050843736145988) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151174) (lf 1135020364117164072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679219) (lf 14966390792) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 3424633) (lf 747687704002871332) (lf 1171471)) (node (lf 1126004372998013082) (lf 8855220860888101011472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1116994970222805044) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1004411579695415334) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 516111) (lf 123158389325852) (lf 8707628905994274553894) (lf 516111)) (node (lf 127007083520135) (lf 138546786926620) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 7379562422871689527354) (lf 15638241445) (lf 15638241445)) (node (lf 1958079) (lf 122608700555332) (lf 1958079) (lf 1958079))) (node (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 990889780731117618) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 1117015860944044060) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 8265105225299742343240) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 1099000919389798492) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 90169349013516) (lf 11208302727)) (node (lf 7852204085) (lf 1080987066810892384) (lf 13556711498) (lf 7852204085)) (node (lf 1549291054346977352) (lf 900815587817979950) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13724936103172250681444) (lf 1004410478438940684) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035172900632860393480) (lf 10939293736) (lf 7453313358275015016484) (lf 10035172900632860393480)) (node (lf 1423205656265392156) (lf 8264961079325340647440) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 12987084341976450662432) (lf 1117002666804314164) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599003) (lf 1004418177033715754) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826959) (lf 109964249595944) (lf 8707691956389057855526) (lf 1826959)) (node (lf 48933166948361) (lf 112155286732828) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 8855401027962940342330) (lf 16040911047) (lf 16040911047)) (node (lf 17249050849) (lf 1062972120894373958) (lf 17249050849) (lf 17249050849))) (node (node (lf 10994736881380318601250) (lf 981886984287633466) (lf 111063023042616) (lf 10994736881380318601250)) (node (lf 1062970472097464460) (lf 102258474123304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 8265105227498765598796) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 7305649318299359805448) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9731907719) (lf 3162467) (lf 828739303156154380) (lf 9731907719)) (node (lf 9076653869361651925158) (lf 837748699420655632) (lf 127558113624156) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 9150449847353957941294) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121147479) (lf 1004393987374891044) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 9002893903664964468772) (lf 5838921751)) (node (lf 565315) (lf 9298023783451228373008) (lf 565315) (lf 565315)) (node (lf 876579) (lf 1135024762163740724) (lf 876579) (lf 876579)) (node (lf 139105067245805) (lf 1004418177570586674) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 319523) (lf 837765199141748782) (lf 1044926379995103270) (lf 319523)) (node (lf 127556839309448) (lf 918839882200645660) (lf 127556839309448) (lf 127556839309448)) (node (lf 66527500509225) (lf 8855355995265201438784) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326211) (lf 1564760) (lf 3326211) (lf 3326211))) (node (node (lf 15906201741) (lf 981890282822516800) (lf 8707854095871248138296) (lf 15906201741)) (node (lf 1728595) (lf 1135007169977434152) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 9150566962934502342742) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 6789167505832317108232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 9395961868) (lf 13624369291)) (node (lf 11511308765289750364200) (lf 918813493921382416) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718491165) (lf 9150593962542034059310) (lf 68725718491165) (lf 68725718491165)) (node (lf 66528440295513) (lf 945860936114782244) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959660571) (lf 100066497314844) (lf 945846087607533604) (lf 3959660571)) (node (lf 15369609413) (lf 9150666003643397701648) (lf 15369609413) (lf 15369609413)) (node (lf 1597603) (lf 7600923349557583544374) (lf 1597603) (lf 1597603)) (node (lf 1007735) (lf 1044936275599810616) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 112163272884276) (lf 134151828045866) (lf 1368103)) (node (lf 120410416439435) (lf 963882476215304220) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110461640) (lf 8855446067257749012544) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522833) (lf 115455096979538) (lf 3522833) (lf 3522833))) (node (node (lf 1581231) (lf 963880284506996808) (lf 115461874925636) (lf 1581231)) (node (lf 1728709) (lf 1135012667535654952) (lf 1728709) (lf 1728709)) (node (lf 1974385) (lf 1004379691844468744) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 8707691939896383438856) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8707745983091911983112) (lf 90117)) (node (lf 1581201) (lf 1080973869248479299) (lf 134153572876356) (lf 1581201)) (node (lf 2007237) (lf 1080973869248479272) (lf 2007237) (lf 2007237)) (node (lf 1657395039200706664) (lf 860285394489851912) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42332338626571) (lf 3482023) (lf 8707809035685718540300) (lf 42332338626571)) (node (lf 16711688377) (lf 1080943082922639376) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 900819985864507444) (lf 15101305051) (lf 15101305051)) (node (lf 66527500640313) (lf 990896932388569124) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 107215269134364) (lf 8560280132286187012132) (lf 14698373275)) (node (lf 47834057990151) (lf 100059182333980) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 9298059833138968330294) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 891820491177246788) (lf 2105591) (lf 2105591))) (node (node (lf 88859811084653856798556166) (lf 119859854393396) (lf 8560118010396182773810) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 1135019264605519900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976939) (lf 9298276011418640646208) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 1062964968028889170) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 990866690986934280) (lf 4630585349)) (node (lf 102266796662946) (lf 1117005970372755534) (lf 9002920943954426413126) (lf 102266796662946)) (node (lf 135804116164807) (lf 1080983764853276712) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 1004423672310235144) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 3187075) (lf 6789167521225479897124) (lf 5301985295)) (node (lf 3959857181) (lf 900799095143563280) (lf 3959857181) (lf 3959857181)) (node (lf 1843423) (lf 963875879145439284) (lf 1843423) (lf 1843423)) (node (lf 1153058410315186360) (lf 122606687289382) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319055) (lf 138549404860444) (lf 97867675353126) (lf 1319055)) (node (lf 8486430125394151096454) (lf 918829986595848220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 8855301948771138011194) (lf 15369543845) (lf 15369543845)) (node (lf 8658067569) (lf 1099000917779185732) (lf 8658067569) (lf 8658067569))) (node (node (lf 57728185999399) (lf 1080963977066709046) (lf 7453367412465659838520) (lf 57728185999399)) (node (lf 130305886871749) (lf 95661001654312) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 9150566955237920948296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326247) (lf 6051162634893771505672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 6272640659568023879692) (lf 13355901063)) (node (lf 65424767508519) (lf 1135030264486920288) (lf 8707809069770579001418) (lf 65424767508519)) (node (lf 67626206978123) (lf 1080959575597154350) (lf 67626206978123) (lf 67626206978123)) (node (lf 13724936103172250566708) (lf 12818939916) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224996691971768328) (lf 89619861766160) (lf 8560118002699601379364) (lf 1224996691971768328)) (node (lf 1581247) (lf 8264979093723850162192) (lf 1581247) (lf 1581247)) (node (lf 140752589668512) (lf 1008918473160097844) (lf 140752589668512) (lf 140752589668512)) (node (lf 16846250171) (lf 1098983323848310826) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830173) (lf 119852807774248) (lf 9002893904764476096550) (lf 6509830173)) (node (lf 12101532535098123534344) (lf 136347495333916) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9076870068535266164902) (lf 7600959383852160712768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 14966931530) (lf 17248952545) (lf 17248952545))) (node (node (lf 11745452171) (lf 900825483422728227) (lf 115461069619256) (lf 11745452171)) (node (lf 43435743043599) (lf 117653515960360) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 9298140910026889052236) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227955) (lf 8707601867903835865096) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3178857) (lf 7748515293456293724172) (lf 1812045835)) (node (lf 35737953558581) (lf 981863889643995152) (lf 134156257230956) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 9298059828740921819182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 860288694903832612) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 1008913528579162128) (lf 9002902910864219226148) (lf 14429642887)) (node (lf 1630403) (lf 9150485859658302554128) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1080987063388209204) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 1099000916571226162) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1400995) (lf 1116999921649516590) (lf 9003056034351061729318) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 1080969471201902620) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487591464) (lf 8265069192104676802624) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293449) (lf 14967079004) (lf 3293449) (lf 3293449))) (node (node (lf 129753781928076) (lf 1008913531800387648) (lf 7453376426261984362564) (lf 129753781928076)) (node (lf 12470404365078690807826) (lf 1080966172666970152) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7449731119) (lf 9298276023513268551766) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 7231925392399170682888) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 8707754990291166740488) (lf 90119)) (node (lf 1466419) (lf 1135017065582231619) (lf 990899676335767620) (lf 1466419)) (node (lf 65426915254355) (lf 963882476215304232) (lf 65426915254355) (lf 65426915254355)) (node (lf 16175177961) (lf 882810539452432392) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797112474236461066) (lf 3195253) (lf 8707908114877520871436) (lf 9887797112474236461066)) (node (lf 8254873643) (lf 7084333429808762830864) (lf 8254873643) (lf 8254873643)) (node (lf 16980353243) (lf 1080963973643681844) (lf 16980353243) (lf 16980353243)) (node (lf 113643491687329514818043960) (lf 1062972118612672548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6241361933) (lf 112155286855708) (lf 9003074047650059616292) (lf 6241361933)) (node (lf 98531217821732469624815622) (lf 112155286634524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 9150503894947532996662) (lf 7315693605) (lf 7315693605)) (node (lf 2056439) (lf 13154902084) (lf 2056439) (lf 2056439))) (node (node (lf 127005875364007) (lf 131954482479156) (lf 108863597101106) (lf 127005875364007)) (node (lf 42336231399437) (lf 1008923970718318620) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 8855355999663247949896) (lf 7449960491) (lf 7449960491)) (node (lf 3490079) (lf 122610311200856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3424599) (lf 8560280116893024223240) (lf 1105927)) (node (lf 3825639475) (lf 1080981571400237142) (lf 127556637229126) (lf 3825639475)) (node (lf 1108007568553951382) (lf 1135030259721961512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315699) (lf 1098983321566609416) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 3416479) (lf 97867541135396) (lf 13892722831)) (node (lf 8389140533) (lf 1008885487811067920) (lf 8389140533) (lf 8389140533)) (node (lf 1843297) (lf 1116998268757737524) (lf 1843297) (lf 1843297)) (node (lf 8389615675) (lf 1004400584847409194) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269903) (lf 102265520603176) (lf 8707664934791293583398) (lf 1269903)) (node (lf 48933166964805) (lf 1080959575597105180) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 8855337977568157040698) (lf 7047274535) (lf 7047274535)) (node (lf 8658034785) (lf 13288333382) (lf 8658034785) (lf 8658034785))) (node (node (lf 57727112224777) (lf 878307492936286266) (lf 8560172056890246201400) (lf 57727112224777)) (node (lf 130305886871693) (lf 927837185984806952) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 9298167929425630068808) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506473) (lf 76974940848136) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541129293831) (lf 3375457) (lf 91268860657676) (lf 22541129293831)) (node (lf 101717107957927) (lf 1135043456478969976) (lf 120960372670546) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 7379535394676855488558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104933028069) (lf 76971720040460) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715085) (lf 837759150552727568) (lf 7453367401470543560740) (lf 10805715085)) (node (lf 1581121) (lf 7527136352371890192400) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 963883575726948404) (lf 827459) (lf 827459)) (node (lf 8389615733) (lf 882810542271004722) (lf 8389615733) (lf 8389615733))) (node (node (lf 1319057) (lf 136347495235619) (lf 8707773021182350671910) (lf 1319057)) (node (lf 128106595147913) (lf 900822184887795740) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 8855337980866691924032) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 1044946177043005514) (lf 3162371) (lf 3162371))) (node (node (lf 15771984011) (lf 918839888039215168) (lf 129754720993336) (lf 15771984011)) (node (lf 12322920488879339913230) (lf 136347495333928) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177933) (lf 9150666036628746534988) (lf 16175177933) (lf 16175177933)) (node (lf 3473719) (lf 6789149491433807593480) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 108861046964236) (lf 9597722763)) (node (lf 66524816023607) (lf 1134986279256293392) (lf 1098999263142838360) (lf 66524816023607)) (node (lf 53332555816989) (lf 8265060175009817395246) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880247) (lf 891817740586237988) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 2684641308) (lf 8117477209723059650596) (lf 12416376969)) (node (lf 11953940561512800755778) (lf 9150503874056812068880) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892547) (lf 1135039055815114804) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975708) (lf 12819300408) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 55528894308389) (lf 107214866432052) (lf 107763548586026) (lf 55528894308389)) (node (lf 99740291233317385788735498) (lf 963880277192015900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 8855401031261475225664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244301) (lf 15571083368) (lf 3244301) (lf 3244301))) (node (node (lf 11142328850567594852366) (lf 1135012667535654947) (lf 8707755023276515573828) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 918839882200645672) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 9298239996915272777818) (lf 16175194287) (lf 16175194287)) (node (lf 3227973) (lf 8560090965708674318344) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 115457848393736) (lf 1138823)) (node (lf 63225878454323) (lf 981896882039767116) (lf 8560280149878373056580) (lf 63225878454323)) (node (lf 65426915254295) (lf 1135019264605519912) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 909832137216704520) (lf 1990771) (lf 1990771))) (node (node (lf 13758472331) (lf 3342709) (lf 7231871364596804927524) (lf 13758472331)) (node (lf 855786745484361882) (lf 7895990169053459496976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218701) (lf 918836583665713204) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775456441) (lf 1004400584578973734) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221207) (lf 117660831105052) (lf 93469628776486) (lf 221207)) (node (lf 113812943986823) (lf 123151745089564) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906709733) (lf 9298167919530025418806) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 945863680263340100) (lf 2023663) (lf 2023663))) (node (node (lf 1035927981531652258) (lf 138551552344116) (lf 127555295051826) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 1080983764853276700) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 9150512912042392404040) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 134153237332056) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3293529) (lf 7231862344203410636812) (lf 4765048839)) (node (lf 7852171315) (lf 1008926176385433690) (lf 1044943972181147718) (lf 7852171315)) (node (lf 66526963769431) (lf 819750793317351470) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306159669) (lf 860280996711710732) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892706439) (lf 3473791) (lf 9002812838871671652388) (lf 13892706439)) (node (lf 1423205656265441332) (lf 7084369458605781860368) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 12986944728738600517664) (lf 981894675969933364) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114248065300118170422165562) (lf 1004413778987139114) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1564823) (lf 107215269134376) (lf 828753596807315494) (lf 1564823)) (node (lf 48933166964745) (lf 102258474123292) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 8855355991966666555450) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 1004423676470984774) (lf 8657838145) (lf 8657838145))) (node (node (lf 10920940896786378424328) (lf 927843788759089210) (lf 891813887195267128) (lf 10920940896786378424328)) (node (lf 1062970472097464516) (lf 1116988373152940072) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788193594314408012) (lf 8265069198701746569292) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309867) (lf 6567779555349635563528) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 6789203536828359393292) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 783705503086903312) (lf 15570108504) (lf 100617327796375)) (node (lf 121510733373595) (lf 7527136368864564609070) (lf 121510733373595) (lf 121510733373595)) (node (lf 1135043461982863588) (lf 1062954524816015372) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10109185075051814371347) (lf 878307490117713936) (lf 8117450188125295378468) (lf 10109185075051814371347)) (node (lf 17248559289) (lf 8265006115321614434320) (lf 17248559289) (lf 17248559289)) (node (lf 843811) (lf 981902372551442484) (lf 843811) (lf 843811)) (node (lf 8389566557) (lf 1004413779524010034) (lf 8389566557) (lf 8389566557))) (node (node (lf 15101075617) (lf 138546787147816) (lf 127554489745446) (lf 15101075617)) (node (lf 1044945627757707400) (lf 1116994970222805020) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 7896125303430559924288) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 14094426194) (lf 3285391) (lf 3285391))) (node (node (lf 1400973) (lf 927848738507571264) (lf 1062950674377670712) (lf 1400973)) (node (lf 1071978770998050958) (lf 918834384642424872) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484301) (lf 9298167932724164952142) (lf 16980484301) (lf 16980484301)) (node (lf 3277113) (lf 8560036922513145774088) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476787339) (lf 3260781) (lf 7748542315054057996300) (lf 11476787339)) (node (lf 66524279119913) (lf 837748699420753936) (lf 9003074085033454960744) (lf 66524279119913)) (node (lf 68725987057741) (lf 9150548926545760272430) (lf 68725987057741) (lf 68725987057741)) (node (lf 9150697582724241866934) (lf 12819136548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458889) (lf 107214061027356) (lf 127554355527716) (lf 12416458889)) (node (lf 11953940561512599404548) (lf 8855446040869469945872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 9297996782744185028662) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 122607895248952) (lf 1056891) (lf 1056891))) (node (node (lf 88255274414891845003001860) (lf 109955995041827) (lf 11409227818) (lf 88255274414891845003001860)) (node (lf 129207314784459) (lf 1117002666804314140) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 8855419045659984740416) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440913) (lf 16376127604) (lf 3440913) (lf 3440913))) (node (node (lf 16040452267) (lf 918844288233209928) (lf 909834882774548548) (lf 16040452267)) (node (lf 16443482323) (lf 1008911876090232872) (lf 16443482323) (lf 16443482323)) (node (lf 16040911023) (lf 9298276029010826690656) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 828737104132898824) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 129751499767816) (lf 1597579)) (node (lf 92487031319406406334308386) (lf 1117004870861127756) (lf 9003074065242245660740) (lf 92487031319406406334308386)) (node (lf 103366625961301253300994070) (lf 1008923970718318632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7718199347) (lf 945860934235734024) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 3449251) (lf 8117315080136474017828) (lf 1140973579)) (node (lf 9224227823600260169882) (lf 9150368766067990708240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1135009369000722484) (lf 794719) (lf 794719)) (node (lf 1153058410315284712) (lf 1004413778718703654) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778255) (lf 131952334995484) (lf 9002776811174164250662) (lf 778255)) (node (lf 127008023109831) (lf 95661001654300) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 7527136375461634375738) (lf 16443613413) (lf 16443613413)) (node (lf 1827007) (lf 1004423676336767044) (lf 1827007) (lf 1827007))) (node (node (lf 31338833174565) (lf 900827140072210486) (lf 1044932977064869938) (lf 31338833174565)) (node (lf 12249124504285601153092) (lf 1135030259721961500) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 9150548940839411433544) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 1062977068226936936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 7748371178268217606156) (lf 13355786375)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 120959835799626) (lf 64325255864357)) (node (lf 1549304248956297302) (lf 918829986595897390) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 112434676557187077582389300) (lf 891789696731439116) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035172900632860393480) (lf 109964249595939) (lf 101166076067876) (lf 10035172900632860393480)) (node (lf 532543) (lf 9150404794865009737744) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 1135017065582231604) (lf 140752589668572) (lf 140752589668572)) (node (lf 16980598971) (lf 122606955724842) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627507527822) (lf 112155286855720) (lf 9002839861568947552294) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 113254932578332) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 9150593969139103825978) (lf 16040911015) (lf 16040911015)) (node (lf 17249050817) (lf 1098987173548294214) (lf 17249050817) (lf 17249050817))) (node (node (lf 10994736874783047434250) (lf 1008908582051905594) (lf 909828285704781880) (lf 10994736874783047434250)) (node (lf 8707854107422429315212) (lf 105557411659816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177963) (lf 8855401037858544992332) (lf 16175177963) (lf 16175177963)) (node (lf 3457327) (lf 90169080578056) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490004103) (lf 3195235) (lf 8560117989505461846028) (lf 13490004103)) (node (lf 9076653869361651925142) (lf 864770297587531792) (lf 129757136912476) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 9298023799943902789678) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 860280998322323492) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237127) (lf 927848735286345744) (lf 7453376408669798318116) (lf 1237127)) (node (lf 581699) (lf 7527172381168909221904) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1008926169741606964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 122607492595762) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 352291) (lf 878307492130979886) (lf 8560280133385698639910) (lf 352291)) (node (lf 1663051) (lf 927847081589604380) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 9150503900445091135552) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 778328) (lf 3350935) (lf 3350935))) (node (node (lf 1351821) (lf 981891934036115520) (lf 9003002001051137835064) (lf 1351821)) (node (lf 63228026216531) (lf 864793387331960872) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211047) (lf 9298140915524447191126) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 93467615510536) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624500363) (lf 3375473) (lf 120955675049996) (lf 13624500363)) (node (lf 11511308769138242388008) (lf 927820693310341136) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12839492374438441861196) (lf 9298167915131978907694) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926621122617) (lf 945846088077295652) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107144219) (lf 102265520603164) (lf 9002956954059747770404) (lf 6107144219)) (node (lf 1026932878649893058) (lf 9298239956233342550032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 8265006136212335362102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 1062954527768805432) (lf 1007727) (lf 1007727))) (node (node (lf 30239724216359) (lf 113260637044788) (lf 990885382684606506) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 981896874993221660) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117020816129425608) (lf 9150593972437638709312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391763) (lf 122609640079442) (lf 3391763) (lf 3391763))) (node (node (lf 1433745) (lf 981894683016511560) (lf 13154058308) (lf 1433745)) (node (lf 2007251) (lf 918844280247222312) (lf 2007251) (lf 2007251)) (node (lf 13577380161132323242088) (lf 860277697908342792) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 9002839845076273135624) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 9002893888271801679880) (lf 155653)) (node (lf 1974465) (lf 1117002669690388552) (lf 945863679793578052) (lf 1974465)) (node (lf 134155184259268) (lf 1117002666804314152) (lf 134155184259268) (lf 134155184259268)) (node (lf 132507192107241) (lf 1004400582565707784) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559941) (lf 3506545) (lf 9002956940865608237068) (lf 15944059559941)) (node (lf 136352328261814) (lf 1116971880478474256) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890977997) (lf 918834384642424884) (lf 123709890977997) (lf 123709890977997)) (node (lf 113643749955258445950943320) (lf 1004423674189283364) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119859250946186) (lf 109964249595932) (lf 9003001990056021557284) (lf 119859250946186)) (node (lf 98531217821735768226848834) (lf 102258474024988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 7600977392753112088630) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 1004411581708681284) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120682653817520134) (lf 123156241842228) (lf 9002839868166017318962) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1117005965339246620) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 7896125307828606435400) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 1062972121699680338) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 1044909887320686600) (lf 2483134469)) (node (lf 1089973376620322978) (lf 981902379597906006) (lf 115462009143366) (lf 1089973376620322978)) (node (lf 135804116066455) (lf 1135026961187029032) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1044940126038065160) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 3219847) (lf 93469494558756) (lf 9731956875)) (node (lf 8389091381) (lf 918813493921480720) (lf 8389091381) (lf 8389091381)) (node (lf 1827035) (lf 981890277923356724) (lf 1827035) (lf 1827035)) (node (lf 1153058410180968632) (lf 1004423674323501094) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564833) (lf 138551552344092) (lf 801731999043043366) (lf 1564833)) (node (lf 8486466154191170060422) (lf 927837185984806940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 9150449853951027707962) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067553) (lf 909835989198389318) (lf 8658067553) (lf 8658067553))) (node (node (lf 57727112241161) (lf 1116999922186387510) (lf 107764488110136) (lf 57727112241161)) (node (lf 112713566560397) (lf 864786790262095912) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 9298140907827865796680) (lf 1941613) (lf 1941613)) (node (lf 3375401) (lf 6124949611188743929864) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 6789149493632830849036) (lf 13356032135)) (node (lf 93696104730989123407855654) (lf 1117024662070427760) (lf 9002956974950468698186) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 1116988373152989230) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104933028083) (lf 9396019212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956877) (lf 107212047810576) (lf 8707691955289546227748) (lf 9731956877)) (node (lf 1564859) (lf 8855274904083629555728) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 1080976068271767604) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 1099000916034355242) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346513) (lf 123156241842216) (lf 108862791794726) (lf 4362346513)) (node (lf 12101532535098123517960) (lf 138546787024924) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1908841) (lf 7896107289032050409536) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 1004418179181199434) (lf 17248952513) (lf 17248952513))) (node (node (lf 15772016811) (lf 900825483422752832) (lf 12348751928) (lf 15772016811)) (node (lf 12322920488879339946054) (lf 119852807651368) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175177957) (lf 8855446073854818779212) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 9002749773083725561864) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 882782498684698636) (lf 2885787659)) (node (lf 31339772813353) (lf 1008885487810871312) (lf 990907372917162066) (lf 31339772813353)) (node (lf 1810525) (lf 7600977388355065577518) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 1004403882979688484) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 111061680865316) (lf 14429905047)) (node (lf 1663171) (lf 9298059812248247402512) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1117015860944044084) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 1004410481391730744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1466531) (lf 1135002774548742190) (lf 101166478721066) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 1116998268757737500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205353373736) (lf 8855365002464456196160) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326217) (lf 15570108479) (lf 3326217) (lf 3326217))) (node (node (lf 1433647) (lf 1080969474624847936) (lf 108864805060676) (lf 1433647)) (node (lf 12470512451469747699730) (lf 1116994970222805032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194347) (lf 9150593986731289870426) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 97865662087176) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 111059801817096) (lf 155655)) (node (lf 32439284441139) (lf 1135017070347386952) (lf 1044942872669519940) (lf 32439284441139)) (node (lf 48934106587159) (lf 1008918473160097832) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248952557) (lf 1004410478170505224) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474035109892) (lf 3228021) (lf 6272640672762163413028) (lf 9887797112474035109892)) (node (lf 102816351084699) (lf 7379481334988652527632) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 1135007169977434164) (lf 139103053766861) (lf 139103053766861)) (node (lf 113643749955258445145505848) (lf 1098983323445657636) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164982626875817996) (lf 112163272884252) (lf 6789167522324991524902) (lf 10478164982626875817996)) (node (lf 98531217821735768159698950) (lf 113254932480028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 9150512902146787754038) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 13154115652) (lf 2056431) (lf 2056431))) (node (node (lf 127005338427527) (lf 136350381572148) (lf 9002902918560800620594) (lf 127005338427527)) (node (lf 59929625469003) (lf 1117010363385823260) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266891) (lf 9150503904843137646664) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 127556167467096) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 8707908112678497615880) (lf 1543577607)) (node (lf 31339638579237) (lf 1117010366271782998) (lf 129755660517446) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 1117024657037197352) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 1099000913752653832) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 3359103) (lf 801730899531415588) (lf 11745222795)) (node (lf 8389140509) (lf 1080943082922737680) (lf 8389140509) (lf 8389140509)) (node (lf 70925010313305) (lf 1135012667535654964) (lf 70925010313305) (lf 70925010313305)) (node (lf 8255332443) (lf 1004410480452206634) (lf 8255332443) (lf 8255332443))) (node (node (lf 1564827) (lf 105557411561507) (lf 9002812839971183280166) (lf 1564827)) (node (lf 57729259987013) (lf 1116988373152940060) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 9150485882748046737466) (lf 7449927751) (lf 7449927751)) (node (lf 8658034753) (lf 14966898758) (lf 8658034753) (lf 8658034753))) (node (node (lf 57728185999369) (lf 900822190994817082) (lf 8707746009480191049784) (lf 57728185999369)) (node (lf 130306960629957) (lf 981880382318559272) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 9298239987019668127816) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162411) (lf 8559919828922833928200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 8117315066942334484492) (lf 22541129293829)) (node (lf 101717107957911) (lf 1135043453861691459) (lf 127557442535506) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 8264979110216524578862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980582645) (lf 122604942458892) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 864770297587589136) (lf 107763145932836) (lf 720655664502898824)) (node (lf 8657575993) (lf 7600923328666862616592) (lf 8657575993) (lf 8657575993)) (node (lf 876647) (lf 1008919572671742004) (lf 876647) (lf 876647)) (node (lf 68727732019293) (lf 1004410480989077554) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1581217) (lf 136347495456808) (lf 115459861659686) (lf 1581217)) (node (lf 128106595131529) (lf 918836583665713180) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 9150485886046581620800) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 1062960575552520266) (lf 3187075) (lf 3187075))) (node (node (lf 102816082649227) (lf 918839882200670272) (lf 134152767569976) (lf 102816082649227)) (node (lf 113813078204559) (lf 138546787024936) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590605) (lf 9298276018015710412876) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506487) (lf 91268592222216) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10403029131) (lf 3178861) (lf 8707754992490189996044) (lf 10403029131)) (node (lf 66524279136297) (lf 783705503087001616) (lf 1062977062656868440) (lf 66524279136297)) (node (lf 68725718605901) (lf 8855355985369596788782) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577781975) (lf 1004411579561197604) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319049) (lf 10939072540) (lf 115459727441956) (lf 1319049)) (node (lf 11953832472922519257092) (lf 8265069165716397735952) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892515) (lf 1135043453861691444) (lf 1892515) (lf 1892515)) (node (lf 1153060609606910172) (lf 14966784056) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10773132748219717271556) (lf 105557411659811) (lf 882798991359115306) (lf 10773132748219717271556)) (node (lf 120410416455883) (lf 981894675969933340) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 9150548936441364922432) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293453) (lf 15839256684) (lf 3293453) (lf 3293453))) (node (node (lf 11142328850567594819598) (lf 1135012670153392192) (lf 9002902928456405270596) (lf 11142328850567594819598)) (node (lf 16309248211) (lf 927847081589604392) (lf 16309248211) (lf 16309248211)) (node (lf 16040943823) (lf 9298276025712291807322) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 9002812823478508863496) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 9127526408) (lf 1335431)) (node (lf 63225610002451) (lf 1008918479804039244) (lf 8707854102468317904964) (lf 63225610002451)) (node (lf 65426781003847) (lf 963883575726948392) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 12818907144) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758505101) (lf 3252619) (lf 7453232293481722200100) (lf 13758505101)) (node (lf 1126004372998078634) (lf 8043564121643404345360) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 1008908577555300404) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 1004403883113906214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221199) (lf 119859854393372) (lf 8117333095634495160358) (lf 221199)) (node (lf 127008023060679) (lf 131948911853596) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9150666024534118629430) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 1004418178778546244) (lf 2023647) (lf 2023647))) (node (node (lf 1035923583015338118) (lf 837769597188259894) (lf 134152364916786) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 1117012562409111580) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 9298086864632337252424) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 134155384815704) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 7305649320498383061004) (lf 9597689991)) (node (lf 64324987412517) (lf 1117012567442522202) (lf 1062958370959065158) (lf 64324987412517)) (node (lf 66526426882121) (lf 837765192095268910) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867061) (lf 860285394758287372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 3506559) (lf 7231952429390097743908) (lf 13892968591)) (node (lf 1423205656265441308) (lf 7527091316375616405520) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 106390194929471084095537184) (lf 1008916274136809524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599027) (lf 11409285162) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826967) (lf 109955994943523) (lf 8117396146029278461990) (lf 1826967)) (node (lf 57729259986953) (lf 105557411659804) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9150503897146556252218) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 1044943978019749958) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400875) (lf 963872585778118714) (lf 8560181064089500958776) (lf 1400875)) (node (lf 990904631520952460) (lf 1135002771930857512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788191944845590604) (lf 9150512914241415659596) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326251) (lf 6789140484234552836104) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 97865930522636) (lf 79791760605864921497911300)) (node (lf 135801968418983) (lf 79168327090192) (lf 15838576728) (lf 135801968418983)) (node (lf 138003407855819) (lf 7600923345159537033262) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023543) (lf 1098983321835044876) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 918823943845543952) (lf 8560172045895129923620) (lf 1237015)) (node (lf 1153027620231119008) (lf 8855301925681393827856) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 1008923970718318644) (lf 942187) (lf 942187)) (node (lf 8389501021) (lf 12819251250) (lf 8389501021) (lf 8389501021))) (node (node (lf 1335331) (lf 95668450787374) (lf 129753513033766) (lf 1335331)) (node (lf 1044945627757707400) (lf 1135009369000722460) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642281) (lf 8043699256020504772672) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293443) (lf 14093639762) (lf 3293443) (lf 3293443))) (node (node (lf 1941675) (lf 963875884313002048) (lf 1098979471933505592) (lf 1941675)) (node (lf 1071978770998018190) (lf 1008906378532012072) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167116) (lf 9298276019115222040654) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3277117) (lf 8707610875103090622472) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 909804096448970764) (lf 13624270987)) (node (lf 66524816023593) (lf 864770297587630096) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555702301) (lf 9150566940944269787182) (lf 53332555702301) (lf 53332555702301)) (node (lf 2039929) (lf 11006631972) (lf 2039929) (lf 2039929))) (node (node (lf 101165808402568) (lf 10939170844) (lf 129753378816036) (lf 101165808402568)) (node (lf 13758963909) (lf 9150593946049359642640) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 7379562420672666271798) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 1004423675531460664) (lf 1056887) (lf 1056887))) (node (node (lf 10773348927598900822020) (lf 109955995164724) (lf 120957688315946) (lf 10773348927598900822020)) (node (lf 120410282221707) (lf 1135017065582231580) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052579048063176) (lf 9150566950839874437184) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457297) (lf 16375513183) (lf 3457297) (lf 3457297))) (node (node (lf 16040452263) (lf 927851487487967304) (lf 8560199085085080240196) (lf 16040452263)) (node (lf 1810643) (lf 1080969471201902632) (lf 1810643) (lf 1810643)) (node (lf 16040714415) (lf 9298276037806919712880) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 8117396129536604045320) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 106663500660870) (lf 3539279) (lf 134149546344456) (lf 106663500660870)) (node (lf 92487031301390908245950482) (lf 1135019269370642508) (lf 111063962566726) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 1117010363385823272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 1004418174752014344) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 3473785) (lf 8560036937906308562980) (lf 1140973575)) (node (lf 4362559541) (lf 9297942718657935556624) (lf 4362559541) (lf 4362559541)) (node (lf 778331) (lf 900825483422728244) (lf 778331) (lf 778331)) (node (lf 9445854497302812360888) (lf 12819152934) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614215221262) (lf 131954482479132) (lf 6789203551122010554406) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 819750793317302300) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 7600923351756606799930) (lf 15906676933) (lf 15906676933)) (node (lf 9445859000902036996286) (lf 1044942878508122180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 22542605918217) (lf 918841538581725238) (lf 9003001997752602951730) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 1117024657037197340) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846250187) (lf 9298122893429356281928) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 1099005865245966440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 8117306059743079727116) (lf 11208351879)) (node (lf 7852171301) (lf 1117015863829921888) (lf 127556905664586) (lf 7852171301)) (node (lf 1549304248486510664) (lf 927837185984856110) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 13724936103172250681396) (lf 891817738975625228) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1224988445433233416) (lf 89619861569552) (lf 7748461263454904713252) (lf 1224988445433233416)) (node (lf 516155) (lf 7084387473004291375120) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 927853678659469364) (lf 123709958095008) (lf 123709958095008)) (node (lf 16846315739) (lf 1004423674591936554) (lf 16846315739) (lf 16846315739))) (node (node (lf 1318945) (lf 113254932701224) (lf 107763280150566) (lf 1318945)) (node (lf 57730333745161) (lf 119852807651356) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 9298167921729048674362) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 1099000917913403462) (lf 17249018097) (lf 17249018097))) (node (node (lf 10994736881380117200906) (lf 1008913531397734458) (lf 8117477220718175928376) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 109955995041832) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 9150548943038434689100) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 738665111585325064) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13490069641) (lf 3228003) (lf 9002839847275296391180) (lf 13490069641)) (node (lf 9076653869361651826838) (lf 900799095143366672) (lf 134155183489116) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 7527172397661583638574) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986896951) (lf 1004396186398179364) (lf 7986896951) (lf 7986896951))) (node (node (lf 1499287) (lf 963877532305375248) (lf 108862657576996) (lf 1499287)) (node (lf 614467) (lf 7896107262643771342864) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1080983764853276724) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 1004423675128807474) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 417827) (lf 918841538044854318) (lf 8707854085975643488294) (lf 417827)) (node (lf 50033081294923) (lf 963875879145439260) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487820840) (lf 9298077853035035983936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178761) (lf 1826904) (lf 3178761) (lf 3178761))) (node (node (lf 1941669) (lf 1008911876090232867) (lf 8707908139066776682552) (lf 1941669)) (node (lf 50033618214931) (lf 900822184887795752) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211023) (lf 9150593984532266614870) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 8117333079141820743688) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7453250302387237781643) (lf 3408241) (lf 127552744914956) (lf 7453250302387237781643)) (node (lf 12953526455) (lf 963849490866176016) (lf 12953526455) (lf 12953526455)) (node (lf 12839366271999406604316) (lf 9150666020136072118318) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 66528306077785) (lf 1004418176631062564) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107389979) (lf 107214866432028) (lf 990882084149723172) (lf 6107389979)) (node (lf 1630279) (lf 9298275985030361579536) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9150449851752004452406) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 1062972119954849848) (lf 974959) (lf 974959))) (node (node (lf 30239321546759) (lf 113262784528436) (lf 7231952437086679138354) (lf 30239321546759)) (node (lf 8043708269824413548682) (lf 1008918473160097820) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465800) (lf 9298167925027583557696) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391773) (lf 1004423677276291154) (lf 3391773) (lf 3391773))) (node (node (lf 1974447) (lf 1008916278633300040) (lf 120959433146436) (lf 1974447)) (node (lf 16443482309) (lf 927851479636181032) (lf 16443482309) (lf 16443482309)) (node (lf 1657386792662171752) (lf 1004392885984198664) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342663) (lf 7305793433487435923464) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 108860778528776) (lf 286725)) (node (lf 1974417) (lf 1117002671837872200) (lf 8707809066472044118084) (lf 1974417)) (node (lf 1761367) (lf 1135017065582231592) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 860288693024784392) (lf 16175194349) (lf 16175194349))) (node (node (lf 42333143965709) (lf 3539313) (lf 990868890010189836) (lf 42333143965709)) (node (lf 1531963) (lf 1134986279256391696) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 963870381587218484) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 1044940127917113380) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378253) (lf 112155286593564) (lf 8707908128071660404772) (lf 1946378253)) (node (lf 98530627489893313900199942) (lf 105557411561500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 8265060179407863906358) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 1004413780731969604) (lf 2105567) (lf 2105567))) (node (node (lf 88859811120685952352403462) (lf 123158389325876) (lf 107764085456946) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 1135020364117164060) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 8043699260418551283784) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 1098993765584617535) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 1062924286098604040) (lf 4630618117)) (node (lf 133053122240674) (lf 1008923975214694486) (lf 13288276038) (lf 133053122240674)) (node (lf 1108007568553951430) (lf 1080987063388209192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 1044909887320743944) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 3309947) (lf 8560054952304818077732) (lf 9731956871)) (node (lf 8389091357) (lf 963849490866274320) (lf 8389091357) (lf 8389091357)) (node (lf 1827031) (lf 1008911876090232884) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 1062972118746890278) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 10939170856) (lf 8117369124431514189862) (lf 1826977)) (node (lf 8486466157489704943750) (lf 963865983540641820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 9298023806540972556346) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 1004413780866187334) (lf 8658067521) (lf 8658067521))) (node (node (lf 31338833158153) (lf 1135007172595253302) (lf 882806687940509752) (lf 31338833158153)) (node (lf 130306960629963) (lf 900815587817930792) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930667) (lf 8855446071655795523656) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424553) (lf 6789032397843495747592) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7231871351402665394188) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 1135039058432458864) (lf 990902974870650954) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 1135002771930906670) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114419) (lf 14966423564) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956873) (lf 819744752043212816) (lf 9002839860469435924516) (lf 9731956873)) (node (lf 1564855) (lf 9297996761853464100880) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 1117004865827602484) (lf 876645) (lf 876645)) (node (lf 9298289549712696230074) (lf 860288695843356722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830161) (lf 123158389325864) (lf 111061815083046) (lf 6509830161)) (node (lf 128106595147973) (lf 918834384642424860) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 8043681241621995257920) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248821441) (lf 122609103208522) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550758539) (lf 900827140743299136) (lf 120958627840056) (lf 12550758539)) (node (lf 12322848423038629232654) (lf 123151745187880) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091597) (lf 9150593979034708475980) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359031) (lf 6272640657369000624136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033271307) (lf 3228009) (lf 8560172032700990390284) (lf 5033271307)) (node (lf 66524279136309) (lf 1080943082922541072) (lf 1044956066809086040) (lf 66524279136309)) (node (lf 53332555817037) (lf 7896125293534955274286) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130743) (lf 882810541331480612) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237129) (lf 1134996725959720976) (lf 7748542328248197529636) (lf 1237129)) (node (lf 1728707) (lf 7896125277042280857616) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1135030259721961524) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 1004411580903374904) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 100066497314868) (lf 828755795830571050) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1135012667535654940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 9150512907644345892928) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 15570821224) (lf 3178765) (lf 3178765))) (node (node (lf 11142112669538808283150) (lf 1080971125838446656) (lf 7748524331441874059332) (lf 11142112669538808283150)) (node (lf 12470512453668770955282) (lf 1135009369000722472) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16175194343) (lf 9298167939321234718810) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 801715506368626696) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 909801897425715208) (lf 155659)) (node (lf 30240126951443) (lf 927853686511222860) (lf 1062957271447437380) (lf 30240126951443)) (node (lf 65426915254343) (lf 1080976068271767592) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248952553) (lf 891817738707189768) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797112474236461060) (lf 3277173) (lf 6567788577942053109796) (lf 9887797112474236461060)) (node (lf 138001260109995) (lf 7527055287578597376016) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305037) (lf 864793387331960884) (lf 15101305037) (lf 15101305037)) (node (lf 113643749955257345633878072) (lf 1099000915631702052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270359) (lf 113260637044764) (lf 7231889380094826070054) (lf 270359)) (node (lf 118211393167559) (lf 117653515862044) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 9150566945342316298294) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 14966882372) (lf 2056415) (lf 2056415))) (node (node (lf 127005875298439) (lf 136352529055796) (lf 11946098738) (lf 127005875298439)) (node (lf 51132458688525) (lf 1135024762163740700) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266859) (lf 9298077857433082495048) (lf 8255266859) (lf 8255266859)) (node (lf 3178789) (lf 129749620555839) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 9003056017858387312648) (lf 2617319431)) (node (lf 64325255864371) (lf 1117010368419266646) (lf 134153707094086) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1135039055815114792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 1004392886252634124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 3383707) (lf 8117369123332002562084) (lf 13892706443)) (node (lf 8389042205) (lf 1116971880478572560) (lf 8389042205) (lf 8389042205)) (node (lf 53332555800609) (lf 918844280247222324) (lf 53332555800609) (lf 53332555800609)) (node (lf 8255266907) (lf 891817740988891178) (lf 8255266907) (lf 8255266907))) (node (node (lf 1826971) (lf 105564055535656) (lf 7231952430489609371686) (lf 1826971)) (node (lf 40136939708425) (lf 1135002771930857500) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9298059835337991585850) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 1004418178912763974) (lf 8657969249) (lf 8657969249))) (node (node (lf 10920940888539839889416) (lf 900827140340645946) (lf 9002893914660080746552) (lf 10920940888539839889416)) (node (lf 121509793800333) (lf 1008901980485435432) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314408036) (lf 9298276015816687157320) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195179) (lf 6125057697579801018376) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 8560036924712169029644) (lf 40134926016521)) (node (lf 135802102669491) (lf 1135043458626453624) (lf 134154512400466) (lf 135802102669491)) (node (lf 121510733439179) (lf 9297996778346138517550) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114405) (lf 1044940126306500620) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570224147) (lf 864780748316999696) (lf 7748515306650433257508) (lf 5570224147)) (node (lf 11806492703664705568800) (lf 7896071233846752313360) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 1117005965339246644) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 891817741525762098) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1843361) (lf 138546786926627) (lf 11140792358) (lf 1843361)) (node (lf 127556839325892) (lf 1008908577555300380) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129454227497) (lf 9298059838636526469184) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195139) (lf 1062972121162809418) (lf 3195139) (lf 3195139))) (node (node (lf 8633913991695749628042) (lf 918841539252813888) (lf 990893079266000952) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 864791188308672552) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484325) (lf 9150548944137946316878) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 747672310840082440) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476770955) (lf 3195245) (lf 9002902897670079692812) (lf 11476770955)) (node (lf 35737953542185) (lf 79168327188496) (lf 8707908158857985982556) (lf 35737953542185)) (node (lf 51133398229021) (lf 9150503890549486485550) (lf 51133398229021) (lf 51133398229021)) (node (lf 16577781943) (lf 909832139095752740) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515681) (lf 4496621596) (lf 11006574628) (lf 1515681)) (node (lf 97926681079912863791333380) (lf 8855419019271705673744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7527109351664846848054) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 1004418177973239864) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348927599102173218) (lf 105564055535668) (lf 108863060230186) (lf 10773348927599102173218)) (node (lf 129206509478091) (lf 1008916274136809500) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 9298122889031309770816) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326221) (lf 15838576735) (lf 3326221) (lf 3326221))) (node (node (lf 11745452199) (lf 1135012667535679552) (lf 111063828348996) (lf 11745452199)) (node (lf 1089990970954113218) (lf 963875879145439272) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943791) (lf 9150666047623862812768) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 7231952413996934955016) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 120955406614536) (lf 1597575)) (node (lf 63225878437907) (lf 1080976071694614604) (lf 8707908145663846449220) (lf 63225878437907)) (node (lf 47834326425623) (lf 1008919572671741992) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679251) (lf 9127583752) (lf 7852679251) (lf 7852679251))) (node (node (lf 112159850864778) (lf 3375481) (lf 91270471270436) (lf 112159850864778)) (node (lf 1126004372998078618) (lf 8264925050528321617936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520908) (lf 1080966172666970164) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905641238713) (lf 1004410480183771174) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 188431) (lf 123156241842204) (lf 8560054953404329705510) (lf 188431)) (node (lf 118210990497927) (lf 136347495235612) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 9298276005921082507318) (lf 15638241477) (lf 15638241477)) (node (lf 2023615) (lf 107758045659199) (lf 2023615) (lf 2023615))) (node (node (lf 1035927981061849222) (lf 864791194952532022) (lf 9002956961756329164850) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 1135026961187029020) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8043744296414825070664) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 1062972122370768988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 7453223273088327909388) (lf 10134560903)) (node (lf 3825639461) (lf 1135026965952036954) (lf 8707908146763358076998) (lf 3825639461)) (node (lf 66526963769417) (lf 864786790262145070) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306044981) (lf 1004403881369075724) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1187857) (lf 3539327) (lf 7305739405685070168100) (lf 1187857)) (node (lf 1423205655862738972) (lf 8043600150440423374864) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 12987084341976450695200) (lf 1080973869248479284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599019) (lf 14966669354) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564815) (lf 109955995164712) (lf 8560118003799113007142) (lf 1564815)) (node (lf 57730333745221) (lf 109955995041820) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 9298077849736501100602) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 1062958376529264710) (lf 17249050865) (lf 17249050865))) (node (node (lf 10994520702000933650442) (lf 963877535123947578) (lf 9002902921859335503928) (lf 10994520702000933650442)) (node (lf 1062962225558880396) (lf 100059182432296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788193594314358860) (lf 8043744298613848326220) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359023) (lf 7231862342004387381256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 101164465455116) (lf 9740205152082650513412)) (node (lf 7010591510958326464662) (lf 819734300642738192) (lf 16375513176) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 8855301942174068244526) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147495) (lf 1099000914021089292) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 918841536031588368) (lf 8707745998485074772004) (lf 3691175955)) (node (lf 1597507) (lf 9150449830861283524624) (lf 1597507) (lf 1597507)) (node (lf 876611) (lf 1080981565829988404) (lf 876611) (lf 876611)) (node (lf 114852675792889672658419804) (lf 14966734898) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 303139) (lf 107214061076526) (lf 134151559610406) (lf 303139)) (node (lf 127556839325832) (lf 900825483422728220) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129453998121) (lf 8265060184905422045248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 14966997074) (lf 3318163) (lf 3318163))) (node (node (lf 15906201765) (lf 963877535526600768) (lf 8560280143281303289912) (lf 15906201765)) (node (lf 8781650092016033906830) (lf 1116992771199516712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8265123247394833252438) (lf 1957999) (lf 1957999)) (node (lf 3309885) (lf 9002758780282980319240) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11476885643) (lf 3342701) (lf 115458116829196) (lf 11476885643)) (node (lf 94300641436780481776877608) (lf 900799095143464976) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 68725987057693) (lf 8855446057362144362542) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528440393785) (lf 14966620196) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 13086654492) (lf 134151425392676) (lf 1269787)) (node (lf 15369576645) (lf 9298167898639304491024) (lf 15369576645) (lf 15369576645)) (node (lf 1990819) (lf 7527136373262611120182) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 1044940129259290680) (lf 1056879) (lf 1056879))) (node (node (lf 15302172834) (lf 109964249595956) (lf 127554758180906) (lf 15302172834)) (node (lf 129207314800843) (lf 927853678659469340) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 9298140903429819285568) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490065) (lf 16376389748) (lf 3490065) (lf 3490065))) (node (node (lf 8781505959233624260750) (lf 963880282359513160) (lf 9002920942854914785348) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 1116998268757737512) (lf 16443400389) (lf 16443400389)) (node (lf 8855513644349823500462) (lf 122608700391487) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 8560117987306438590472) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 872488965) (lf 3162451) (lf 945830694444744712) (lf 872488965)) (node (lf 92487031319405306755432466) (lf 963883583041880142) (lf 8560199086184591867974) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 1135024762163740712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846332147) (lf 122604674023432) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3506553) (lf 8707610890496253411364) (lf 3154255887)) (node (lf 4362559517) (lf 837748699420852240) (lf 4362559517) (lf 4362559517)) (node (lf 778327) (lf 918839882200645684) (lf 778327) (lf 778327)) (node (lf 1153058410315284664) (lf 14966636582) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319067) (lf 136350381572124) (lf 7231925408891845099558) (lf 1319067)) (node (lf 8486466157489772093634) (lf 864786790262095900) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676901) (lf 7896071256936496496698) (lf 15906676901) (lf 15906676901)) (node (lf 2105473) (lf 1062972120760156228) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 927841589735833654) (lf 9003056040948131495986) (lf 57727112241189)) (node (lf 12249124504285601103884) (lf 1135039055815114780) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250155) (lf 8265123239698251857992) (lf 16846250155) (lf 16846250155)) (node (lf 3227943) (lf 1099008064269221996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 8560027917512914272268) (lf 13355835527)) (node (lf 1499191) (lf 1117015865977405536) (lf 129755928952906) (lf 1499191)) (node (lf 1794139) (lf 963865983540690990) (lf 1794139) (lf 1794139)) (node (lf 13724918087124272316468) (lf 1004411577950584844) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784716) (lf 107212047613968) (lf 828752497295687716) (lf 1224996691971784716)) (node (lf 516151) (lf 7527109330774125920272) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 963882476215304244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846315707) (lf 1044940128319766570) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 117660831105064) (lf 8117450189224807006246) (lf 2214830097)) (node (lf 12101460469257547055112) (lf 123151745187868) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 9298276008120105762874) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 13557555274) (lf 17249018081) (lf 17249018081))) (node (node (lf 90068884532267569981440010) (lf 1080966176089964602) (lf 8707773031077955321912) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 112155286732840) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 8265123241897275113548) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 8117306057544056471560) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109960827576454) (lf 3309923) (lf 7305793435686459179020) (lf 109960827576454)) (node (lf 9076653868811560468630) (lf 918813493921284112) (lf 129757942218856) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 8265042160611307880494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 860285396368900132) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 981891930814890000) (lf 7748524313849688014884) (lf 1761431)) (node (lf 680003) (lf 8265042144118633463824) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1117012562409111604) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 1044940128856637490) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 963877534318641198) (lf 9003001991155533185062) (lf 1351843)) (node (lf 58829979639883) (lf 981890277923356700) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807456308923179341512744) (lf 7896134310629814681664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211529) (lf 14765514844) (lf 3211529) (lf 3211529))) (node (node (lf 1941645) (lf 1008911880586788928) (lf 9003056044246666379320) (lf 1941645)) (node (lf 63228026183699) (lf 918836583665713192) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584210991) (lf 9298167937122211463254) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 8560054936911655288840) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 3441009) (lf 129751768203276) (lf 1155085)) (node (lf 136902151184567) (lf 981863889644093456) (lf 136902151184567) (lf 136902151184567)) (node (lf 105181121531399715726917660) (lf 9298276001523035996206) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 66528306077753) (lf 105014367027236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 105557411520540) (lf 1044925280483475492) (lf 12550627467)) (node (lf 47834058006599) (lf 95660598951964) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 7527172402059630149686) (lf 7315726437) (lf 7315726437)) (node (lf 115457138689183988937637950) (lf 1098983324787834936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 56628540153895) (lf 117660831105076) (lf 101167015591986) (lf 56628540153895)) (node (lf 8634004080183119200394) (lf 1080976068271767580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621449416) (lf 9150666030031676768320) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490077) (lf 1044950575089516626) (lf 3490077) (lf 3490077))) (node (node (lf 16174817455) (lf 1008916280780783688) (lf 127556503011396) (lf 16174817455)) (node (lf 1810629) (lf 963880277192015912) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 1004393985495842824) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424585) (lf 107761266884616) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p39686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d29e8c5b90b8613ea9e7c10125714f3601c804506a94f2e0228541064d02c605880ad00390bc616c82f0a79313ac00b932ea78f0b1c33380dd04b512fe24884bea30b03fc8c253c581be4ec29e1c5130af51e063f28780a7831aec14a44b9893612e29dfc5370af54ef62f385e509f54eee16380dd04ad4ee64278899913622629dbc5370aed4ed6381870b0dcd4ece39b85c90dd14ec6253866d062a10b29d7c4a719fa4e94336842ca75b0b942d084faa75713ac00b8196a753128c0a78739097d0a5e1628296a74f162403284db037621843dac7d90f694e9601c8196a74714fc29d871ca743070414a421d82ba08729cfc6bb052d4e762c4815b25c90b5639d82d4a73714a401893998ac2015c435876390921d8a9cbc14b01e94e5606e825ca727058429b8192a7230b0c0a682d4a54b027c15f85df0e5e4c6430087b7a54a1eda9c7c09f03d90a661628298a71b0b1435d8298a717140c2b0538982b601940db53878be617bc27d5385881210f29c1c15b00ca06f2261c743098548ce919920d066a47a2919c33b065e48ca9c0c33b0a060bc29bfc70b0e021a8a9bec0df08551d5e16e85910eae4dda90ac38f071648529bdc02705e54de6162861f0c460a529bbc15b00d206f2179c50905e51d361cb85090b120b640ad8065004e1d323f7c8490fdd4dd608f812901e94dce2908652a6e3183c304871ca6df139c27486c699fb150467e47b18a2614dc998479f85861d1c0a982d48eeb1cec376465d828e1cbc24d85df0582027c143884b10a222bc44187830f6e22b43ba8881115207b405f80c10bfe18040da852b005e019400f858909fe06f43d987b1109222543aa885d0f3e004426d818501ae197408e86ff01ee1a9c14c48a98bbe0b0404f81ea90fb22a4455887ca6db126c39784b6a6d7141c01092dea5d3141c9745369a6621cd438e536785c612a42538326a6bf1d1c9af53658d261a6438e536383ee01d405a837ea6c301a40dd47c191461f029afc4a302a6130a9aec14b26b702ac0665359a6b2069c0d09092a6b344bc0ce90b4a4374d64287850b24354d6686b850721b14d5e9ab92010a1a498a9abc5070a12480a123c2bf048d4d563af87e8a6130aec984535380460bba9a8c2e3007e02d4193419582c201140fa8194a69f092c67e534da3f60e4c928534ba3f60e5c83c534980e20df29a3c2bb0e5e4c2c98c93458fb64d0e45787b6a683049409b80cca67f126c25b810d109a1df6455877ca67b053499dc0df01e94ce632d9306a66f1cbc24d85dd07964cd63009333a54a204a998c6b70d6a13ea997c16103294cb6038837e99fb058467e531da656480498e91eea6574cac1c5838920fd4cae91f839720e14ca62ce837f06f6006435e84faa64f067487a53259ffe406c1c4900ca6470b0c16a53218a2a1a5c2bb531f81f6113298ec3910712418298dc5df0c014c662ef817b03d90f4e25480b507a54c5e0388380a62b1af41f6845ea6274c4c900839520fd4c4e1c9839920c14c4683d925b072e47f2987c49b02924c2425b930d8fc2214e42a8852a6170afc134930982920b3a983c2bf02f6177c0f6811704914c1606e814d04fa03d2981c2c50d86179438e5301894a0b14362871ca5ff15ac34d52fd8c9a1baa97dc62d044d4b9626d92e50b694be62828172a5ef14bc019830aa5eb0674979c17100aa4bc63c8875f914a1d7a352c6bb0e391a8635287030d414bbe4388792a5db06ac0b852eb8d9e0e642da42eb85b20baa974c6d10b694b9e26d92e590da228c42c416f82ae05ba971c157004a05d2970c5870b614b7e0ab92dd847a05d296dc2d905e54b662c485b0a5af1b442d952d585de4b4e2da92d18fd621c644a8870a59708f436886408f5b4b2c3d647538ea6223c320474d837a1eb43a687e705e54b3e33880e504b54b360b885570b61200e40192cb91461f9a964c80311461e3a963c0ed01ce04ea962c62b0d8a08a2961c67101ca10aa960c143023a12d43c188af10954afe08e883711561e1295ec80311461d9a95dc6910d2a1c7295cc6b908bd4ac625184c28b6f0b9495845b38b6e131c2d952b781de4ad6074813aa567161c1c685b4a563168403d837ea55f1b0c14a52ad899a157a955c007000a4aaa1e9c5f507a51bc625485f507ad1bbe37787010de149fe0b2927ea557186410e47a389520f4a3adc75b0f454aa63d087fb90921fea949d2930f594a9e37f8601115a4a96457887aa547228c40147f38e9a1fca950c8a30f594a7e3fa8804a53b037c09d48258ea6209294dc52906112196291880a8ea31d4443247c58ea61f123fac7510fe94a660e990a48eaf0d9c3ab87b2a52f16d494ac8032527228c436480b82be05da3cec8a50f391d5e3ab880a8f37228c3cd47c38f864a4644a87b0a51f002400283e4a51b030c945c8512513220c3ba528781c20072942c0db00394a0e04f80c099fb01140cb4bd7894a0db41e94bcf979e09c4131826f17ad2f3e5e78cfd04ca2fda5e7c26704e62f3a940c393202d49fe3118226a4fb49f48bf8233239949f611c822b232949ee196833b066e40220b8c15702e149de93b822b046e42aa8c2c7090e02071c14c50b3a30a08e41158237216549e600e84f5045146168c28233047a42a28c2d0c70462461293bd17f046242ea93ac03d008204ea176c2d905d9) (ReplayFast.packedGroup 6 0x51b694584b8a8d74d0c3b854698d620d742265467a50e0972a32c0a30795518e3628462a8c3024400e545f85fe517632f80d9083d516e06e825aa83f1774a0f545981420f2c19a8600a8af1924373545581fa1132a29c31109f5514601c932ea89f14dc997544d892612eaa25c5dd0791512602780c0a88f1504192544582560332a21c48f2883054425e543f81f611c4a1ec6a9089950ee0d5901aa8730db423054378a164fa4a1ad2ef0b6950ce1b683d2a8630bf41a8542f86da50b608186c508c1180e24784ba8bfb180c37b85fca857050c25b542982a612faa13c1512561509617a83bca8471ddc3f045cd8b9a1944373542190a61ef2a0fc0a10791507628a857aa837220430053d7a7ae0baaa0cc5dd05fe0f2a443c7e3110d505e3a587e6a82b0544260541382a212faa08d4090971503e9d0805ea81b1774300540b896e50264298884a80f4d8c060540590261dc2a01c5572635500629b93a4a7ff03049fed3630c014fee41287eca7f31aa422553f7871643329fac13101e94fce9f693f1a51603029eac14f25614ebe3f78788a74f146440553a1806a00dc09d539b8eaa1e229cac535271f144c2bb528da51a4fb29c0c11d10bd4dee05f85ff26c71de444353618bd20f529a9c50d27b14cfe28993b6a67317a43085329861e10b298fc6a911454c4605080c0a61f18b4114465d858a1972985c15b274d4b0624d92c0a5ab0b6496a52ff858e4e5297ec33527354be60a1933ea5eb0b949b152eb84da4ce296fc02125e94b2e0b093d4a53705849d752838a1e4b2a93cc50725d5485615d930e916f4c4c98848b582ca49e225fc4a3097d22ce1c8921491630e5c9bd48af80464e023abc0690ead22b6160938e91570b249d047b182c21ec2179c2d905e5229e16c9352914b16449b048a3893a4c7a44dc2db2535225628792de911f055c97c48838e664c2a42ac2e52651212633192fe90771cd497e421982ba08620b6c15702d90b3e15d82ce83d70b040f541b982b606e20dec15b037906fe0ad81be8377056c0dd436b85ba0daa3f2c145250512de24d84b6860b0b6c182430b85b60c2a124c2bf049106160ac8184830705640c1418782b2061a0f6c2c103d9079e16081e686cf0b741b34245857e09120f4c2c103d105ce0ab8172836f056c0db417582ae05d210fc15d043d086e0ae821a85df0b6417743e585be0f92183c2db060d0c2616d8308861b0b6c18643e185be0f821f1c2df07c5112624e8448889b127422643c989420f22223c49d088d1e0e3f287828fc71f943f147cf8fca1f3a3dfc7e50f7d1de63f28778823b215408e477f90aa1dfa408c8551021206e42a881a8fb3215441d477790aa1dda008c7d900211e663ec87988edf1f643b747658fb21d923aac8490ea92116424884490672124419476d90921db2413c849104d220644188809033220c40c4801910620023ddc8830f751ea644187a89057226c41547ff91361ffa069c8ab01a520de4558836901f22ac407485b915e216a3acc8af0eb120d64578834902722bc40947c7915e1f1a43cc879111d210e43c8842906321e441847d590f21f523e9c8790fa5210644a8840900f2254403476b912a1daa417c8a5105d1f4645287d08f1b228c3c6474b91461d2a40fc8a3103d1bfe45986fe90c322dc37f485f916a1bfa42ec8b10dfd216e45686fe8d67229c35944db90ba136a42cc85b09b51e3642c84da8f17218426d478990be136a08ec78b02391e1e3c4811c8f071e3408e477b8f0e04723acc7830239034e3bd80d280231d6400847558eaa00423a7c74f00211d2e3a58010a7df0ef41c052dd82ae141c96e444b893a112a20cc49f0831107624f841c8843127c210441b893e106a20fc49f083d0f1e25083c6878b12841e243cb89420f2a1b2c2dd06c90da616e836886c70b741b143e785be0f9a25ac49b096912c624d84b08967126c25953cf894a4f3a9e0c2c527814ae625292b88987128c26142d585860b529d2c16127494df6253937ca75b058c9d6539f858a4e7a9a7c541269d4fb60a3936ca7d71ccc98453778b224dda9a4c2e526910fbe31683eea62f0b9498b53e98a164b8a962c16525894cb6172932ca5ef0b6c97b5315894a4c52957c2c5255d07de16481f687af12a41eb42fb85c20bea22dc4a508b50e0e172838286fb0b941be437b85ca0dea1e8c4a907a10f3e25483ce87ab12a41ea4259858e096212ec2c704b9097e163825e85370b1414d4295858a0a52149c2c50525065e0b08196832705840c9419982c20662111c1650445089e0b28226a7cf0b9c1f7419182c20642192c2e3064910be253842e885b129c216442b894e10aa12bc2c704ad096e163825a844b0594112422982ca08a20e7c163039d0c9e171832686470b8c191431f85c60c7a190c2e306410dfe172837e87030b941c04427894e109a214c4a708514f2e2f48bd688c71294231445f894a117a22ec4a508b911862528460897b128c25e44bb894612ea260c4a309814f1e17193caa7570a049e344f989f24eaa9f2c52110154b0e25392c2a5f7059497d52cf858e4b3a9f1c5150ca54f8604c80cc832b15040ca47858f0a04729efc5150aee4f7627486528f4f226c3d347c991361f229edd3d70c7d05de0c984dd02ed4f6631f82f127af1fbc44853d5807a02c499753d3829e)) (q (ReplayFast.packedGroup 6 0xa4a7e55538a6a0c92aa8c61b01a20f92aa7c8790f295536162954b858e088aaa4d53f0509551e28786192a8b18fc44995438f3205d2a65c0b7299555069459502aa7f1c2438b869aaa7b0b1c164953b80720642a9cc5df0bfd54de15e86ab10b554d6a9a8c9d05423242a9ac2a505563462a99cb3719760a9c6485531805254be175952da8de05c2313c62b0c4d54ae32d820d04ce0912a94c74327a9549e03f92f8a99b1514a668354a947028ca51552580ea01ac1db54dd828e0284a6e84b8aa470cdc9c555218042069c287823b25e3015c9788172aa3f00bc011805726aa0bb2a8ec54506a5546e08186c508bd546639a864d0d3d545e39f869eaa2b0294053801caa27016400e54838e72520aa88d423059d124e2499510a967054ca5955118e72174c376550f8cde097aa86c72508d212daa85c46706ba48eaa84c73f2561541e3999502aa0b051ca445503828e12e2a80c65f01b20922a7fc7990f1553f628882f0a9f7196c12454f9a9f247743409272a9f319f434191e0a9ef154c618540d8aaa5032a7ad4f529ee10cc6d184691b5d53de5b584771b3953d621b84311bb211a46f154f381ca10ba344c6590d1153c62ab8342972f11cc23a8467172d53562388368a98317d405a83d4a8ab0364a6a5453844642ca9a2d34503d5326635894548b7b0bd424a86b906da32642e6845b076604ac1f685bd28a60f42a5ac13f0e46021ca60457f90b652d22bec57d09ba15faa3fc08728fd53be050947f827e51fca76d28b017d53ae0e082988f9b036432f811d0f9a091a3c3c787017d53a61f4842aa9cf146c32954e5805e0612a71c14328fd5386a708b9908f2371aa70c47708e62e02a6fc70b258a096aa6ec3c91033206442847cf81b21f3aa6dc0e50859536606f842c8f9f127c15e865f041a091c3e78860a9af0b9c172845ca9ab197c12354c786ea0404230547586da531a40bd475102d534e3c1881ca9a308a412d54cd80920302a64d4050181531e380870508c204ac3d154c5891250baa49c0df265151c611d90f0a87304ac23053e187d24b0a676c179036133a60448ce58ede1fc266fc7510fd1331e38886ec99734e8400e4cab8a7a0c920a8c1510985326635c9438988b0db425e84bb023e1c042304bcb8fb203ec354811d081a112a5a1ccfd06ad263e3999017131e485225fd3e1198e33b45a184bf0406081c6558ce9053e1cc464c8bcb00fe074c9c680f70206337c23792f919c92f2e5a184bf040632ac1038ce9179607ec62293e1198e32e4672cce519da504c25f4cb9828211d465c54138e72504a9f0cb43097e33b4a388ce5028602542e9820303f6081c6558c45179633a4a638cb98bbe1ccc25f84b7242a212c428934311024c6c0a58557034632e40f6805d27c133b65a18ced055a32ac10184bea90f20ac427547ba0323eec0cf8fcca85312543ba4aaf87f64ae24c7c1a721e1263641b884c897f2abc5a1813f285232aca628ced097e01fc0ef898d19d21cdc0fe8c45290a4a24428898f19ca333e24884ba931f1ccca3d84b6931b12fc0ef94c519da50a46558b43131a331ca438ce50e72124437686bb053e32624c6d429298a12fc0e994cb03be33b46558b4301262634a648ce4931b2abc09f898f131a333c377829f19321aec9c693c126f21bb409582270e0a52fc0fb4ccf80fe2abc23283a927da0f4c4288ccf2512522605080be897f5314676942919562d0ca668cc7053e326435d948719ca1ce425f948919d21724a4944bf8e7207049c6811f097d5226a148cab0e62531467694cd198e521c672873916862abc043829f19321aec09f8c4529161694a495487955e2d0c0439429195604fc399948908ea521c67454cda98a33b4a148cab1686174c14f8c99299a07040f18865299f12541de54cda98a33b4a148cab16862abc09f85d32992339414f8c990d761ccc1c28c45013e532c674873728f61bb45e584b7242a1234425885119be4d0c41a928901f61f940d088ad03ce1bec2f187570899532e2fc8208a9931ce4a2654c788ca1bbc20183bca98b50a465582ad168552063a184baa8532d0c10281f919d22f2c62294c519da1ceca40942919c95206557813f0e5e5224a3e8cc729024fb2a62caaf03f231145e5820519d22d0c09f872328fa51fc9af8ce4a98751bc17854c18b56522aa5fc189003952f60e0938ca977177c98c87b70bfd52e62ab804f0bfa4d8c0614787a5121e1aa5bc837102952d643d85fea9671d1c26054b18aae013c9ff480390060bc2a57c2fd079552b6381870b0dd952ae2da876f10ed52a639c86bb0dd9529e334871ca94b0d74a51c5e30791189e313871ca943178c0f5549f8ea21e42a4ec7e110a612e2a4dc027011952662cf81cea92f0fa422f870b0855525635c84870dd9524e24886eca923054ca46548f8f1e05d2a46c739097d522e04f85df26f5521e25b885103fa521aa44c475010e04fc39793ed10a24a2405f811525f1521e6229289290b027c05f548389261302a40c5d328f551fe23b8725096d51f642888812512212c9a1809f0bbe4c6c45681a5018151ee232846b0dda1ae466f529d894e4a72a3cc2f5076520064008850a8ef0bd41ac53cba79602cc057801ca8eb20ac20f4769811a15843a88768a82350442ff547387d24df2a38c73909265052a37c7990fe1) (q (ReplayFast.packedGroup 6 0x3c86161934104113c7605193469d9705cca3782ee80df3a74ac6806e9d1b00a40118dfa9cff4d541784e2180460bc49aa805480df3a74710806e9cf31fec3c44e6b9136399e3f98e5b8fce0bc271ec1ad0046569a710c161058e0b240bb406fab2a01bc705ce0b0a0a140c7334e0b9e3a14447434e0789ce1752037ce9d2b2a01ba26dc0292b01085616282c7044901be10a806f09b6382c73344db9d0e3a34a9f84bf0cfa39fa037c2152b1e01bc7038f351e060b64014953d09b6383a703c2c705920b0c7108e071f3a54fc0c8953d050a00ac7128ef7065e5482703c7090e2e381c34d82c705860a12703c02905b61c2438b869d097e54f426d8e2b0cfe381a26dc1ab02e61e5c3f788ae80df01bc10a958f1cd639e402484db065e396c0998717085a0d547c68cb108120fec7bf44db809218c426d8029042a563c79a81ab067605cc3cb87ef05de38f4757958f058a0a241aa8c909c7b0764ad68e3d07163c9273cd58f1d9639e4ada4ecbaa7a389273cc6311cd6136cac782c5058e0b241968191032654f400984e7039e0d547008289192139aeac78f031c433c74ad881ab00420cd401892f09c3713bc3294215aa9a085473382311d950856aa682151cbe08ac7318213042a382e73f958f1cd654f46fd803100463a1c19685291c161f9c1fd87f31cf210241854215842a08c426d4e0bab1e0bc419c923289b75534ac78f3b1dbe136c0d5953d1c05136e01495b2842b5534318823504763b1c109c2c705865522037c21300de553410a84db1d0e08d476f44dbaa9a18c416382c309b6397c11795491cc5136eaa6958f058e0b2411a95bf1d9d085673382351d9501beac782c9058601bc7818f1d1cce14a4a9e8e0b00620cd40d5802102e61e5c3c887630ea20154a65855e80df084cac795c10c3201bc10a8e6b09b606acadc44dbab1e3cdc26d92cd1c361624ad68eae842b01bc10a8e891c42396e01495ba842b01bc19685290c32057416c82c5058e0b24ae4953d1bf600c401181910326004c27381cf1cb6162410a87891cde1fec790837eab93186416282c7059257240d58191032654f4966801309ce16240e78e0080df563c79a8e871f3654f4712832f00de393c1cb93e928de229aae0d5c12b8a3b7aae0d5c52b81572e01495c6ab8b0b1416382c92b895726014832d2b8f530c0b94213858a0b1c16482131ece5704ae2c22509d2064aae1c03100ad5706ac782c705923b2c7678e5f2b7f064401480391c0656ee0d595a89e770b141638ecf2aca3cea10bc32d067656d2109d58f058a0b1c164815d042e3c7479a8e871f360b64a9e8e25065e01bc7278397114e1f9c3f8879927d2084c0c881930026139c29381cf0f1a162475f406fab1e3cd4197803100520b1c16495bb1e96064c16282c909ce149c10a8ebf00de073aaddd58f1e6a0cbc01880292b1e3cd416382c9032656ec3fe87992b7b08c40ba55bb89ce149c9968f21877e0c223c5c0650111085e10b8f210f1656c6a9e8e0a8f171e2c710d53d1c511e2e26d8e1b2b5a1e2c2c495b08f17136c70d92cd0c361e2a70dd53d1c251e2e014958f058e0b240c881932a7a1e2c00984e71c1e386c3f98381065a1f9c22782ef07263882ad9c32d2b654b3626d82d92b7a057442c87f50f17563c16382c90322064ca9e802b0026139c7078e1306fe0cb41df889a89b700a416c95bd02ba0e242c395bb04261e243c584db0fde1e6443892cd05dd56f6ac782c70592149c29481990072383aaddc3890052563c0ba87970fde0bbc19695b5aa7a383a109c2c5058e084c1088ceeab6354f47004f21842e54f46fd421782ba563c16282c705923c840d581910326399c7358e8d1d1200ac00984e70a4e0b64011833b039e396c2c482151cde0dfc1df889b0fe61fd43f38859114e186cada8e78842b162416c815d058a0b1c1c4806905de1f9c3c6874b042e08546774f21ab1e3c84ad88f032b7239aaa97c3892a5d56e619d95b7805256cea618170ab6356c47338e892b6e56cc73755b780460cd401883892b6d56ce0118529066a00c416d815d2b5a396c2c495b30f12186c73c95b52b6f569c17755b587260fcc74155b380460cd43f782f0ab630cd4ad7c0310042564aad6c2c5059256ae2d0807b039d3c867908f3b1d1a00a4ad4c33b2b45569e3f895a58eca015aad1c0312b2556863cb959f8ec6015a447c021046a223aacace9d2b2a0b2416384dd03255676ac68e9cab2b3a7417d953d2b29566e18583e52b3320943fc55978a1e08d40b95595ab1e0b1c164939306ad4bf6280867d25f9564e02b875f0f2205c2ac8c79702e1209e4138796ab1f0b1c1648f938a8201140cc4eff9dfe563c7c9867f1f19563e34186811f393bfe7788ef70cfa3bfaac6c2c705924e4aac5c597262d535603394d5011956260098096aa874b6caa187f0ab0f069c02b558580ce560e3cb876d01195606a618174aaff14a4182557d80760c92abdc0690b220da2abcc067011955de3ca88790c7555d63168224aae7165c2ea5571869a0beaab7c7530f2955b643885aeaad75574044556987620beaab3c003000a06f43e1821eaacb188c1124c9b853e326aab1c06501195586144955f8b124e0aaaec76b0f25556e19c82f096672cd459982a11689556633e84beaaaf1c2438b86a2a7170cb4294938aaaab) (ReplayFast.packedGroup 6 0xcdc01385032c2a1fc43b28ea50d063c042028f3309d213847a4880b1d1e03c47168f4f8356570a7a4c4a7095256fc79e4dcf8a06133c29585291dba009cb0a87ed10f2373a76ec4a709523aa49e38f3c9d4b009c28182d9094e12947528f512c2a1f9c9518edd080a0b9c1f78ee302ba1e342c385911f4207547624b85894612a41af8dd108d62e12799c4a7094a4f9a76ec4a7094a1354309934727ce3e22752c0270a0658543f68879080a140c25384a527ce184c6e7c6d30c7122ce0088f6b094e12947a48f990a0222cc6e78f1b1d4a3df417383ef1dba3e2c9f38619066e19f427093d9046a202c7424ea59e9200447b58f991166373c1ec84049b9f3dac7cc85010e0e1c541fc8f7d0d363e2c33e8dcf067a0cc4711962d1e65373e40684a70952373c2048f33278e58b47528e23005e06949cc4dcf894e12942548dd91b36373c17a835d1b7922ce4068001000a009c00f8f1b1c460fe4b168f7d1f163ccc30b84090662566a406c4a7095214ac2948ea5278e3cca404d3e51cf91ed628292e287cb1d442ad40119ed6100c1fd88b31e9e01940ad87b51f163df47a48f1b05be1644281802707164b6c3f387f12542207c7cb961f1dba034430d83e500221e34204802b0a4e4d9c79947b59ed6100c1fd88b31e9e3d0c2c8939b1e2a11049a3880d10121ed441295b31d9a3e5cb0f539b8b220e3c281802725b61f9c95092a3268e3e5cb0f8ed905124dda7cbc28727053d3e387812f1d5a3acc75c8ebd0a06009c22096290fce207cad98eab0c463cd614c822891670fec201807f0e0e128c2538715094a07541dd8f4f1e6a3c6478a8f071e36110445985871b6e36fc9a384331012370441286a3050256cc93f8ecc9e6b3dac79a8f9703a23a127cbc2d9273622c279ac2d911621fac43887f10ede1f9c9518397004e3dac27f8f3503a24e6c7384f4f80fe0eec7b587070946129c38a84a51e9e3e5c7c88f851e3e0e2c2208503004e36dc6df92db08661f9c6e0881f0d460a04ad9927f1dc158fe085808ca737009428287f10ede1e649cd81710352067c0d596430716019cb1f808cac8708c474d8ee91da65906125927eac7f042c71180f11de958f63f8876f011958ee1d395feac7313541b4563787524d22b1ac0330a5e0c22b19d3b90d191dee415877aac6300ec9b3562d894e12a4b1647538ea61fb2660ccc3167211ac660562fac361012b16c03b06920c82b15c7ed05d958a61c592daac4f0bd421a8d9eac4b10043745623894a12a4b10c07b0b420e0ab0fc6230451105620b84152c3b0f0c1e09380ac37129c2529608ac33129c25284a9063e0c8427380130705585e014952d25b558561ca92daac270674a8f54a181465282b08c1432c1f580c25b560d894e129423484771711582e21c9345905e1fa2984c7332612028c2f19344ac0f1cc42ee81452837506c16754298ba650a2b02c72f27da580ea048600a837506c3ef55fb886a10dc60d4e519ca2140cafd96052c0e582c17887f10f32580c28d880aac1700a49f28e2eac0f3944b0393e51c6e38bc0d580f11bf158167268e510e0e1c5472b869b0cfa12fc11e9604ac130b9c1f7451f8a3e202ab03c1a92c0b0774717560382e238bab00ce3f278e38c2affc4a5095257f62cb837aabf7129c254832906760cb46fc8e3f2bf300ec19055f78d8a040c14c52ab8a1a222444887c10fde4aac178558b8a12562aa23c045288d57d639e86a28d4b1cdc35255f399be157aaf8c3370a061a0c0d18560a88b047ca2254158e7e50520c1c033030557be29b95d4abdb07bc997534780ce0e3c9a355eb89aa0f9aaf4c5350645579e1258222abcb1cf434d95e38e261842af0c3e5001a0c2aaefc6b908b557762cb837eabb716841c055d9a93e05c2aebc4cd0b610d9e033858706cd57561258196aba71aec37454e58a565392ae8c529066a15821b3c39106cd573e1258226ab9b0cacae4c39705dd570603c807b053153ce33894f2ab7f0c7c193803b06b156f6033858707224a5c1b34fa9804a00847d447c5838e03fc149417f81a208c410f817f02e908663e284c902de1e3c95087c104311f1610d95670f8a1e540b642198436086426a800f037956ee1538640ab7314449cdc02902e905fe3e0878e82fb05640be817f273556d61c48e52ab67034430d83e6ab630e242c385b4ab4f003c10f55a38fc622823fdc87910e51f5e3fd87d6ab3b1cb41674e8388023a0aacac79b0305563e27484e10af5562e96d92d10b6156069fd83e4aacb0b141639564aa93107c17e83d4aa7f081c2bc537b8b564deaa9ec67f0c7d53561d5958aa4f3162493c534788820da2037c06f2a9a3b5279bc79902dd3a760b78217a5de16c2037c06f042e3a741d887190e12567430882c90586532a74ece9d1e6d3cd6959858729a93c0e16482c304113a760378e9d2a7a4d0416482c30b96082210bd53f1d3a085cad893471d3a563c7818f350a0a06ac19a95a2842f54fc79a93470a0a56f479a93470a0a01bc1c28e9d2b1e1e5c3f7821705dd54fe74e953d1e6a008470a54cb812a08229a3d59d1ecd4b3603383669e9716242c38ebf2b5a3d2a7c6c2892acd3dfe71995ad1c813cee294855e9e6b3cd47394f379d3a5674a9e87190e120b2416193410c22082279ad59d0e321c240ed81dd0c223a74a9e8f258592)))) (q (q (ReplayFast.packedGroup 6 0x3dacb118a4d0c263ccc7be93e51b9d3c6e19b95231d83337c1774dcf9f2a3b047cc4a4d9f1621947b584ff0e1e1c1c38a93e50dce1a6c52693731b9e2032526c58902b613fc2228f1b1e460e643678a4d25c94dce16c858902b656ea7bec58902b613fc9b982d928da20347be86172b774ebc45853738b12056c27f8f15088a4dcc78d4f8b90ca3e2a9b9c2df07321b3c30b92e49f17588c7b593730cfa3aec78c8f8b28db0b6493c92d111614dceb118f6b2b763aec78c8f95004e0e5c9b98329065a586479853738b1219d427f92d528da1b243099372ab7756ec9f28f98ab773dacb1193e51d8151b62c4815b09fe0b6417787e70fd61e3443885470b613b061cc84ff1e463b1401383370b121b5496a48639ed6218c28185012c523c7a431cf6b000e388c74596271f0a588c760946d1e921294254886306f616044328f1f004e396c0ad95ba90c7388c7458863004e58f2431c3851ed6001c7118e8b28da218c177963d90ca3c7ab14c4031f41218e745886327ca3e82431c7e72c4e3e1416f96231d82056ca368f49094a12a430b878d0b020e0c00987e7103e1fcc40584dd26ce3ce443184091f21589e79995e189c2202a7a4c4a7095214ac2948f48ab770b7c950878d2706186c30b82871dc2587c7d0546d8652586479c83311f214b7e01792de9c47001c711946c9bd737ac2358df0a8db588c9cec1671d6701fc0f14ea5ac463ada711c0072bfe0e140128f6b0a0a388c3f8946d1d49388e25280070952165c1c1801300c257fc1d183852c7600947b585050ede1e64046808902e24bb405b81a9033e3acc078810b1c453ace25384a91d2a38249e3834f00bd3a9625280070952165c1c180612bfe0e8cb1d80251ed6141478d8ea50eda1e5c0b892ed035238340788ee49d4b0e14012963e8fd30a8cadd43e599be0bc2008d63d25b500261f287e8800f00447b58ea51ee213fc00380091d66161c1c8939d07fe57847478e691d020cdc36892d4abc33dc42c380071ed613fc1fa81572bc20b743c787970fde58a478a8f23088a185c3c655e19ee2001c96e8f76aadf4a8c1b3539d88020042759c0071ee239c42008eb2a7370cec4534eb39ed63d441fa8f450c2e13fc36892dd047a55ba004c0111d4a3dac7b884ff07ea0ffc004839727363d145c28eb2a73700447528f710b0e0fd41ff8009072e001c7b584ff00fe128c252939b0fd621c42da86c9273900267b584ff1e0e111478a82dd07224f94791861703a20024756539d876e125a759c2df27ca07447a88eb30c2e0026368939c800f009c00383ff1e0d001e01280271ee20e4400383ff1cd1001e2c38009000e3dac27f83f507fe111478a93e51e46185c36892e4a5db141497655b38a0a05c2a69c50328d93d2679c93c71d4d38f619d8e3c9d4b00441ff8f6b1e92566c752850329a5566e01394d29d4b00447a4959b1d4a1fb443c8f6b03ba10041fa8e611d1e39f430d8e810cfa08cc31f559b9e920ffc9cd94d383ba39a27a4c3f508023d22a36c2ef27b30cdc7ae4f49804a3dac28283ff1e923c8c9cd87f10f3205c40d481ab1e0203c47164f49804a3dac28293d927361fc43cc8f48a7b33dac28281571d4a0ffc7838f15088a3b3416e861b046a1ed43c7878d0b2207547564ea587fe3dac387812f2c3610040ee81d505323a940ab8505004a4f643c787970fde4e6c7838f231e2a111475682dd0c2e16443c653d9804a14140b88f490352067c78095e71d514e6eb148f429e9308f43da4ea5894e12a47348e8f1cfa39c472e82d90a06009c30b962902b616443f3878d1d3714ac2948d939cb24f1c7364ce5866e4f62459cce505dd0f7e3a583df0f190f0625184a7094a37946ec8dc108620bd46d14011802222cc1e08f431d360e3c7b587070e2a1a6c7ae83f909463a942208f491b260bd49c0cdc708d62e027a4c33d06623874b168f2e9d4b128c25384a51bca37046ec82f50862364a74dc8b300220f047a1838f07f23dac9cd84a3094e12947ca8f8908823a6c6eb96271b7d3a6e25384a5086610dc6cb82f51b6d37de6fb867f0cfa3bca6fbcf950d063c026c9c4a3094a368c687cda908d62dca5c2c4a7095214ac2948e9b278e3c9a51ad4d30791218e26a84cd2bc121660508147095b51b40604445894e12a4295852907df3a5c9e38f04878322cc0088f6b0e0e129c38a84a90d363a947838f231e3219f41e084451d2e0fbc22084ad1e2a0ca41988f331e0a13a418f43ef9d2e04d42538715094a28d420283ef1d9a097c0788d0f04823b92256c52b02b219f428082dd08823c547998b850c26138442c87510ac2067c25644459e463c6433e850105ba129c25284a9278e3c14294844508823c5417383ef1e663b345c2861309c205743c688890c7e08d4256c80b1cd1111609a84a70e2a129451a840507de3ccc27480f104b64e921e0cf6b1e463c6433e806705ba37dc38a87070d36128c2538499094a12a4706801f067a218c74b93c71e0a0d546c98da91b46366c1e183c1095e12b422284430822103c9c048639e320cf4791867d0a02129c25281590a560694017856110c621a43cd874b10f2539420282e707de3ccc7668613041e18fa752c01111663dac7a48ea5273719f47ae4ea59b9e3a927cbc4a709523a8c9e38f309e933dac7a4852b0a523b727a4cf6b1f2a) (q (ReplayFast.packedGroup 6 0x58644e0829f1245586615082ad11f558064d489ed054e24029cdc50327353d1e2888f46abdb0194af5c5890375556e286955aabc3113c1c054db8ce2536aae3c5310a661c72addc5372bd955c628b9570ab43145c17d559b838257daac8c4b710320f2aac0c4eb09c615d2ab4c0430641559e2cc8382aab3164c28984faaa8700fc09d43c781420f1a7fecffd2a8654bc19a91feaa8754b47ff4ffdaa8654b47fe5543aa5e4792a9ec32d21b954be19d832f245554b680c832d200d0866a91806f1dee3afc76f828904820862a91c06f033e066c77b54d5825e04b4a36c6270451516623584b49ccb10cc73248239082208a97ecfbd04623f9a976cc79013e2bd290ac29d053e2cfa7cbc5dd01421f843ef877710362204a2c80c08bdb17b427d4c45890a31127bdc09f29da4fb27a8c73324293d3e05085dd07953d2603c845307013d1e01495429dfb1c1438686e69d8b1cd434d4eb98bba5812732c72b0d1136de7a896231d89366e25184a51b3e2db423b8da49717129c252847508d636da5c4c4a3094e12945bc8b8908ce2e2a5c2c403088a0b6c03484a50952151475e8f0f0a06001c75d8a4d07f62e146cd8e4d1d023e447bd8edb02ae00a430d8e650f1a1f9c177838507124d247a34e658b02161c7cc8f469b372e142a283fb088a3c3c17e834f0a8a3aec2228ebd05b6366c0788eb91cc239f47328ef58812186c06895809d73140c01482f10fce1fc440f87651e9e38747028e8588125542732c8af1bf92e162a283fb088a3af45268ebb000e3c3c74f82fd24fe092c6cd8eb9170a140c0348e2f1c6e00a40d486831e912e1622282fd1d7a3c3c2a280071d76293474f927f04960fec6cd8eb90a0601a45c28e851cca3bbc77e8ee9005210242c3838905e21f9c3f992a30616002c1b4844108023bd2742c44505fa151478780071d763af452683fb1d3e49fc1258d9b170a3ae438a87070d463e5c73e8e7128da11042008e849f2f1a0c2818069005206a47a4c3e52a453ae628185451c9a3a047c88ef3170a00a40d4952f1e8d366e38a85450e0e1a8c75e8f5d094e3bb43418d9b08123d5a74dc6230ca5373e22095eb268d364e2388b8a99cb00041784b859f160d3a406c1ef0531134e25384a91b250fbe25384a907dd134601092ec899f092c14244459e5a129c25493c71d3d0766064805e80d314ac2948069111e133c74a844501e20762267c5450a4e14ac2948069111e3aec74d84d3099e08dc0ec44cfac623392034c54500d206ac5c2444589a615141168b8480d3012409a812701ea373c19e85290a5613142a28ebb00d23a6c01084cf1dba564426887ef115e100c22244cf8a8a3aec74d80211e92373c26284cf09a219f47cb88af088a05c43ca88791d7220327cbc4c52a593a5625384a929a9134e294852b09a63e5a748d54f02e52e1675d8e9a89a714a42958b8509a63b72672ce99007257525c2c403088a2e14294852b098a151475d8e9b2a7a06ac078888e970b14ac2948ce51d2a07642a28ebb1d3606a400392fd1f2e1314267953d088a3e2c5c284031dba3a444448893103e1e640b9800507ce1104406c3ff101954f601483372b8d33962a28ebb1d3614ac29481d91f2e1a0c26284cf07f60fe476e844500523392a6aced1278e3a4a74ac4a709523a849e38f2e9d231314267953c911f129c2548e11278e37fa269c6310a5214ac38387150a8a1a6caac8f9683b3129c2548ee7278e3a52034ce31149a3aec0038f6b094a149c26984d1098a14ac2948e9b1dba4bf4a6a8b852ace3a647499367005600ec9cc8dff0042223c3c787970fde076474880690e96034475083f905e21112ab3cf6b094e12a49e381d90a523b4411a84a529aa2e1426784cd1d6201a414481bd2ace4a843c78894a5fb129c25496009c63001c7b584a7095238c429585292c023dac718852b149a14a476e85272ad20764282870f025e0a64111824b1d324d9c11e802b00764e646ff816f1caf0084ad04e319ed655a452680071c62395c97e8ea9033e14140788e2d0042564e0179592a5fb1c3c097824b03b20a641114e31aad2293438387151c62092c11384e9274a1a6c12582230e1e04bc14c84a9094e4f1c0038f6b03b238fcacd81ab00424bf47264e31aad2001c7b580f103be38c2acdd59b1c3d4e660cf81ab1bfd38c62828e311c9a37e40cf867d2731566e11e9558aad33aec00381df1c5d3a6e25384a91d354e66010802f2731534e25384a92bf14bc601792f0a8db129c252868326e710246ec4a4d800e077c526528d8a3a55a27ccc4a5095201c41c14f8b894a12a41d293489d77076c75d4f7d8a524b9275ec331065a3c6275dc0071c8d3a960a3928c9ca33e8436a8f989c4757841144deb9bd62e7a526ce51080638e2431c4671bd9001e0038e2310c657fc1d1959b094a12a42cb838300c257fc1d183852c763dac7b18f0f29a61fc43b7963e90c7388c73b88651e1e001c7528f6b10c613fc0138397000e21945268ebb066e0bbc3f8876f0fce4a842c4955f25aa0a9cab14ebb87ea3aec7bd861708023e5275dcf192c463aec16c84ff02b6162445887e70f1a373e29585291f2d29364328f6b2c463e2c5268ebb1d5a009c75e839909fe0cdc17787ed10f2373c75c93e51d893ae636786389b9f184c7998eb927ca185c6e74a4d90ca) (ReplayFast.packedGroup 6 0x6b40d09152aef747240d29130aeeb5decbba8fbaaef706840d39096aef344c485d819d1fe15dde8e49131034a3fc2a3dd77128f55dd60cd8fccaee746947f8833b2391445e89991d1034a3fca853d0a7034a06ac84650a7a14e067488b5771aee206940d59096aee343cc0ce9152acf359e47ed576f89fe1424906576da50a03d2bb5c6170c7552ae2c4806529560222bb4c50924355d9e018802f22895d963979602aec72064a515761acd2154cb01575f8aa61802baec731059d5d6e2889530aeb3196c12257578e6217fab33d667281350242fe5755a93a4faaa08c72f28215d4e1b683d08243048409880ccaea30b8c1708354ae9f0b8c17083509a7b34f415082ad169d34f669e829f17355d3604a83b6ae971aa407d847108955d26407884ca9d353a424b5747ae8e0a841568b52ae8f2e8414f8d3eae8b146c74d5743871646e2b4bc22705295a163479696ac7b03dcb424e658e5610ccb1e8e64ae83296456c573f825204c403e9284ae7b122c373573b86ba41c2b9ccad9055e2a82b9bc0330309296652c8a5b054e2af2b9ac48329655cce15182a516cd5cc63dd87caae5f0abc69e56b5ad6a357252cc2a1055a2962b96d1c90cfa4732b95d1c52e53495c33f9252ae4f164c2ea572588d22d7ab91c14909715c862e98774ae3f173c27d40bb817612dab19c72b0cb210ccb194fb79f6e08ec901922f065e407291ad23525615c763929590ae37051cb295719ae320aac1568a54ae3329ac1548ab08983047c2605717863a011ab8ac70d0e0a1ba2b89d1fb24aa0e2491c57118032025ab87c2a516955c362c492d4a8af1c343829456ae170cb479d46f5804a1bd2b84c2a31a495c1e1518d18ae0b071c03e5703a3ba416c1cb91aa900320041a156fb841a341a431c8632df55c062419316adff2d8469082a71af95bf62358d54adf753846f94863a9c23734a708862adf314e419356f781560f42b68d6d11952348c1518b62adeb1cac3968d78ade711ac6ba40a7814e011ab78d015244e0cd49294cb3997632d42348cb2addf2cf459f846916895bb61578d82add736041578b62add340548fd832f244d5b9e80a91fb0676494ab72c539063d5b8e5b3846b1aed2d5614e82a905562d52b70c72f2d65281e50396dfadbe5b8421989f8940f281c51f56e1886e5b7a5c6c4311719281e5178431140d5b7e514843513fd5b7621b84331a895b6e6bd84311ad95a662899698adb311e42388dbeadaf194477e56d585520aac5d056d385520a745a956d1ada22d0414f8c96ada30aa414e8b50ad9f0aa41558b9ead9b16641bf56cb938e5b2648282a912ed5b1e036806b027551561069454ad8b30a42188c1cac8f589cb2356c3a812599ab60c2e705c21012b5fc0e52d1e097ab5ec67f24d55aee244845aad7303ec08e56b782065ada960c46b01f64b02b5bc48926295ad62388d54ad6711d497c56b1ab7e0d3ab57c17b2a015ab640d87e0ad530bfcb5484b8ad5714c42bc56a990325192b53c4e909de17dab52c25b04b2038499756a38e1a1c142e384950dcd0fae1f5842aad43171c373569f87da0db422d569d82c2059412c569b8a6215dab4cc5310ae917b62f885ecad2f5a4427d5695a3a6469c1cb9058ad2710ac21380e306455a4617382e3084d5a3e0b282e70c5a13eab46c2e9076d5a2e06e8281272d1bd628581708d1f0fac9be468b8d1e1bd4345568987d64b0ab43c14314b55a161ec8462ad07494c8fd832d244d03f607e9681a96e51a240bc0a301b2205a1a9c2fd06a5205e17f865f102d59fe8e491b1065a4692b3ec559068959ee39584b8acf345dc19d916aacef039412f441d81b21072b3ac0f106b159ce38287130d3559c613f869cacdf1cac616566da0fa19fc840566b9f5641f419d9060902f205c1e5475f8252097a3a7c75f0e9d59a639784b8accf1cbc2585665890e118293dc7c9049148ce919927aacc73eec866833b21e5598601492daacbf0cc48f5565da5424e0ab2dc0e504b956560148172aadb56543c7555daada1e4a05dd28b0175060e2978182a46b0484216520fa34a3fc419791b0a04f1f1c124500b804a022caae8170a007483c813900b0656400a907d23523d60ccc9075235865e0ce491a52c9a5920da2000c00105dd59660208196acaf0a0c2be5655a61e097ab29c72b2c85372e87790cd06723eea6ddcdcb086636eab28c1030535593e022932ea4f7409493d9000ac9b12241f48404ac974b441795645865643727dbd6452c963edc1958fb8ac970ccc19c90c8ac930e441e4564781d610b2b22cfbd21a20cbc8704801900212e2b21c4372c6758cc25c408f8cb61a32045c08f0006022a02ac02300a958fe1a5803b2bd1015602a9355114d58f69dc84b8ac53226443f562780760c8aaf9d5f305dd3c6e2818f1a9d3b142c74e417f8c3605fa3e6c49f0f9952fe0b294bea5ab142496a55cd80ca58faaacc0272b994bd616492f4aa5f14c4aac552daa5e54b2a2cc14328b13dee0a38f7aac2b00940b846a5858a1a92af8c52b2be156c60139614a94b1424ad854698146529207ec0fd28d1173624a85cca90b0514a42417782be05da98cc2c1263158062889600a9cb0694a724fa980523ea2249c6bb0925586624784bc9163053c99d48af85b222c2452c2d9115d056e0ad88a4ac0300a417749c1ac02))) (q (ReplayFast.packedGroup 6 0x17a43d1585b8a1e1b4c11e9786904f209c0ba55b18a1a56c2c2cc0ab07a919a6299866909f5222e0f794ba8fef128424e87f6905f20bc4455857804a2252c2ac5e930a71cf4308581b8e7a606ac28c5e915e1613e241983690d320c4434480786922ada3fbc7f70fe6201c3f3836500060bbac21c4a1093a610ac26c619046a086ac25c3f51ef1612630b849d093e0f82411c49d093e185c23d882307c111ee24e849b08f5611e24e849f0c2e611c179447b8d9e11eac23d3fb07c101ae03580710f456116250849d0b0e0d8aabfc4a1093e55fac21c06706c96106332937c8e871d0c99c421d8c3608729cbc059272d521e2c38368a5e7008404b80b725e538f60178e3c883f59a4a43841eb07f1b4428385aea947028ca51583d90161374a28583b8c8a192c2f65839858e199c38e55db80f6576ac1ac045306960de0a784bca4eb15b42b384fa833349d40cc58358a820c8ac19c66d085960c627384df0af560be3138224aa8b143caa246298c52189438e442f8cd21c74314842eb05b14dc0cb582b8c3e187438e569f8d7a5a7aa24c5730c213bce0a294489de33bcc778813aaeab1cccbaa58298a2615d2baac1492ea9609e331866109f55c7e2df971eb04b0bf4a6058238bba17faa88c1452a216086b14975eb03f051405087310bba4ffac0ec28125fd606e332869ab0330c3c994813107a9605e2b995f4aa235444060420f841e091ac09c56b302560563979502b02715c499858118e6a1b9ac07c30f29811ede2aa8729013e4c6c3db9318b01b1ca4a81884f10a22264440868530171bf4300580980320e02c03c6451d896016332842c8f9f098c3e758038e7e12eac00c5df013e52c2bffc59707055ff629e871caff7571c2ba57f1aa6a5fc2bfcc55317915fde0b081f6afeb00fc19057f38bbe5d7abf8cd4f053a34babefc5df03da1edcbafc7292ebd528e2f194a32fbe07b2bf7d511017d5d862a9868cacab1554b034af180be00d401d83d495df0c7c560c325007e1e8a55bc03b00bd298e2ce837a82371ae408d8af114c6193454ac7010e161a7a531c6b914c62b4408d828315e1046e35c8a6315a2081408d485d8ad215bc998411b8d72298c568811b15dd1f2e394976081cb0394a6d92c32976595208dc7290d722a542ef86bb15820af43538aa92fda09f453f8ab702f6196ca9587cb0f921eec42e811b26315fb60a682d4afd70b2c10457e98e165f9e3268ec4a93b1cb40a493eb086e5272531c6b90d762b0414f8a62afcb15b42b39330afc7004c1c057e181ba097abefc81b0f795f765c28f6aafb7053ca8457d98a26139c2ca93650aed58463979610afaf04541e457d585422c12be9cbdd16120a7c5f456ff960e2fe41538bda9a7b34f4b7f57d18e5e1c946c04d7196c235f42388d70af4f30ac2388b12af27155c2fe55598a125562bb4c5112f255bd62d2976887d719a41f556998e525bd2b32c6b92cc9596e3029698a8cb178ca32555b8046556ab27c73f284d1a3e334868ea9af19c4b2d54bb8a82593a1efc2df07bd10562508414979712745e54a35894228d29e5c2c129753f56a6b93ca9a173f5468597a71ab5342e13482751a155e9e1368cf6aecb5d94b344d01af4e33d6680826d04ea33d2b62d5fb2d89340668082691a995e163029784af9f5f3c0d481a321315f3e87f819b22b15f368e49131033e42eabe5d1cb20ae0e5c8d257c98e5612d22d6c5ad248f4b441755087a416421c1c59246af8f454c0cd90f2a703068c0d4909a9b834e046e05135a26a475c0cf90c0af8b14c428b8578af8706c43d387dcaf83067c83e56bfad7e4b0abdfd7bb23ca0cc48ff57bda1de453c0cf925281d703ac09d57bb86560cdc91557b9a0f248e41c591fa8bef14c42fb57b7a6864c62bdac30f29b55ece0b797b1aa9e190abc7c0392f1d5ebe23d88410fd55eb61c390709d9714440148eca830f00cc0c357aba19a493689e819f23fd48969269225066a404aa61c1412f3d33ee67d826904ea34427e8cfd1298606ac0ce915aaf53359ca518c588a7714ec0c9540b8e5e502c2ff57a797d230141358bd0af3f5e7cbae578187fe0d627d6d78117e93e967d681a31f493f566088beb04d62f4a7e1cfd5218a5e9c7e14fd5af525e9c0cd8fd4af533fe40ce9138af4f069c0d0909eaf4b40947e7819f1f794c9e1cb94aaa2c34554993901aa05b2fac7a88c0c9fa73f4c8b09107033a40b27e9cfd31f86067c7ea4fd383563f4a67dcd7b04da33eabd1cbf317aa09ac61457a18292050c583579f910e5d5abced3cf2bb93f467e88fbf033e40aa81fd03f033a413abcdc1a7033a44eabccc1a121415e5e7d2819f1f595e5681f81a52061530e88181a5213544deadc85110052530a84ec50d22113f4e84f81a5220d3f2eadc946f2c013f0637483fd0dd93ebe84e8fcb1f823ebc0d18fb49f973f2c0d4819b1fa53f2e7e58ff6a13b44dc0d681a1034e427289bd1372122069486151378356067489b57938a12140c88357918a0a142c2889216af1f14ec997578da1ea0e24872578b8a7607d49974fcb833e3f2abc4c48d02093f7e30c86409f8f3f7c0cf8fc6af0f185c32057858a625e0e2898578af032f8c14f8b14aeff40540d590eeac1f1cbcb07577da02a43bc0ce914ead8b3014600843317fd57eeafd96c4aef35dd4bbc577baef6) (q (ReplayFast.packedGroup 6 0xb9ca3189ab054a25c2ca1c9cf2d031cfc30149cf939e24cc4ad82e305ca0b9c15389ab28c65a044e9994113ce52d4b7b88d2ad03276c4e784791266256c1ae9681263d650617182e50de164feb7b89d2946f64c451b8924af2b16942e389e70bba502a499c1fb12654ffe39480a10bba15549ff49fb828e502a4d7c2e505ce26bca3189faa07f5e540d5903eb27b64f451f872f148964f6394872b147564ee7e986d51fa164e60a39410b26f0e2491d493383f224ca51bca4308d628daa03d793009e501ac9ac2e505ce577ac99c5dd282164c6c98847108ee28cac98c91908d22452a5bd44b296e228ac97c2e305ce196c32c899929e6275ac93c48b13e124ce0fe8932ae770b9c21b843113d261044eb44c1939e234c00d82e50982240c04b89db010e5cea3e5c4370f955a4617182e72907037c2144933a90624caa8ec6652d21520ec9289d313ce177446980a105c20b8cc93948313e21c8cc979931018252c43bb89c7110a54743005931827e240ac97d9273262234aa41d92713ce234ca4189db325e64c6027974f138d520ec9389e711a664944e982e105c6520c02789c7199e278c1aa8545314a3ae423296c0a907279cc9289d30bba0284a41592793ce234cc9289d30bba028400b804900be649c4f8992f13b6520ec9889e3029e520c48189cf027e0d740609405289564c60a3872f01824a243bb8851110a4fb430084650aaa27a4b60c64d2d8164be17282e70d72240c22d8465091a121c4e789e3325b021c7525927b24e64ae17082e3314a0d3ac93d925324e274ac92c5f53249649e02499272fb6278ac94c9ab0d52518c4ed59278142051c060928910a2538c481592585c60b9405a83d6af1703c435046f18bd20f3a12cc0b50de1038613f8667058e096c12c813501c25e2c38e581b8ae6606ac91c5ab281564861c28f46b23f0ab45994c9b96662d5464d591da39a08dc87b591b8dc61b7438e59198a7a19c4abe591784fa4eea047c65b011d645613e94d6ae0b03fcb8259138e5e154c21b8800b22310dc2ac88009e9b0e5c1c58f4cb21f164c2ca871cab6f1444adb590d862a5afe33896beb21717442e084fab213199ca8c59078e6a1a8ac82c3d33135386e26f8e1aaf230e248dc50d7a61e03fc96350d58e261c14351464baf225da486b84ff21a91916322864b09f5640e87f867f2201630e3a098c2b2030b240568079027563fe1578d26aba71cecae958fd8ea2409ac7dd8b320f95a2617183152d1213eac7ccd570866354ac7bc02731eb140c29595f2b1e7142417550c3a18619f486358f194ea09ac53858ef97e609ac5ea55a78512569c0de58ed874e55caae5c5112b9563ae3729878b1d3199421558e7838207dac72c0fb131959ee0a1846b096d32061368c80a9e359a442787ff29e121f60a3967a8daf1b5c43e85fab1c70374b2c56778ce259dac70c1c90d860a6ac4dd89b278d637e0e881f6b1bb004c02f58db8b3a11441c058d989d213842ba58d788a2298a069c0d30f095ae630b9544879302840a082bb09425d74b0387e12d720f2294ac66730390f263ef88810fc2206c3bb8731028a608c2ee80a109fe0f2405f8587010216d494a9486a847508c05e57618cb210d4bb058d5827e021ca4552938b6a4a4c9bb4b498e824e424c6c14308d64db44c6844a96672ccc5aa97331691634e033810b071e02323a6c2890e99529e25394a6a6f71c8c9bd58d189c21752061c2a5097d02f605e81110185602e39487dd0fbe2264440980b0d19633e0a294c9814253247a758cd896e26342264cdf81424cda452ccdf1149632e35d8774b193140c19d8e20b18f50249f658c584ea4faaa35c17b013e177c456946b0181630e13f98c18cce1a8ac5fc5df2c071cbcb019814b17b139c27782292d4962d6c5a9080b177273c4e5801cb17315540d8421d81a20872c5bc50502dd4fde9fb90e4b16b480c1cb9262b16747fc1cb925eb1631c4cbc7825cb15f165c1c05743a0ae5d0c8d258ad82c6057c0f157ff876a5ffc1de52738a12140c2869272a13b140c84e58ab872e43d2c54c5130baa629e27384df0aed629627584e30aed628e27684e50aed628627984e50ba9627e27884e30ba9627626e8324afef058cbfb589ba58633f2c4cd4db2976535ac4bc5170a6a0d1c2bd45238a460beab21c50b042e1bd2813c52b0abd205e06e82c70e3a097c14894d4821f178c40b408f886e1cac2ac826d02f6023cb218897021e409ac4ad71f0dd1624e2c485b4b123129c25483473101623e799840499d333a44534e918a1e3a44bc3588d8c2e0f9ac45c51d2ae557461d28096aa63144419c9530a93f14140d584d1293e5742ab6d56d02e14c36c0a930d2eb9622604f8786b10f193c32384fab10b0b242f9871cb107171c30858818a6a0c7a95cc487257161fe080801cb0fb123cc1b587b87ea4df2c3cc51b0ba961de35e84fb06ee1182c3ac36d076561ce08186c5052d4e461419390b0e314d4abe53298cca4ca2c37d5a30d0d4c5e1d49316b0db0e9cc04586bb056188430e8133085560663828703303161a61418208b0cf1c141e75865861e524c38983cead770dccb5d58638bd25aaac04d80909f5333e39c8cceb0c30c442f883d4a8730f3c1e8870d2871518e0819462b0bf16941db44c18e72121c26096648d7b1af436084fab0bb) (ReplayFast.packedGroup 6 0x105e40a80fb2d2211940a189a5082e28bc50f992512be0ab414f8a31136e193439a86bb27661ba451585a51331105eb4880fb102a269420b878492af0174ba74785855225f4c928956882f105c154899a882f027c51a84310576050c07d849d08ca125415484170f0a1d643be884b021a4fb40438a193282283a20bc2e105c60b9c2068411082d26960a182e305ca24cc26089e71692258c51189ab029a0b04832809f134a619c99149a584c209f43e689a493cf421c260498d810e3dea40ad69108ca205424a89e7146a24cc260898d210f2d24517498d840a080c83280a11692050c07d8963148a64f452782c10bc61aa408e840d131941d602e8350a0cb2d244724a35855a0aa44c949e7947e290c41bc2ad0f85047624e811d0f0a217c41b89e6902b5a4423283c5147e11343e1cb49098111361548986878b0f1450d8b4909820aa44bc43c5828603ec1e284c1089a2d2440a8a2e878b0d740a180fb0e6612dc42588350f86204c1e247c385521f0a226c93309822d244b143c5889a112437d8409078920561ae82c128d2178c0518815146a20dc2068448a0530d7498f50238cce1a7a80fc5cb076d403e03385910379402617182e7232e10248c64fe7804a5ae23e1d69112fd105e8f382e305ce44dc86f42018402017a10fc12f0e3903462889594802f27a400b403381a20a2410f87c326ed005e20b82e105c65a0c20b83290066005c27184eb1fcd400611b95b89fcf54fc02f4c9b82ae142c2c394ff02e928de288961692731d9c9519346882f105c49c82e105ca5ee24fac205098127c6c8f8c9a89f3421c27c91f3071e419249cc3850066006c04b805d127125de9d498030ca525ae962845a882f43bc4bb8417047a08dc019840101e2475220bc979092a23dc17082e305ca0b9c4c982a7055a25ac49984c128c6255c4c182c113e24d7c4c389f51e8e47a420b920493eb1c9496049f1813e028c4cdc8c5135625f220bc2e305ce035420b842912fd25de87782e105ca0b9c4bb897911ee266c4c982a7055a25ac2609463296628dc7e5920a93370b8417285d3076525de877815713e243bc11b899b12ee5d6a4cdc03305c203c48d34977a1de08c411b803302d625dc4fa899a93f30a0411349f5806613d417082e505ce03c407691a72302586417582290fd6518c4388a37326252942e991d2933700cc172899a93e30b5c48682af05460aa450e89b11266130435d993512ba080c3ba94b31426235c2e48a15027e28643979459135f51f432e499b81e246ea4bbc0f1239d24e6172923905ca241417196f713ea0d7410189af053e130245dc0210a16085c0b844f9870e0e5483a43dd8b0e0e242d8403385c20b8cb74974f05c227a4019900121a20f7449c82e1035622ec90643dd85ce0b8490282e523e625dc27a899b044e462411a820d242226bc2208401241500ceba789e912ee13d417282e707ba43a487c80331336089c856820d135e110487e90ad046610048804033ae9e27a41ee803312ee13e44f8826f127127c698284c089f327a485f89392d92138c275893309824f2413f90990af6069487f43ddae9e27a4019897707ba08c427c43ddae9e27a401983dd2b6e06ac0d3819d1176474412591589177138c27585790af607f4c0e44f989c613acadb81ab033a466c892857903fa4f221eec4f5044e0f7449c819d09f244921eec23112ed00ceba7897709ea0b94173901f201e3ef4019899b044e3f9c11a820d204640a2019cfbd257e3fcc28889f12e9e25dc97e974f05c60b9ca7989f905ca403c80f9009117613d416b824b04523f3c1438033135e0f7417887e70fe61d2c1b09634a57f0b9480782e7203e5d3c4bb84f5047608b48148fe704520a1c811c9af0882100481149f1804600a47de49e989c6202a4f1c23b2b95276e11a935293af14440b849d38bbe17744b8c95d324a283a4adc5090b624b4445349038a5e5cda2e3c70b0dd103f623380fc8983171c4f184c112e227c400b801b05c20b944d589d312b662ec4eb8903028627a24ebc97113e2005c00d84c11356256cc5d89d713b6171c4f1846b120527a6bca88d293af1234c9a49ab85c60b94b7b495b92e227c44ad89db091664d24adc5c713a6278c499895b08ce0d74a348815102620dc425890311461bccb3d45c7898225c4a0989f0898324cc104897113e2005c00d84c13176171c17082e511a712541d944c1a57e234c4eb89e3028e1304232897113e21cdc499895b0b925cec4ed946901fa204c4d5884b0d7612dc374872b0c9a27a2b9dc971324d275e2608971092227c2260c38512e227c4c9a89db3282275c4e984c113c5547604f94ed828e02fa95fd94113a5279e205844a93af0b94ca0950b13a5273e2b9834e938f051ca7684b69333177ca0549719206273c4b8987d13c525c64e3897113d21c84c97893312b60b0417282e70936050c23b8999096a212c429885f2a6e64a24e3c93312b60b8c17285d70bc60f3c4e9499988665a444eb4971b27e24cc4ad82c13286278c24d8725028611dca8e89d712e2276c07d86a913325cec5e589c7110a279c4e985e30827217c2058413257e112a4f3c2e105c60b941a783cf0a8a15cc2eb860113cd2666a8e89d71266256c16092c101b22664c0ec66727926072c9fc93312b60b8c172809f014664fc469497185ca))))) (q (q (q (ReplayFast.packedGroup 6 0xda614099088067186c0194303a68a0bb216bc555254d028e4f480a281a72d2410440a388260b5c1b4898712320c0c05180d3046208cc4b1904086d30c0c48880a306d21b941c28369313e13d417082e3139e539a1e2c7272a210c0e16b891101460e14209840701a6082c17282e7140e4eac4d08303130e08344de9463092d0c0e16b84131222101c50380a306d21b8c9c88919089a130216bc91101460da4209840708620b5c50385fb0dc64e44b6542d79222028c20982d7014624441b484e309e20e1420b85d50dca10c4219840701a6119424583c50d96021c181823104664102365d06509820aa446243c5840626ac26082a912fa0f144c1441785c20b8c1a789110146182c1b440a381461b2c17082e5076e182c20b88150d95105e05186cb0826244420b89ff0e96650451082ff05c20b8cbdd91e48e970b84172874a882f028c47986ca81471b2c209891105c20b8c20b80a3102a0d3c2038a07092a290c41b891885770aec160893312c1205648884310826101c17082e3069e281c24a85fb941a20dc48244178826244451d8433148a12545248837123904760da81e28147104c08e881512c21514365891105c20b8c17283b711925bdc51080a30bf6221420b45fb85c60b94b7b8a2105c2206ca0c907513fd105e2d284170bf61c8c24a8a4291931694160854511c6027c23285fd092a12244428a43123228cc09f8bca902b104c08e84170a8a2444c92893314421cc440a88e301421804c0f88850092206cba7941913fd205605484e309d6052c066805d0af1105e2ee85df144264944b0411d8a8a1b2c48880d30416119417082e5082e0474c2f98c6823b1cbc219849f08ca0b8c17288e52756125424488c911d222fc46f82bf01b2197c0a186a901f6205446d83d1079e02642eb811c902b1cbc2ee88fc882f255c20b46cb8826244420380d308ca28542198431143627cc36586c90c9a122c47b8a13102a15142b98a1913a6581446b89ab078a283a40ac2e105c65e2c1aa46cb84164eac4ce849705ca0b9ca3189b1041a25e2209c911102a54a43658491313e0da44ae8491122220543659529313e0da450e895711ae28644e987230906284c3548915093e1194486813f01f62f2c20949158142027c4b8436985c20b8c173899b122a0da41c889b720c5266e17182e7134a266c1c59083081241b240ac911102a279c21a848f2fb6286a4f3c48f13e526de204905e86d30b8417182e505ce0da248ac397071224524d2c2e105c60b9c903840923d5266617082e3066e597a4aec2bb058224cc4ae491585c60b941739069081241ca488d69109b123f642f88532cf523ce17182e105ca0d3c3a5c60b076d1b2ea9482e109d60b8c17283b72fb64e3c1a744d98d9628bc26c8a3109221d2c3958a2889b31364489474b8d96244c24884951452281c3a58a108d97244c5a484c1055225fa069d69101a6244c06988f30d9623de486849512491b2e06986cb12321e14219892091e7034c36582d788ca2464219892116921e14260892502921cd4245864d122a23dc14e82d711fa0d7435d89110dd24eccc9285a5123a2664479499b85c60b94173899a8d97123c24886ca9337490c20492208d971b2c48647859692130415588f689b709f411340d381a6136c3c2881589220e14365c2e105ca54a43654785891e25e226dc2a9081f4d7c26040d381a6136c21a8433093e5a4417182e72dbe1e1407d881512c60c0c154840f12661304204840d12c2080c71d88e3027e62224b1c08712ae238a40ac433142a12545218433055e261a26dc0d32d22136cb6f8a290e562054508867505c20b8c172834f076e172cc52481594520b9417383850e9628c424b9463054e26da3a5c74b12ae23723a5c48b144a03ec232808725f1136e26d84911461136e17082e50d92123c50884db11ba0544365d89f2639136e26d8a2b296a0ab4499895e89b70ab44fa44d9855e25fa20bc4e309d654fa069c0d3091e124451a89330982105c5a48a1b12c608141018a45296a239220bcb49149d034eb4882e505ce105c0698a2528c6122c4db82a71461034e20b82e305ce1e1421880d30606103c2049035047a1004837440fa07608f4200908486070b841738303081240ec89b906286070b84171905f226e40d2069c43105c20b8c17282e701a60b5c181913706d347c420491e286070b8c17282e721b6102487342d785ca0b9c16b840921ce08f4200924485af0b8c17290db047a100491140d38862034c200840905c20b8c16b90c923da08f47f342d780ce13d4171802707160bb43f387f10fda4a8c3cc887906d2131c26a82d72012438c26d9001055246dc113827d09810b5e9a982af0c71034e21882e105c60b9c20080d32462437c8f38107847a44da069c067020e10c40a1849f05ce103c20880d30e4a0abc16b8027071644dc17690fb0fce4d4c951963885af019c17082e7219e3c4490480250d962254aa2878f09aa4a8cb0e836a81a70b8417380d3219e482411e80250a1e5ec444a40d380ce127c16b82e7004e0e2c17687e70fda4a8c43c836906ca131c26a84d906060f0c31c874b1f0e034a3c2c2e505ce28cca31848b137a0a9c5214417902a105c51f8a2116921304c928961055a0a7c52189bd092a193439a86bb142a4ecc3748a3b0b4a1cc44d598d511c5) (ReplayFast.packedGroup 6 0x13dc0b2815f09ca2d244ce8653133e2684493499f89ca13dc329816502be26844cf88c2934303c4859499f81aa262425f87b712cd26760b28161322d26663a382050c0626624cdc8c3055e22f24ccc15f09ca13cc0b185d52e22078a4c9ca41130a0abc48b498b969215da4c3c1a12131260e2aa86009303037cc0249798c9a1a824b1c72f0bba4ff4a8248f18a8a1802470c2f50775035647080d511e207e449748e191c2035414f88ec91c323c406a89631255035647881fd01a9236682597c12071231e39e94488e9f1cdcc4140d591e207ec0b2815f01aa49dc3a788c711c2628a463c8d902be058446397cc91c32d244b748c782be0584be3474f81aa23643a788c691b3057c0b085452f9a068c0d49096918f03540b081652776268c13488e08e9f05840b2815f2ef24eec02488f112b21d3c13488c7303e267a3a7c2cb11e2258c4ac816502c645fc8b288d90512581c4d940d581aa1d3c14098a28e9f05840af80f128f5035613088e111e2258c06a895902be05840fc874f2ee225f44c0897912dd26064bc89a9041a265a4bec16502be058489190ab033e464a4bcc73112f225f44bdc0a12a211d3e13088f112b2151446c874f2c0e25e64d9829d12f51d3e3a788f112b227444e589df1d7211d448048e191e207e43a78a3901aa285c4f28f5108ea246a46cc74f11e2256447088d91222233a06ac8f103f203524a3d0ab046643da49fc2f5069d035647880d513ca246c4b1829f137d03564bc874f11e225644b189c10ba662b403f897f01aa277c487c917053e26ea06ac9c10936051c48789d1120226a4050950501f20af43b892890f0e204c42880d51e9e4fb4c0a82fd082211944ea94ad0859243e0b28161128e0a7c49f890e928f05940b089b3127f541494487df27d6251c49f497f919e25f6465829f117925e60fd88f08d97051439886ca92e30514bae474f92e2058c0b088f10e0a07dc09196190e9d25de13a85550e9525c6301874e92c705940b18293052a04ac38697f68e9f23c40fe89630e9d259681f97971f45258e27284f3199e175249fc269127d1d3e0fd874e92c304c40fb495f809e40624aec5a503c5256605a85f52fed255e1ae94b692ab1774bab494784c24eea478c955128e256415188f0928f05940b193c112ca23c415789548537040c14d493f932a0a7c47c49338bde07da492c72d2a2124862aa891089e313c4a83491d8bea5b3248cca8514fa10cc54049158c324aac31f4913802e193438598131d8924460a4890d8bba1d2a482c1a50356426247ec071012d23de6d58b6f08e2367a479d44732324bfa462c52b0a0a067c2b048bfadd2231445f832b200d23a6399951091cb0aac5c148e3802e1afc361927491bf125437748dd9256232c02789ac91b723ec4dd846b1371235e47a898508d62602464d017066648a2462cfff117f0ccc19c91e4906f008c96a4815854e32b23f2c143028204fc569429b82ca058c362829a8fa30fa4c2047c3828204fc4674785828611d404380ba8e9f5c44c56474b8e62506a393c5130ba91b2e7cb975c8bf7143417845e38fa21e4227ac70d0dd513c694587e489d7199c12e4491829a1242271c72b0961136635d93b289831c2c3754417a426419c1c791f4881f1d3c02b42e78a9a4b92172c55904da5c6a171c44109010b860a393f08577178cb54415190361f641ae97d72879006e1498295023e1c049914017802e5a4400d82e702a2600c48c82e5130e0abc521415185ce0aec0a889868577105c1738151128e09cc50382bb05c20b8c1a880f1081d105e1738151147d0b9e15d801b09ea138c17084eb05ce12ac2198417140e248420284bf0ca60aa4260814d0e764c8c10280f126425d42248c27d05a9113613296ae882f105c17287851249105e41b8b4909820aa44c982e580365b0215dc01b05c20b9c489840512fe0aec32682af14610aee48981511452050c173801b05c225fc20284f509c628bc329872b326a2894b3d82a9126613044af820311ba081449f947d14550546173801b05c2101427a84e312ed006e0a896910036281c5a484c10576261c154891885770544b48801b140e136421896c90f85028e200869e8037054405182bb003628ecc95807f05c20b8c172894712ae238c48c813f16920d3c1a884c10a8a0124c0f8a21324a0f444b093c901324a5405c89a12f6e1dc200dc2bb2d221364219801b148a262c48e8b490552130200dc2bb014601fc23282e105c6006c1a7835100920174c5284171d4a22fa20bcb490982125451a401b8146255c00d8096881f0b8c17391b10812470a15dc2e105c6273c20b89572d221364051807f081e113449982bb0866286c24a8a4f12426504a778a2285770544b4884d9093e119450a82bb147e258432c809f3282288424a84890bc6290c48c8a330e421aa409f8bcb10bd11360a8844d142a125452182ad12311136b4884d90866286c24a8a4f055a2482207c1512d22103c26c441792ae028c00d8413870a025a207c8e3086623920a8c0a3081e054400d848f012d103eb4884d905c6104c1c28417089a5604248989f081e10d45228a4f0b5626944cc832b246d103e2268491141a2414156840e889b105cc9544138826105e24780a30036593c04b44138826123c50d4413ad2213640518435091e006c04b895713e5)) (q (ReplayFast.packedGroup 6 0x1af600b86bc8cd3005c3344993802e61fa4c8c0173025262e00b97e49313005cc134985802e519a4bfc0173075217600b885c92fb005c93a496f802e5db24b4c0172e7d17b600b85ec92cf005ca974951802e544a4a4c0172a29251600b93868b7b005c2de4941802e52fa497c017197124ae00b9460924f005c9654923802e4f42490c01727791ec600b87b0923f005c9b4491b802e4cc248bc017250d243e00b9284803b005c00e44fb802e13ea480c3a72bf923ee36785b2918f17a446348f9833e497a478c8f1140a27f421989f691eb1554c0548f191e210dc2188a2c91e328f421a8a2691cf11dcb0248dda14e3f1c7d848db804e0bb210fc06f1d0e068c731412d825a087a46bc145059d235613a8920919f11b481442e58cb60b92465c2cb13e103863a080e091871ca4bb048c1894e61aa45ec6b92e7920f60a4930c841f035c10747cd81423bca3e1c431021d1ed601489d68f671cccb9147818a2242723afc0db272d1d5e03895d08daf0e8cc4546618cc2601a2f0c7332fa113ce244969e8163005c0f280d5016102ee0a380ba857712247ea429b88620aea122c2bf0f99057e14e9732815702ac3d14155828a1dc494493430fbe22b437b82ce803303540f2801902aa0914104415582be00660aa94130031057e0aa80190e72057c0b185c903c65134b8842938e725252122c155292200660b2816302aa4f042f08245003205940b18155278226fc3c0891a848b13cc101816502c605549e080d502be09140f1807f05263dec46588bd0546230a149c4f30406057c0b181e32e220a4c0b281552782035423297210dde1ae446d864d11ae0a8c45e88ed0f6e247a122c72f01aa177c3e184f3059605542d285d32816091441e89090216522a122c7c309e6080c06a85df0b4a502c0ef872f08ea22f44cf88ec817309a47a8401985261b5c0b2816302aa4f0406a815f040a172410381e312fe01fcb888019121e02e447d88ed051205ec13488830fba1f6c3e49343048a1bf445640b9828a0e1406a809f053e24ac0bd826911061f743f087db0f921ddc3ec93432a0202e4a8288ad136a23744d987570df661943d988c08033081c0af816302aa17240f19711070a08142fc82930dae05949e086c901aa00640b089df120226a44978289054605ec895908f0b6621b443b92a30f3256e488f95d1075e4484893846b2af50a4e0b2816302aa4f0414d87b505260814480875f13511ed60b2816302aa4f042f0c9bb122e0a8c4c24293853605940b181552782178414989bf0f030a8c4c442938536178436b816502c605549e080d50bbe1e044d48289125e0a4c3da96110a8a25f23c0c16502c605549e0899d0f0226522f0c95112010a6e0b1815502ca4f0414d85e111f50a6e0b1815502ca4f0414f829a91830db44dc483d9396080c46a47c38292051c0a18901040622f23dac90108ea272a3d9c46b11451b5e279820509e6055406a86d711da25144a482030bbe1cbc46088a90f7a4d0c429887b27da59ec2ff84651282169435c87748daf1b5c279478191f20a8c4b346d782be13940b084ed02c64294889819f131645da279c4f30dae24043afc2a312dd1b5e279829f0bc30a7447a44f7846a551a149c29302a913ce0b2816302aa4f044d4816502c605549e088fb05370aa44b442938ba60a6a0aac29302aa270214dc0d503ca057c0b194cb03c50a4e149815513da248c1548990852705541498901055623d2149c0d502aa05940b188e70ebe23c40bd82950d4e0a6c143815f02c20ab415789d908e20a4c3c081e30bc213dc36b908d212a40c49bb84f30f660eb43b69093004e1f0a36bc2af02c21b5c41e92a10f1e56e41ff90468daf0ab415780d5004a13cc2e587c313ca1db42ef87230f2e1ed444a86d689e7139427989cb0baa021c10388ce907b05840b1904326ee41223e1c0d503ca05840b183850b96082405b878b0112019c88844f7802e13dc27284f309da61b22f0c01702c60ab40af829b13b211c415780d511ce1d7c478817b050e13dc27284f302c213b488a909b209a019401287c30f1e1e5c950876d201e4e0c98f91490bc220e4c0487bb070a22b404447c382be058484d904d004a56e444a913f0806457a3c0c1df05360a1c0af816102c6427c88c915d0f02452c9bb92a10f1e0ffcadc914085270a6c0aa82ad13b211c4157816302be169436881e3107a0a4c3e18207012a27942d589ca907b0a6c0af816102c6423488a911b07fa1e04887911107123d1a149c15f02c20a4c84b4781802e13dc27284f309da1e02149c0170b12057c0b185a503c601fc14d828709ee059427284f302c213b42858293224e44b41fe911f2b721e3c950937722421e061d4980885270a6c0aa89d902ca058c14980f7052a1a9c143861b089620f43c0810c8c37186c7c6817e91e3265c15688f891cf24bc15688ec82ab080c0aa475f82ca05840b1829505261c2c3af4155840a055447888e7148e2d2406a8a4b0f6e26744d348f1840a23c44c482af123523c60aa89271332264c4cd80d50bbe1c940af8161013e051ca3e93ed29c611944cf807f291602fc2d2877732762214478499f81aa027c0af816303c616949e58951933a23e20aac2051332264c460894912a2055449582a711d922e62d28eb282ab22e406a81550cba538c4764927840a) (q (ReplayFast.packedGroup 6 0xf846cb881f086e222431c49f3876227ccc488f2c93e728745158e6d01c20e1479e8f0508ca1014b0d89f31da128ae1e083b101c2119425284a90a6a4d9c00981df2ffd1d4e07083850a1a0bac3f8879900521d4c7518edb1c3e0674acb475381c20e145158e050ea63a52515c0e1070a27ce11a8f468f1303841c28ea91d1e3c8c7168f950ea70674a9843c18762038423283c10ea63cf4c488a2a8ea70f043c487070e1e119437383b101c20e142878753145a0bd4c488f3907f21b3c7978f310c2e27cc31c8889111a4a8c40f887114623c9c2209487001e6232518d6231f163ac493c8e3e945b03842328a2b1e091d4e1e083b101c2119417487530d9e3ce4515ca2d144d1d4e07083850f12143cb3087ed10f20ba41e083b108ca1d4c20280e108ca586c7688a271e6628ac1de47538a1e08d47ef43c18f1228a45188a3305b61194202988f07b2586c30983c10a5e3a9c74b8e93005208d43a943c18a1e055c07083850782598478f8ecd046a1904444878d0b0e16244facf072c463ab21e0c50f02ae1f9c3f6878d10f2190411a83c10b0e16244fa96231d5528ce50e878914520b6c0ab80e1070a11947548fa11e4614bcb7a96610fce623c3098a32946328743c48a2905b6055c070838508ca623c3098a312dea1b3c7548f230a5e59843f38a338f1a161c2c48db694631b4c7d04a299ee21c1c38784650dce28a47bb4a2f8946129c252960d1bad28a63678f5d05ff128c25384a505fe376c6ef846b171d0bfe07082f50946129417f8939143f36942358b7485ff128c254843105fe374a4f9c4a713e6286e21b84331b3927ce25184a71bbe10d46d547898e0e1c3c23286e70762287425384a51d1e39647458507143e056436789fd13e639c451482dd0f121fbc5138e6d145e39a41fc8e7d14363a042048dda945f03841c282eb06563a02513c0e108ca289a4f9ce8f1d161b3c50f850708ca03841c289f31cda6244516c3bd311e28ae2778f9893e727f40ac82db13e528a607084650a5e39b4513d891076527f62c385891ce2588c72e49f5894e129476996091e890f0625384a51dc258247c243b1943a3dac4fe8e9f078228840cf80e1070a27d41d88a27047a03447874a279ed603841c28f2301a24f641188e311dc527d623289f501c20e147bb8f71144b08f40b787950f2621e44388a238c82135497440d1acc251bc0684a21943a39da50fc6130c2e3ccc73e43c1943e39dc07082f51ed6067c1e087070946129c38a869b2d8a3e521e0cf6b01c20bd41c2870709461c54003869b1c9a19f407883c11a1e0cf46fc4a1f9ed6287c0cf8a21000e38e2510ca1f1ed627f407083852c2d287e0038e2e943b4e9c75d4a0f8aa6155c58b49f58da639424f9c52f25c91f3ea698f308d6305e49cc81a51bf9126671e939a852f14349ed966084bf3b642048ed081c31194507870f10763d7407089f5094612944f984331b8103864fa8465094603846988a0f0e1e1c1c097938d03aa1bb2070c4a313ea330c2548db3052e2ba412f8dc701c231ac0fc81fd181a355c6e282732ca90a5e2518203053a355a12fc4a3094a27d46df86b1198612a46d984a71b72038463581f903fa30346ab8dc504de1cc42ee8eed0f9e0a0468340e1850e038425189f5198612946df84a91b6604d438a8f5708823d0ca51837b02f213bc114825f1dad038625189f5198612946df84a71b721c3c24c961b052e34c43588a1d057a355c0fc820518d6371460685df05ae3b5c6e3820d01c2341a16bc6590e520b5a50ec4a313ea586c14b8d31053a330a14bc70f025e0a5a12fc25f2df5286e73884411cf928667c482351db128465088f94942f5bf45ac4a15847a3e52509cd5508d23572508c2351db5283e4fa84a3094a281c6e48dbf08e22df2503c9f7170611a45bd49f788d611dc6e149f593ee27d47a1838f140d283625384a508824dca4fbc9f713eb57fc4fa4a0783be391a502c9e519cd27fe6158635185127f628085051d1d27de7b8838d1e8527d625284a926923dc41cc8e4693e72e2c5c449f18452097a10fd523043d107632f841c81d701dc07980ea93db52eca6d493985ea36aa2c8c5911272634a4f4c6190a0e1b442c4864111124a843e095a6936302bc4d847538a1a0e4c367875305e5279e28a86971d35279659f847119b51b363ef88810e46177c15695390d9a18024efc2352239276639185ab2a71275e332869e93ab395c26849d38e5e18024e8c09f1351272e09192b09383051c04f872f0bbe207440987bf0ef2212c43d88a903da030405f9815096e54e4300802f003e0e642c484ff067a06942da959f10e9263623a898c8ed30fa421446cd8b52177c0a38565013e1cbc24d82c10fc21f6c42987772686605425b80c1017e22a40f686cd003e0cf40d280650a56216c33c8768937f010caa149bd8ae215ac27d49bb8e5e50aa4dcc3ed080926de11490b2936b05e49d185372fb926ce1ef8e5a936302cc00e45bda8ea16f24d6d5192fce19349b289671df926ae07d8143319926a60a393f2934f07f4ad549a59cf20c224d1c4ed0a6e14d44d0c0470039267e2b688e30d7a04120a8c46d0bba0542322c23702dd159623999228ac7159426285628a7314e4bfe4017802e19124cec0173215266e00b971e9333005cc434997802e62524cac01730ed) (ReplayFast.packedGroup 6 0x58043f887991e32400474041cd8402119407082f5080a28640f0829727ca097c09a871505da096cb0f82fd06a214dc0b0870f025e00e400e932f039a0a62176c20108ca038417a8405143207849f2825f06520e1493f940105da39f47348e611bfa3a1401188252c550bb6070838505da3c5476c8e1d045a069c76542ed85da3b347068e850062069c01095a510510bb60708385005258043f387f1103e1d947428e050062561a12fc0e105ea0ca414b8385026a1c5412e8ea11cb23a5c93f96011dea3a4a0f0c46501c20bd420282fd06520a5c1c281350e2a05e412e927f05da4bdc3ad8a3f04be3c54120880912061e843f782eb2c02236c2848e7d1c9207847c2475b88ca038417a8405052e1c5409a817904ba49fc19483851e323b6c120875b05d61f9c3cd890303364f94740475b81c20bd478c85110a123a040ee8f9085db119420280e1070a1fcc3f382ed1e320bacb0088db0a123a0472681e11f210bb63f987e70ff2209414b8715026a05e412e927f05fa03841c2875b04be3b3476c82eb05da1324947475b8ff220943fe875b04823a1448188098336202250cc2971dd92846b04927f080927d629a832685ff102451f95992aa1080614b8eed052e1c5409a820104ba1c1c5088a1905fe28ac51489f50d3d28a650882ff1456286414b8715026a080412e846513ea15f4ac7860b1452623a515c20114220a5c38a813504ba28bca8c8a2b2fda33d217fca1914220a5c38a8135040209744fe87070946129474c8e6d033628ac34f82ff24fe3b441169519196528ae25184a72d890bfe14b8715026a0974383869f07f6100c17f4a119422286638d880a9423080475189fd1e620a5c38a813504ba03841c287071d02066c508869f1f2a08ec28780d11e3228a450ac60b0af927d619583fb080649fc4fa8e689423100c93f89b485ff49fc17f8e6d065639a217fc2970e2a04d412e80e1070a27d478282ff1da127d6253832b1d2e3b3478a8241045a102464349b581c20e1478c8edb05ff144411680d0840314dc38d857913fa26d410082ff1e59080601c820128a126d638d93bf0e2a0a5ca8c8a2e8e3714545194641852e0c2e09a812701e90a5e1858179088a0c2c07084a709524f1c51a86410616119438787070946129c38a80f1136a0a5c7b5869b0e3627d45088a2f0dce38c451c81ab2d89284618589b5142a19024fac4650e1e1c1c25184a50dd632ca14bc30b136a03c425184a50a6e28cc2bc89f5052e32cc17fce1906663d7214bc30b136a03c432082ff052e28e217fc2ff052f12a4252830b0496089c27785372baa004c1c1829707f226d4320816714550bfe14b83f9061626d429b8a330af227d432084a3094e12945088a1905fe0ccc2048d9708d2366214bc30b136a190423284052c360a5c11e82311dc528e671682351c090a5e18589b50a6e28cc2bc89f5147219d4078864102ce128c2528cb3052e0ccc1958e0c946711942708a3294730c2c4da8465277e563c519c517311d26d60bc89b52fb927d607084650e1e1c1cb5049b58a2a1a5c9df47cf8a6e15e238dc331066a387a320ce770c82219451946418e361f3c185817901c20e1423282e9311e184c270880b1d1e134c740850d06560bac3f688790da6190238dc30b02f2038438d870f0e0e26d4bee85150d2e15ec17a89f48f9f1f3c51988651ced28ce50e8e688f9f119417487cf1466623c270880b1d1e586c1198e6094670ba44fac3fb0f9f129c254830b278e05e4232871b0e1e1c1c20289b52fba145434b8a330af5186e144861a8d63182c9c743b189ce5142185ca211eba0c2c4fa86b10f9e3dac4fe83b10946129c25283fb08063c5478284091b2e36642358b6a861727d41d887cf1ed61a5c28a86b101c20e1428882eb0fce1fcc51c8f5d01e20fec52080312c263a842bd84090a4e0c2a51cc9f50d621f3c7b589fd1d3203841c28a3a93eb1ac43e78f6b13fa27d47ae8f0f06563cb24fec4a7095262024fac4030761219e030801c8f9f1ac41d8840310ce3af4435833b066e1f3c70f486b9d7a129c2548f191e0a0cf4afc8e0c90cf0ec45c2819f01c20e14bad83b10d62219c33a8403170a067c25184a72d8a3c62433c54508062e147b580e1070a1414462886b10ce1fbc438960113ea293478f49f581c20e1436a92b3312627d24eac46916211ac64fe8e9f1ed6038417a8329143a03c435880e1070a275428182eb2eb61fc46fe8765004600bc02b49d59cd2383401789d4944f07dc10449fd93fa077c51c49fd94720ec41fd869701c20bd41948a1d070a28f472c8e8b1cd239f474089fd0a120bac3f387eb0fe621c451f8e6d144e3e6470d86c90b6928f60788a3d01c20bf417a83509483387c6ff8e1d147f102497b4a3d94720ec434b80e105ea0ca4232870f0e0e28f45138f990dda386a51ec3851e0a3a6451dd61301e2384251cca3101c228d617a8a3381e20d42518c0e105ea119425284a90a6a4d9c00997fe852f1194c47861301c20e147ca8f19052e3a02517c4a3094a23dc6cd846b08d22dd2516c0252a8927ce232962e8783582420243b187820ec42898a2f145a03c44f982fd08ca623c1a884e90af128be1e0860b076128b64f983c1143a03841d180e105ea0fe4515c4a3094e12947bb8e771eba3d5c7a1850f0c2e10242208a2f1bae)))) (q (q (ReplayFast.packedGroup 6 0x38632080e1033e572a05dc25f095258fc79640698c82097c0348f63078602ec18584a31e8621a4b11963b0f12129475b8f711c8e0794af687ad2ab1128e25186410656129c6cc82fd05d20d3a185c30b0c820cac38a825f01e23bb4340870e8e2b038425f430b8c820cac1e1825f01c201a4253871519620174553830b19ae20a4c0b48698c820cac1e180bb00d23d8c7a18e9f2c761e2497b8f711c8e1fcc3f39558894b00e4a2743c381c2129c2548cca81770d6c1e184a510d21904195864105d2097c02480e100d2128c25384bf196232fc66a872b00ba2a9c05d830b00fe407c66b48698c820cac17e82e904be038425184a71962335402e8aa70616273c66b44a581c2129c252835d19a519063208f0e90cf4fa4012956a90530a0c1308f511945203627484e10af1202665a843319610c2e12f804900d202844d4425f84be0984185478980d23d8c25284a92c6d097e12f8f5c8ea71e4431fc7511e75097e31f8a1d1bfa038412f8641226e3832320c06907fe3d8a12fc0691ec6097c1ff8e0c84bf0ba4195825e8c7f18fc320870f943a03840348f6308020ffc3878e8e8c8301a47b183ff0c7e190407084a71442143c2b084a90ea603843c447fd8a6a0d423fcc3510a6a15da3c4d1371d2d1d6e0f781e28ea74f1c1a8471b89c215da387d1371e451906776863f0c8203842518cb501c201a47a8828319391c1e1d795a08c83038425184a7196232d421984be8c7f0ca419e83331ed627f479645618042067497844d3865244da17fc19d02e1097e194825f1ed627f470883391e090a5e010819d2b2508be010822f29f9097e194833710d508be9aa82ec83c30e5cbad4139abb21582097c3372b6d038609c80e0824f0ce4adb40e1852e287474784d31f2a049c771822f01c201a47b184a907fe3c8c01481e1025e38b4b1f8f3d065653f43f387f3147e0bfc754412f852e287474784d3024e3b8c070870f025e067412f8ea889a73e5407080691ec63dac1ff80f11e4638b419c83ef835656da17fc0392bdd0bb6010802f033a015a14bc23d1441097e1259393101a088a117ca1d037e39f411e8f88837f01a41fa8f6281c303847764127846608c409c8e8f024e3aea09ac33305fd049e9d38e8e81c303849d38ebb01c304e438a82610e0e01a47b1869f01c20fd40df827304de04d4253812726462f3c6b6825d02f2190473e840909a506fe09c80691ec608bc74781bf09a60fd473e82610e0e129c38a80e10d3e10243408c1c845f04e40348f63037e08ec76e80e107fe3c8c19595b6837f04e40708139037e08bc11c8e8e845f08ec0f0c0691ec60ffc79195b706520cac4fe8f3c837f04e40f086411ed61a0c0348f6307ea098438a813502f209740938e7d1cc2089c07a83ff09d239a4b1883372be239b44349384827301a42008f6281c33e5411d8e8081a34f340cb406994320a5c38a8135037e0344bee817904ba3dac176819f00d203841c2822f080649fc4da8683097e08b476680291e35034612f813905da119425384a501a208ec11683c11dc503460df8f6b05da097c0d481390e2a0a5c383869d0a0a03841c280d107de3c8a12fc139037e3dac1768505052e03841c28ee51e0259843f6887913e63b2411a86191bee18fa09cc25f2c5a06fc38a82970e0e1a741768f6b1bee12fc0df8715052e1c1c34e83f9000e3dac6fb81390c8308ec7bb4139852e038409c8135024e04bc7738e371dde3bc41d28a0d1dd1097e0df8715052e1c1c34e82ed04be3dac7048e2d04760fbe33f84be85db06fc75d8e7684bf0124320422f837e0a5c38387150d45082e951881f1b9d08064f2847708d22cf20e6c23b1e8d06fe14b80e1070a04d425387150952080419482f5143207340df93c72c7e097c12e802b041608bc1fd93e505da1d4c1f780292c021f9c3e095871c3a381438d888e87df0fbc706819b0042015a3a9c75d0eca1f043f8960107de3b3478a871b848208b410e422f837e080451884a92c7e073450c80e105ea0ca411781db05db03841c28e6909a637f40d0951e845f06fc12f80e104020bd414b8715026a129c25493c704ba082c015963f039a286419481670f121d4ca908e0c8417119425384a5142106fe0e68a1901c2080417a8329052e0e142328135094e1c542528f05037e00ac1059609080a4f9493f8e6d04ba00a4b0080390fe238443b2958684170734070820105ea3c147988a1906520a5c1c281350e2a096c768822f0eb639b49f28f3d0d02143430c82ec837f073450c81bf04163b44117c22f045a3cf49f28e6c841706fc0e680e104020bd450c8465094e1294b04840527ca08dc73641bf839a038410082f51e0a0ca438d8297070a119409a84a70e2a12941058ed102ca582420293e524fe587c3118e6d04ba0a1cb0085370fce13ec950932f2b7616040f28eb110ce06fa105c1cd01c2080417a8f051e6228641948297070a04d438a820b04b61d6c73693e5305a3cf474c86810a1a090448a475b9d96066c0d38e992802384212fc4a7095227d20e6c25f039a3ccc2748715052e1c1c1fd869f01c2080417a84650d620eca176d3d70c7d097e0e68f3309de3e64070820105ea11941de81cd1e6613a438a82970e0e0fec34f86b083c308bc1168e8e839b2864070820105ea0ca41c28465080a4f940e68e811e32) (q (ReplayFast.packedGroup 6 0x2ef45f4826317a11f0e5e18bb717462f1c3e18bc097a72f4c6068c0917521f0c6054e95acee60d4a6d4c81a1fe06b47de49bf937e12fc13a8c809d2711d47a84e8f8e6e1ba2745c7a330693a06335825a9cfb19aca2d4e7980d657a20ccc14d05864c149ba81989cef168c27d46bf8d861afc4de4e718e2a4c82736d3bf2a1d39a6394868c9be31cac3908df09bd7143428896f52215066629b8198972737ac23b84691725398638987050d3d387e162813b0616387a72ed25520360ce49004e5b9fe20ce48d24e4d8e16393272cd1a50cfe480a72bc9890d35394623b97249c9b168c3354e498d8a5942506c7411419391e43494e69c7f0dc43d14425884a0f340704a198e82286271ec007064938ee51481909c7319ac09d4e3781b6011a718c4a7032d38be0a1813f150138b62ca8e1f8d7e13ea70ed4a70cda13ea70cc47716710c5618a85429c23498c33f925e9c1b12541dd4e09a0b219f482d466b8cde19ac27d4e0583ca03542f985ef133259ca6ffc59d027537f611a9054884b010c2124df993121a726fbd66d20ad378e2db931c9bb7006439b885d0dd1375611c84be9ba705e4037862704aa273c27d4dcf8e6a1ba26e1c70b0e021a726e0cbf708662fba6dfc5290df111164c484449b6f1b7c43448a58a0a229479d46f98a0657ca20dc24b1f251066afa86a10a362622065c0cb018a0382089c84f109620ac41a841908361be4089844a9b3f1cd448d86e69b371af422d4a45948a2c026ccc4e7039d34f6ac1816c9a631b5436992629a2f100c8e64d138b0e590a14dc29b097d33d64cc80ba99ab161c9644cb980f201d438e4cb3a62a0e0a655d3ad07712dee8779257046a463a01bc3ff006d290e14681e2946b189c11340a5a5fe4a54299857a806f029402c8036933f1c2438b869e927300540098567133d1dee30496aa88b316741c1403781e200da10ec6d50b6500de22c834d014a00e428b8a430af614cc97f983116f61824307860b306e00dc009963f2ae20e140fe821d0e2a32cc14386c50d4a0e0c1dc81db03a632ac1488829027a28d465c8cd51436379c5cd8d131ba6377c49c8af701f602843bd4cd5a4aa43bc8b992390a1632fe2c49292997336bc6f18dd51a2e37cc3e18c7e996702941a68a4316f6563c01c85170af614cc97f822508b2182c655c403195532c625f829b2492463c8b98033247132aec1b927d0dde12fc5588ce7179a32341728cba843b08141a680a50072145c2bd853325fe563c30585f92ae20e14162806f1eda3bac11285b3179e3b5443682410f8208741fc8f5288b32dec30584591eda1b547af445996f608145bd860f069a145c521857b0e2a029401c853325fe60c43058035002655c422c83b903b6321c6558cb1033626fa658d1550daa454222cc38308b21c72655d1c70daa472a643d0f50daa43c25c5d7c3059d290e5bd860f08061a7c54a8b8a8f9b290c3e64b8b814a005428b8989274e2dec304860b2ae22e2c0f187570b452e2e2d081d307712dee1a69837014a00e401a85170afa15e4be2929509d214cc5c580f12a322dec10481f7038207441129277166634f44658477195930760858b329717145c1a685790a66149c2be97c5014a00e401a802b01e245448e38b7b041207940fb81d103aa074c878925b20f60094285819b2ad92dee2018c86945f1af423048e38d720412433c2c511c604ea404c06710cd0a6e14d8808814b0d3402f820701490a6e21b843519a9029660e83ff069a2dec29984030afa017c28b80a501e25462052c5330afa14dcb1f898109da13a40788c87282a4a5434f801d0e3e1c24052871d01fe01dc5178b8b1196329c6518c9d194230dc0a1829a990f0a0c3a0869e983b03c42018b7b0a6614dc27492ff274e2f2e11390b2948b2e8c5e08bcd148a2f1a5c7c37508b92e2e5808b3516622d0459d8b1b1e3a2cfa5c4d04b0336415a5b6c47708d22db25c2c0ff00392dee1a6805f0a2e54fa527c431194528f628b834d30c628f251ad833300a28d2212c4251955293607380ed1465292e03c83809493144cc764a47af7e5a0a522d76329c5290e134817b02a9290616380dd01c128fe3958147009e6442054c14b0152038251ed85915e128ee1f496ba94730fa4244951a946b145c1a6857a946721ac04b477b89420afc21a80d90ef6517a518c5112cc128be4a28a2b816207da514c041007a0382510c6bb0dd5287603b80e09433199cb384a1181421774a5847b18f621c9a506c6650d45281e389853d01560c8a4fec50b02dd26fe5e78bb7097e09ac5dd4007800e26fa29cc0070a7103ae00380ea935b001c4d649f3800e64024f2c00721ad273e003990e936b001cc8d492f800e60ba48fc0073109205e0038816885f001c2174915800e51b2447c0072ff521ae00396c68c53001c3144869800e60aa0ccc007033120a6003940e8f5b001cbec4789800e60e238ec007258d1c5600395c68e1f001c9b846a5800e1a92313c0070c4d1906003892e8953001c9d044a7800e4e8a251c00726c91116003891e8787001c95d430b800e4c0a12fc007256d06fe00392b48277001c38e40e1800e04ea05dc9890d3d022600389bf0645003e0078005011101a65cb8a06800f3d740038069081206fc7ab4007800e02ec7b584450c820cdc72380e103b639da003c0bb000d) (ReplayFast.packedGroup 6 0x54d4bf88cba91f323e48aa4a2da26e28b27d1c61126725b321c7cfa321d60e3a516d061240628b4866512b939e1c9a893d25922a2067c87851258a8a24fa74fce9f2155223627393a512652106420888ca243480c11a9186a23b44dc7975115a22a327c59c82ad1991446e44581e2a1d320d48744947928e446611e823123293c8e2df8f22a22b23946ae82af16b1239615488e4a2275d1c5b251118e0a07da887d36f0a7143fe89b9039072a43c287dc1f70bea5be287cd5db07a543ae1ca97aca1d303ec22450e7934e078a871c19b2eb5437ec8294baa1b713749ee4315862a246a849c73f31811a7638b87090d39412682490928273141409c50d78b320dea869cbbb2eaa2f1a868d42d261d433e25f90cf177a155465b50cf8ab25fe2865d8eb0dca386a864d0cd315640e2290d3a7101614843504f078e763c1a6ffd6a710d116662cc8dfe8a4b174429250af9c3661e21c5d241071642021c7d061071e47ba462c8c50a0a5762842d1ff210a48f2856c9453161429eafc957d0be202aa718c7891c61381e26e8e06a13f41e491c838f24a1426e84d91ab065646d284ec5cf1bf1426e19883372341426623a8b74a12b41bc39350498ab241246bf5093a0922fd2846c7350dd538e61638e38a10f430c89b91ab0cfa46ba842c38b20f91986330899a9e47173c7915083a27a412c1c59146a0eb52ec1a750738e526352337c66f28a141be27384df0af141b636894aa8d371c2c380869aa0cb4194ad55069abb661ccad55065b0e6588238dc4e90e35418e1f68d9aa017141480549b9891226e44ce4f238e6a3c8a82fd20b1f9643f2507ca0f173a156458a504d8bda0f52824c5570aa62fda81ecb7f0aaa2e0281bc4ef31a10bc62aa8b528013140c00482f0a06740dc81e90d3071e40ca81ec387071640f281bd03721960e548754df1847a3f2a5c9c4ab17250666252819890cf1cf443349ab88d626aa4f8c0dd13e127a611989e892b70e5c4ad42bb80320aea5c7c13314691ec62ca87b093ef11d44fb4a3b8e5237c2360c6c1147528f651e8036820304045c74a218e762882823c3a911f93b6e3158edaa0870d2cc3845c38b8616e4820c01909f5129e0bc84a699d3008c674503f8e5664424adc58912b540ee394940ca06b6434a6d47ad88ea5842072c67101c9164e2c987aca0630f4ca5d502998a62fac0bd8cf6a03f4b3c0c5968e9bc70e146f15009a6964952803d79123953fd62c48efc9cef006473b4fdfb1f2356a075c07301d501de03980770e39114e22983b69f2f12241de4ea79d4e43ba7cacf951f2e0aac1568b3e9fab08f411990ae9eaf3d5c15482af2dba360a7e3cd5d08ee2d6248bc25b2d3a245a740ce8102c2095a7d8c39b2e9212da7d1d23b20f60e2c8fe4e6d9cda15ea7d0cfa11f4609c478a8c109f472fac1398d5a9f432efc78a8c9e9f3f5bb45b24f999e2a2cd41398b6486fb0dec1be84e700264cba7cbcca7055e2d827cacb9b1afa0aa46734985ad3a261207ecc37191e329465380fd19413e4e8e591a50726471a7c8c38923793e2e116918e9f132c2460382ad17d13e1e39e869c9f0b2ef47bbcb0905522fa27b8cfef072e3fe2217c0df29b21c5c2174d219eee3dc264acf85192a329c1518d20992b48541548c949f0b2d8490a8b4e9a5332bc69482a51b1d3ddeb7f82ad053e2f9a7b8cb192faa2c1a7b5c7210c6a1a1a7b1cbc718560abc5894f5dae1212fa40ac815191d057e0af98fe9eaf3d5c21b96d516c93d5e5b5843316e539de4908e7690130e444044f5393163a3a7a2cb37193a0ab465d4f439c52556c7cf4f3d88e611d45b34f399302037cb1f80f49e671994c834e1d9c3a04ea798c98b09453cbe85590ed21ca00cc85240a9b1c6052c51480a9265d3cb639b86ec9e4f029c00e4f239312395c36c813a996732cc27d4f1f8da2407278ec30b12f905060a082ce9e33290433588169e2b09bc13a84be9e2352ec7d749238cc21934bf3870b0cc6248c7474f0f8d763a3a783c6b902753c1638686ec920b5e944829159033a43fa2f2c6110bca179c4cc474fad461d3a780ca4100f2254277ec509248e16c277ad3591fdd3bce85f91d103563fca778d55d02e93bbe0d3819b1f9d3ba6b6b8ee89ddb05e40c984a780de129a774d45712413b9e1cb8f4699370b7464d4ee58e7a1824349886693db27b4b3b4b6d8e021c343084a1fa25e06947f748f791ee2db450f4ee3980e300423b8b089dc304a403e89169dbb119c23a8b109da311cc7684edb8522089276cca3505293b5e24b84049497264c5254ec19fea475c0d590c08ab7140c760855a9dab11bc2358d889da730842378b129da311e45894ecd977e2ee45e08bc7174603f45e24cff97f633fc62e4bcf9b0a2f3c6c6442f885e60cc27d43158cda0c52765d3f720713b2628e82fa979f10cc6c449bf979e26fa00bc019002e1ba2762c64d30213af639b86110e1a3f0275dcb17160609ac5834eb78e121c6430840438086037c1934eb38e06578a758c29502090e961d2932c88a70e0c22983bc9d5b01e44c983829d57437487783331f753aa61d295a0912f225c34345ad8a121b3c2d64cff82f633fa753d64521993a8e00c801c9d430b1c27d866b0c4e5a9274fc61921ed3a665f58c0d18124c245d44e97a1ea40e41c890e4976f406c0d390f484c7))) (q (ReplayFast.packedGroup 6 0x3f410281fd026a09142b3856d23e23c747da86090c1e006467a93a709de10bc17d83ff080632ac54a837c885f081c00c856d0ace183c67a8609085e22fc01f8325310256243d1916703c510be2b381fd03260814bba8262848b26fcc4c829b2d8a09cc13796db1ee104d607e86090c1e006409a856d0ace091417d83ff080633d454a886509de32ac1bec5a31d52078a122c1351cb6159c0fe8f1d032615b48f8813326ea03f4304860f040a081c00c8cf5274e28d4c70977917ba300453b8ba717fe2f445848bbd01f20834bd0809f048904d609980fd0c12183c00c983106fa145cc4b840307f24efc052842f146a0a6cb628865026a3f840ce89df2f350df672d80fd03fa081c9d3837d0ad22fec6c68d8908665de48c48d848ad33f0c47e97ca86fb4e9c72d80fd040a0df414d96c52ef24efc28a88df225d0df61c293a703fa4624bbc89a0807f0c94c40803f06de1e8a12acac1310103f630786090ade15a407e825522ce0d6c10285730d1a3ed49ba81fd0032202c4df8fa11d4216741be81cb10aa0d1c1ff840307f24d8422f86e71dba2914a38925c90ab04cc9ba835129764eec363c29912290df607e81fd0c1e18242b480190ade08142b9868d137e3a842ce825510163ed49ba8ef5068e0ffc1fc936106f9095617a81fd06a252ec07e82050ae61a349ba85690ade18243078019137e3a849dd84ef0b42167479a41cb98522fcc1388bc681fb1a347da93750ad215cc2b78609040a00643d186c710aa0d1c1ff8403145e202c7d080fd03962f1c5e0950b1789072e0fe860f0c1215a400c856f040a15cc4df8ea109de03744058c0b03963a5c906822d047609548ca4c0b83a642cc7ec822881fb07f430786090ad200642b782050ae626fc7508f152ef248347268255039242cc07e48558ae61a3436388550c123ed43d18205040e0d444fa958923da3e8242ac20503fa62644df46c785ea1a342b9856f0c1208140fe801906a20edc1d994bb222626fa346c573040a151410386c710aa3a64346834707fe0fe43ab9483240e3fd2346c35b040e0d4417e902d1f2630346088beb14f21cb49f587dd0fc2226440d83c718120c3c605865908661a32816c20708ca411cbe5902c9d330bd485183850d8e0ca41de81db1d31428e1c288550d8e15bc19483a110163a6688689a19fe24694a9890ba90ab1b1c7da85730652182410281fd0a8a081c3d1885513423a641a383f9290647d47faca79181a304460581472c653a662fc8fc31d3246947fa91ca934311941ff8fc320592156363813328f20ffc2b4856f0c12183c00c83b703a6428c42e8e8f10d239da363cfb526ea15a42b786090c1e07f42fc920b134248448b3880b0d8e0d1c9b083f910aa0df622f837d2ef11b1e19483511f2652ec3635211a41607f42fc82f5070a0ca41a883bd2976074c0ed86c69343482c4d092070ade07f4905820728f2202cac4944f2ef126860fe860f0c1215bc90594791342202c20182052ef248349da9114a41b15a400c856f27263a8470f98bca41715bc0fe83ff13430d44a5d880b2ef1072e02381cb00fa25a44d041cb83960072904d25520f20e649285207a396471c902c39920ad47d68dc91cb071a471a8b3d3ad134e576cad6862730e532ae0e98caaa00f55740b84fc3a00e469277ac35129765de2363cfc30d8e3fd477a511383a6024c1d48e4d130941668d38ff323a641644ad9166a21b469cbad90bea14708140e983a91a423f6600c82c51c3e1c2c73b862705291b1e851910d033a3f622f1d747222509ee13d85e302e5167e2cf86c6a2e719ac0c592fea20344048b951f3829a1d149914f1d80321cf49d586670d3e587c3118f1c8267049409980f4a3e31cf406f98e907f6275a854cc0517a2099c5de509196f61f0a7dac12327e93e96c788a8497872f0c25f8433178d3dc678a8d4d04e6327209ad0911f6a04d48544a1fae063e9450f8f71072e069489c51a1a17e3f2c8d3515987aa02cca2751178e2a13ea827c517276d4096335825c9f9f445c812904f1f9d44ce318980c9f4f17d47d350e18cca0c92812c1a303424092827c1ad03424562779cff323a2469c19d96951fe644cc8e89059234e0694c7b4c819de632040d491a09f7b3ef419a90e09f4f02d40fb4fa59f4e3e940d681a1209d47b6305931ca3d7287c8d5443d802604145144303860610f28f3d6a52725014e0118052a3c7140c28491dca2d314542bb505b8b36167c1e15045a2d23f640d2910c9f4f416c7d381a5208947562aa91d6a1bf437c1ab51bd820a001a8ddd4bb06a1190e8ee8ff90356431231ec643099218f2818d031278d4176c1193331e9d3826704905ca36f47247f881ab217546d6234950d1352212c08a883527f146860d39024a32f4f1c1aa518f85ea533a8c6c2f51825261e77789869fc33ed47fd8235146a3f8285ed79b218d42de514944e826b42dc09a90bc8a7f4b0c67e8427085214fcb2c5189b1320644a5d819301c660ca8c0c5350af1261e4c38fbca20308dc11c9100a2e742fc11e91d4a2bf546c97d9872a2bb1d049914d3f85460abc69f514b8d7e0a52889d1131a4a0a9c6c1512fa25e353c8a4c2af16ad3ca61958f2888a30ef41db845108b145066c78d41055a2da289fcd4d0aaa352a897c2ab05522dd2887d10f064944b619b90f2a1d7) (q (ReplayFast.packedGroup 6 0x251c7fe8ead082e32ba27cc66b1f4e53040c59685288d105e81984f9231212fc89b8bc3082e19f40d5900489eb1c1427a52159e8e3a1a906d20d162546268c48f571da73b7476952119a820aa45b4520d9502309c5d790731851482e382854289831c0c2605207841207d48fbd7e105093c8629e8539123e3c826ffc2c303f237fa869c90521a547d6bce95fc9757177c2ee8baaa3e3129c4cd51eb9e163d6419c83371c49478e7f690449907320c3db8bbca3bb3d1421551d98a2646028dec01903ba173c2df86dd0dc646f2602cc0517f51ec629a93510a2607d49e391a70f460e9c3d84c0594ee300c5848c0520e62e9a8e9c359272a0d428dfc53313691fa6866913d033a3ffa0dbd66b2cc659e47d487811e8e05d4032878f0f2e1e54950876d10f2056c0dd81b72ac647dc26a87e8a37b469ca3d51b3834a37ea8d6c50f2aee05d28d5d23d067640328d3ccfd032a38e28d1cb0b17d6530c60747d78fae0ada8cfc2d905be47e28cec715271d465600c85cf12361baa148c0e1052208a23c0c7810a1e141490c43158e1a0c528c4d0331fdb08c411e8fed0356467a810d8030ffb4e3c3fe857ca0233e9c1044fe9945608227eed0211fd23f740199010a2cf53dc6174f1d9e3a0822443c8872eb944e6c2092c3050944b606f842b21c31c0c87051138aaa17f2887c55526354436ae290a0a20b1aec49750d9a1b240140ce9142a1c31c2c3898e1ca147051ca3e50a1832638ec76d84a6a12357dc111505997922f1c5378ba30bbe64e2822cfc5221206948504fb39f8a08cc7d9502d85a20b4c9584ff9810e02f27fbcaa519922efc6628c3b190a1c8c04f93ca9feb17749bd4ff399922ce41538c92910f221c2fe4fef9fde0894b53892e9fdf3b64b5382269fc344b48664fd98c921b6429c899a9d6310b43b4870b1d613f568b5918723de00cc8fc4fcf97922f1c5378ba3131a2c027e1cc3b190a2a945df87b7198933ce2c98726989f313c5f3817b19e53e466418cb7177a32d45518c39219e4a925a7cb9b054a2d3a7b8c02720713d5e7ea9105046246727a2c70b0e261c5c70e4f35a98233f47d34f1d9f4e33f412c485590aa16c272fc193094e1aec72f4ebb89ba139c27482291cf9397e0bc806f0326064471d84a70026238a680c1a7035a440a115c22b046e397a122cbb916020a7c5dd40fd848a03f2640d3e51179168e24595da86fb2c1c0438a7481fb32041be8207003203f478e85a32ee608142dd85c503ba3a5c7d78d0b1d763e94043966a8b4703f4640837d003208142dd85c503ba3a5c2d183591a013c762e580fc9deb443c00991bc9de70ab45f64eef95b211dc52d4db99b8e10d46dc4ee18e561a12763c91b0dd101ce00380e100e6007274cc90f008d3a5e33592fe9cf3592c2d94e5b97762f34726c2ad160128760398a1c9b0b16cc97789fc99570c9471e8013020932060ef80fc98173fec19c91ae97bf198c87045e5803217925e0ce6304623b1a2cfc28f0b3d287e39e801910ce2452071c0e3143d2b063688f72948b38ac3688e28842f162410b49a1872e2682517c23d235d287e059971693bf5c64b9c8a5a93ab44bc7a249a1804e562a4c3c0750701215696882ee8b473ebc2fc91c9217614142d18fa902e1190e0988ee08b471e443a8855f0a5644c2131c5a304c60e4c7c845a3a35a47641c391be86fb182c07e42eb88e2379215dc47713a9091607e80190267182c2dd841881fb0aec1be80fd03fa0814a5d85a302660914919842e848b04cc07e837d03fa168c10282bb02f201bc9ba8fb505d60912099c37d03fa52ec07e85f92cfe04cc8e88ff323a6469c8d980232ede190c64095a9217d190e0e881db20b104ce07e837d03fa52ecb3f85a323120aec0bc806f26ea3ed409982eb829e290471d4133840a081c2fc82eb02662f3a175d6c5070a0bac9f288df03090bae325864310aa0bac3f588710b661b240c24855a3563fbc0d590b48b471cf486a937f0f123bb22cec1fd297515a6324865109f50df61be80fd0e7a4354308437d840a15a41be93751f6a053c52089be86fb15a407e8359040a17e42d1859d06fa333c7c4459d8b463bcc0ed859c8b473f3c7d7837d03a2076c2d14569840a07f407e856905760914b73842e8d1b22b40d080c08ad3081407e85f9057615a40e881db1de60df47c285a3a3d6411450f91e305d61fac43892d91ff244e40d291dc8ad33ebc2b4859da3a23fcc8d390bf0adf0cecadb45699f0a0df61be91ab067a3fba1bec33706723fda15dc0fd06b1098e8d4838d2345085e285821702e903f6a9480fc830b0a6c7ab8f94826b2efc5ef82a5182504ce1c2856881fb098c0c2856703fa3c740c9856d23e20df409a81331f6a03f4304860f040a006467a93a7146a13bc4c382bb05f6100c01f904d21210aee2c08193040e17e472e88bf229e372c01f82bb205230345d48a79117613c2131c1850ace07f478e819306fa04d407e8205274e261c131418586fa04d407e8609040a07f40c242bb870a4d2cac48e79012d0616ac78fb526ea081c4df93a7047e6264217856f09ba13f428a85171cba22fc6e594bb064a6204777914f00561e8c0c28fa12b124d2a0c2c5f9070a0aec9f3840507523ea40b8878f0f261e6c43895d7030915be9df80a4885f3dc45f48bbd04e230121bed1c5026b) (ReplayFast.packedGroup 6 0x434a59ec46708ea2cf28ded25d0cfa49628d3cb13162e10cc587403d99fa096401e51a3936217b43d1518988de11e46bb5163a30a0072890c46d16bd43661ab804521be52ec4f9801ca16348bc80e949f24c1428627a97269c0b3814142508fab9e13a4aea507393620f5282cd121219940ce16282229c7f00744d88e3ea05f042c81c5021aaee05ba7ecc6df1fb10ed615483b480a300840284f19887a4cba74ccf190509379e14789148cd319a4a6c4dc99b9211bc6f34dc58866335a447c6d90dbe223a6ddcdbb1b8934fe74c801c96a734fc5d082a516a52d3e5a782a32e5d0bae1758df29fdb37c480e4fc7828612e2602cc31185211dc58b4965980e25945de44f3980a13ca7e1d0b1046644227d9c3151c393e7e25f8c41167e338c661907315553e469068c0c9e43048ca844a0580d2281277acd2116262c64a1682ba9923324464e829f166d3ab679e8fc69ce30a745824e058cd647da679c99b123618ba40ac43316d51ff603a95dc8a7757dc3e2838081cb4de4a7340a981e2039405487fd0a760a46b738291066e0cf47ff4291a3fe0ce480c412d849a093c148812d01c11a4e34988148ffb40843fe848f0e7e33cca138f029bff54cc6ff970f16e937fe15782a31a5d14ee05480e501e24d7c29d4d3785860b140af44f9855e13e260ecd4b1b5a2cce1568b7091975b547cf4815847a1ec6817819d22c51e066d782af16e51a4e11e85938356067c7eb4327a3c63fb41198fb3211e06948584195a9ce61f481b40a981522d24078819506520c9c8ec88be864f06540ef80f1015207541938593041218a600c80cc8b27381451543279ffa0a0467e419583be03c400c80cd0329057e3308b331196057a0cac0e513aa082400c80f10152077c7928781032a164c0728cf30a261a5c0ea85a50ad60d444dc856b0d26006413089df1f2a051c7d39685064e28ac00985d72ffe11947a8940b2dd632a20cac5930d32144c34b87cf06a226f4a5d8195036e0c3c31487b108091e0607280f10a770d644ea41918a261f3a01ed4bb032214ec01e83d68cc3232c40a8b3289f30a9458244f397060a945a643b5855e2fe20dbccfd2d124f1a054cfc30afa02a42e085d101ca03c400c81d503ba077c0db84f921b6539c30e93792d0a0a1416182d104060b4c0fc8dff032613cc77a8ffd08020ed227cc0a91f8615f40db838501ca03c40ee81df09f20b0c168820305a607e43308ffd2cc652ec7d4878128f605c43cb87ef25b63ab48ff823d219d19867c88c1d1f221984a3d43b5876a0db469b4661a142251a27ccfc30afa0a140dbc0f10032077c06680e5036e539c13e87490cc106de13e82c7015217042e883851f860394078801903aa07740ef820903ca13e406e8e71074e27547568dcb047a06da738c209076a101407780b113e6097c22b97fe81530394703938f206e3f0c07881dd0b4a539c054820303f209f40c9822728f6251c25f90591f2210dc5e340a9815203947e181d503ba0a1424b93e1206e539c703938f092e57dc20b90cf0536494a054c0e51c0e4e3c07881dd0152080c0fc903729ce381c2d2827d0326089c7388e95a8f6251c7e74e71928e3fda054c1df01e23c940728e07271e3f0c0ea81dd1ce251140a5935d015202244248ffd1f1139c6142903729ce082420280ef0162290488a838f00f2115cc574d378afa3e4447b8fd1183b301c4b2c2af161121267e8884912ca4452602c2af054634da51dc6d31d2125967ca95f7172d21267e88c1d12c91c9651d87250e5e37d2330c20905921874311920710d1039666780e48717553c31e40e583be03c4792838b003216fc2e780e5131219342e981dd2fce4764406877b117e128c4da86bb0d7210149f3980529b60894098904d14c6251c1c78cae871700642df85cf01ca1cd432685d301e207540ee81df0652244c424883b0cc2266c24585450c260d4479291a707161112516cc9f16b20a8c68d4901a03a06748ab438b8bae006433a85a504c22d2406682091f4e24041c591a31d963a54516438b980a3b2c516823d07164362602c46504c239c47a88c05198539c66a88d5715963ae46ac4c0588ca0aa47a88b7c81cb333c7e180e50dbe1b6400c85bf0ad2129c37285d301e207740ef8c05003216fc07285690dbe1b6407881df1e4a39c47908ffc96970a745a54c059e4a39c4a3d8c0518022fec23a8b089f8703c48e94eada4c2480c19d901c9d2b56dc11e9202980b47f448fd5b721e11b7611093c081cb333c07244178452251a0dfc5d309ea46547838311079e0f5405798ae81cb105c0fc82d304060b4407891d30afa077c79285d303aa07740df80e509161b7413e8fef1cbe4f044a3947b1d99039626084f5080a28843758f07122a18a4531894727ce0e3c25f80e51f8506fe20b82d101e2077c79285bf0ba6006448f8c05136206fc7a483d0980b077c0788f25082e247c36e81f905a6080c8e9857d0ba600640ee85a529763c844cd868f180a5b9c8de96c4980b15f4a3d8c04923f0b4c26084f5080a4654783862927ce0c6ca6c441781e200640ef8417019b052c4a480cc882f03c40ef85bf0ba6173c0ea81dd0412474c2be8f2500320a1433584f9082e1b7437189b5123e481c4a281f52d7e0c7c110947b1ffa5f4a20bc01909ea02c4515825f049660d40c489931d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10663058418911b0f4cb58835931d24b0c098888c9f2321a42fa91f5006749dc0194df99f2207540ee860d0b8a17242dd86070c1654a400c8df9031a12fc7d8849705d60c7a7d8d0b32bee4b1471c94529f3f514c5e590b3058a189a7c8c01900363e443a08f9f0b7e173c05d4f9f80363e443a0879f03f207740ef85a5206e1a847308a950ae21e24776957317963fdc7e797792ae25d0c765819b21053e4600d80191f2216fc2e7873501753e4600d8019206e2a5473082091f22089c455815e9f234a54333945b0f1206248b1822897732ee45e682a117753d165b0846716bd3c7632486d90dbe47c2517c237145d1b8e2df86e32139229619688a4944b1b445124b3d837e5a124fbcb3d2e51105e4fb8416845708ac5e04f118e5e500a392c4ab0e493c1e1618f069e03059400e49af8e5e26ba471c6bb11c50b5e24f82d6934b0b6c4d24ed982963c02452c1ab1149374e0b28dd2944b141c512461b8462186a4cbc019132d3b3680f94d6802f1cd400b49238032248a67dccfb2f4516b61c985ac884b1c5c212478d8bb2176c3c64ded875a1fe26e4d101234134f62fa8b9599e638fa175c2eb17322e842348b948c87190c8124cf3862641ca5f3c2f5015100ce8b291b9238600cc8bf49699f5606ac83e48b5804a34f2175c2eb08ee11ac6f648638e0a4c8a38fd0bb1f9646921e0d0f91f4d0de61878258842b37bcbaa8d7e837f1c0c7a24135828e2a8203eced906f1006e0df801b0a3a04d436b98a91c0e07740ef81d500fa07e410a85a500320ffc1fc8d9b07823e44034871f063f0c7c1bc43c1803205344b480f5031a51444319126826b01f40df97ec803707740ea807d03f2085405488b5206e2f9c09a801b2bee089c24b9899078104d609a822921663f3a5f3c8b5315240dc70380a903ba01f40fc814d26461c0c27c945125fe089c8598b97831a12fa45ac0a92fda01f238fce070032147436b83ff07f2366c0c688630dbb43c492e907b1fce492a27ccf1106a9130627c8be705462c6218fc23924b901f60ee807c831b5cac59e972c827b11d4c96407d8412372428e8215003207540c6807d206e17540af8fdd255d01f62df8dc907f2063410a831f0a3a0ffc03e81d500323e7c74b8e7d0e361b740c488b5279e04f41bcd91d047a42ea09ec4bf048a325409e96d0831b085418f8dc90a3a0ffc03e81df03aa0fe400c8b97098242847668a2b21664f0467993b7031a12fc00e8245192a5b449e7813da3c6475203ec51d07fe42841fc82e9063e169400c89bf1f42037405881d503be07dc9db818b0312007478e937500fa1b5c8fa8379232a4e3438f813c9e3b0ffc07689f3213e2cf425f8ed98472647259ec6810d06498209ec9bf01ba3e849ba80f500fa04f41ad8b3d1e3a3b646148f151af52cf664a8b3d1f6137261048dc9042a0c7c0ef90df206e057cacd8497080a02c49f397b5259e535cafe97051281437e6e48215063e006416385bf0b9e3e7c3358e971cfa07d431689b5080938260e082289b93082410a81df1b922e5a3fcc7f906b12e5e4df831f206e62a411390b3097e38240af89df1f2a4454acd8b97010e3d4459a4dc98652085418f89bf03aa00642e78ecd216612fc86f894514564edc6e450df897e1c6c6e44ecd84463b3481ad37501fe016c00e4fdd928a02c47ee8e070e9217540ea8dd312653f762e7899b128a062c0ea8a2a9f3f16fc2e7917313353cbe0a396869e3b44043408683046e442276ccfb108ea119c5ca4e2d9c5a0a62766c22704464e3481b4e599cb247fa74ac087163d372684391c4958f1c4c5154ab3a3b6473c33e91d6842b4d7c6679037003229ac559805b04292ace0a780f501ba036c510c01d044e298a10ac019003a298c114821501fe2882531c7c502bd288638e80b1041127b613a826d156513d606e866b1c7207d412e441ba06a536c20d89ec882f5b646e441bf815229ac1ff94b307f214742d281dd03aa0b4416981f901e209f40df86d72e4e175481b98a9044e3b6486f84171d2a3fda0dfc3ff29660fe416185a5098213d47838a21232a1bac72f8915158e06fc5314ac789d2486420b8f2f1f3e3b348f19151033a3f72535cf1d30fa0c7a52cd74114b22b1c14f8a6a9197232c25f4f1d863e5f6c14280a91e3a14742ea972703aa0824911824b145546261ff9836a2434d449e381f6a1635ad45ac5091a31244845b34f1d999e0c7a4fcc1370e321e8a18fc9f901e202a428e82fb0b82174c1d183f907fe07540ee92310cea48341409841044e3c7484884e9101a0c7c7ca89d52de23aac21888c9248608f4858524384023362906c0a90a3a27e417d85c103ba07541fc83a30ba648c410480b1241a48de34d9233852a057a918c0f1003215f4918954d225a133c10489d5145651ec1e995fb0be60c7cb7852318e92251c07491dd196148363e7978503ed474e0c48a2a93f302a40ea91d3241a0bd481b851d0baa27e4911d2af02bd483605482f52419488618885f1079d486618883cea41b474c054851d0baa5c9c3a481d502be3b662ca82c5255e3b64163824f139d474e8e98208a40f49ac11e90fca3c72cf46604561a4ba43c48a89259202e140411e8560a3a700648f191d3122642328f1d1d30032075427a80a907f203c407780e91456413c86c51d387fe02a2869d47b1786) (ReplayFast.packedGroup 6 0x81c02e80190ebe0074525862fa8a618bc859407b8032281c3af80590c52017403d852127ca26fc40584e1274e1374abe967f003a190c3e282072f962e4466794431a512e4693e8b9080f718a402e8a070ebe006402c81e303f6007403b807b00de3c2c7ac974d214e4c747948cfe972315f44df8b9a949715f486791c8877712241ba83ba944330045e18da8940f03c4314492ba29657dc97d8ed68c37244c6e7442581d24f0407f84cf1e4d0ec67018e2b09ee37ea17cd7e702431c0c385962529590336a2381f71f4e5b92063c0c720ce422c1c99088818f031c90b839524dd031e1cc83972425016609080c90242017417c82fb09ca138426e8059019a052c063820303f64cbc1d8948d25621c0c97f8a208763017417d84e509c2137c2918207172e0164066840302960fe400e864307624df4a418a070c36292c2124643845218be5c897048763039c3508257137e24aa17cc2f910160ffc17c812100b2033406381fb07620594780862f17220ee4b8285c1044622343214b9180b23c040b28ed900f2088c162871c876307ec101812107f2039c0668403040e01745cb86a128860be41d889bf19824df4381801917213306350892ba1662e6a1d8d3bb07623a02478c8f12269186eafc96270cda4df2090c1210296033407a80db003224aa090c14b019a048407a45618d065af21d2cbc7177e2f24b708b008633141428084ff22150bde5a2847519cd03361fc83ff01e203a4201814b10ca186c17a82f7306e00644a48cc1019a07ec0ef892b0dde336c1ab831306321584034951b1b3608a427783a499b70d1c023824b2725158600c832921b21582660c01907fe186cc1b82f507f203c420180cd1982336c3fe951b0406077c377815e99b7074c0ef89449983100c4328946982f371c81d8db28ffb478c3fe8cc08c3721941fc83ff01e2100ca208019019a4a34377820303a6025489c82fb2b4213f4270861b044e08a4140951b182e01a472d96c5240d186e89c86ef10ca251c30d92370535186e30d8a0530e6057a30dd17b233249a487e92650b12186a527ca4f1939305e26782291fa2546c0344215842a5d545ca4be78aa6602a087cbaf18362f540878c16972b412489f421597862e5410a4bc38ab215546d34bc1980616ac6034ba19f7a0cf41988fb8972f145c5cb48f1a206066c8ad410181be23c41758101121d2e6e867829b23a12e5e8c08a3c92a303fc4a84b91a6fa520c5c891dc85d723dc17594f5086a377c6c98dd6972b155c6d44b918cda589c01d836f140d2b9e5c8843708662b9a5c8cb911a1e11ac5c64b919b4610c46ec4ae9ade62d92573cb6b08d6365a3fec7fd08de336a50bc4ab142e11d47a24a3588e211dc6104a13894a46ea4fac85d16d926e6980824f30e526862c489a092c33944b714945a4ba496c8c889e922e924fe1138b7a882f284c2398416918340cc51a45398a7212fa446d4511d7654ea358d4e10d623732424cae908662b9a3fed1e3167d11b63418f1a88cf1c0c90544179426119c6bb4135826a329a1f5ced107d62c62034c41700d22df45cd846d17211e163c281152d651c063e2801c8d6353845d084751be518be00e8077038e552a29ccaab08662a9a27ac47308f22cfa20dc18d00fa12fa1f5c475185508866e98e7c80ef01dc00e403393ea0d4200dc0330036172c5f3401b8066088410280a9080608841028b4900350886019822107d6182c201967487d708840198403015108860198a6b0b76171400c860d0c16395c30385c903fa07740ef81d5050a54a420d80191cae0a1406e8261065203bcb3a80f107fe0fe486c88491d3226c43fe90d30ac20ed477a41b7834643ca0c7d1b7031e40640d48fba831f06b40d390f282675d0c76581a921090396680902b03523efa019c1dd03aa0ca400c80330ba6172c2e085d101ca07e409982f5029a4c8c380818f0d62066438d93df278a3a5c5e58227036e10149f394c7003a016c4b741b7874e0fd488e8fd4831f006401985d30ba204cc072814d26461c142e0818f21b62cf486d82f500322e54b58418f81ca0534991870503f20b0c01985d10b82077400c8b95036e42cc11092fb2d1e4c3c74b818f22c5088617a912d069e5ac4a5d84e91d2e089a0dbcb970267039401985d10b8200643a089890d4615ac67a40e58066075409981b70ba603940af41b783aa077401985cb026608242e885c1003202c40db86b1267e14c40fb41b785ea0e1419481b7080a0884b47917325f508868598e7d097e26fc8438dc8836f02c417a82c91bda0fd41a78d3d00b644b40db90fa826704cc01985cb041217442e081d50032191c4cc89bd128a0fac515413383aa00cc2e985cb0b82174410480191312398454a86a10ad626f409982f5167a26e42029609246504ce00c83a7075a0f4c09983f506a228ac31793a50442057a1f5c541127d04ce89081b712c20faa019cdf9006608145a497ed215d00ce6fc851b03ba0064019860d03fa17242dd86070c1654a4099974521b6539c7238ea111823d6410f89bf17822f0a019cdf90a3607740ea801904120b2444690cb215e16fc36c86df09ea46744df8f911336251411384a70a724bd41a783f700653e4636f8209059218843118f90911b37e43268df930f2165410482c90a365c9c1e195731c0e075420183fb1119)) (q (ReplayFast.packedGroup 6 0xb5435c811f155e1baa763c79f1b121cbc0a3936d10a22204a9c81f918b93b06054859f05f53356060936313a5193e32785710d4127e64fc872b0e5a35224fccda90e6635322f8c5f121e6140c86645f18a0a14448ff4123aa8253b2055c5f10f46048c09580ab244227e44144cc1835256da02ac33b0a0601524cad315132911c61c880670dea33542c38391198211c43714ebb8b963b22758c1ab2b5d3a8601c805e9d33395c7644e918fde555251ec02b147915be0d2856e88f33a4423c847316dd3a4684c8daa8aeb144cb2d8575237e381a066d4471f4e5fd4066406ba906037c21583230e2601aa59ec86d10ea4a843f78b3d00064b6a73fc73d0d3d39f616482c31a6f00ac10440c58e121c440ef80c50dd234da38bc06f02f21c5c16191f6818b077c20080c51a6d395e015801a8023009c0084e4180723c02447c51b0b72223a716c02b30d1189e0f985f6825b189c0964e218b124b9c96c4e19804a067c4624b85970a4e326b8c9611ae124ae3858703094e24aa701c703049e23026fcc74104fe408a649c02b14bd28b65168c93169a0a7459c4c93853e0aa46494ded83fa314a489c019122537ae04f84ad8e5610dc02784ac823b01fc08e4ddf948e589c1484adfa1c2109a56ecae315ba10cc56f4dd98a160a5a6ebc57d277e03f20b9c50f004208ec0d381729ba714d41a385789b9b00648394dc980560d2c55b4dc58c1647626dbc03903b136ce00d97828ea714140d584d1066a1d4a674c60920e5017e015805e80ab01540058ce89b47172c0544a3d900e28f23b5c06525221dac438955f011a0a9cc494d9b9b360abc1568bba9b372c041558b069b2f1f5415b4d93a84625c2694d4211151289e0e98a26969700645a54d0f8036032a370c1d11fd11b6e37086db10d2445a680c72d0d0d33fe85c83892189336e39b8610998f142c8034cc1804a5614b0a4cbf92fa1a6a478d135270223c2638c5dd0bbe31c2657d0c30d061a04884412d825a089a302c4e12b9d16e639b85150db216e43028db7222d32460158ab697874beca8d822293972f0c4e5435d86ba507a640c7230b56608a4e5c30f3032272c1ea4c1baf3e1f843bb881b2c9202fa5e1c30f0e0a1c4c91a4b9b97361cbcb374b9b984e1ca4614403380660d622e3c7030b8d2e5e323904c97232a546e74b4b9322373a59ec589037922ce01388b32935298e7a695b51c81292e2879020946b430451b91a8940f0e4cc9b49b58e0a3c124d1d34d24a9267e4cf8b131856306c1f48a34933f267c23b846b183e0fa4612499f961e2c641f482ba821f043c60049898b9202a218dc31b0859254684890b092930c6c59e492b84a2064a086c13f010e04323fdc6cf0c7a1fec959490f87d201a2446c6d11d210cce199833d243d205651292028ebf1bf4b2946738e6a5c548828dce8c4b627417d45b5a37a49422cfc51d015113ce313859f0275135e2798ff28997135c26585b48847108c29e86250ce5032e2be906f0196144cbc29095131226d2337ccbb196e16ac657425784ae19bca2d46e38a1650d437a46299922095612a82a9169513f6bc690cc89ef4ee473444ed83ba3202272c6e50dc510969088cae8763019ca43414b941e2c245b9855516e1039628492d3115d032e27684e50af102466f5921a80f70584022801c80bb1bbc9e0978880b30064716405381ca3b02015c05d0192017404a820701225a2c06598a701ba052c163886b314600742be805906a20c4c1bf81fb142625244d1857709fa03d4990938f00564e9c19480b700f61fa402993251fda3eea03dc0b70c5201ec86640cb80b20d6402e809101ba052c163886b003200743af820300b20a440658215999e2752065c21500ba016414882030122037416380cb1f0a00640fd81d303b65a2c0a5886b28f652ec2678eb1053627542128255192a5b4c1548814842b01641488203012209847c2968b040e085492943a584fa0be697f87032645024602e80c901210956b838b5681ef0a3411140c58e12331a053c389197d024602e80910032025402c814b040e074c0ef8203014e0d641a8896f0a6a4c84142964f0d3215c4763892b02bd029e10181fb00ba077c06280910032243c04a8059029625bc00e82852c9e03dc4ea82f90c9a373c4cf86ef13464e4c38698db04aa029a07bc203050a19d40fd81db012a01fc1038291101a4e4c34b82270762032c07b83a51b965df43f483390052407427b8fe4874b081c4a383a48f8b0a44aa988be8c87193446f44f58c860bde27a82f68c87332470c8cc28c5f371425f4235a03a3eec11a8fe487633c2c7ac8e8d06720ec2029c053004639fa314d5b724023ffc28592f280f74d5c7108fba80bb00644a48019140e052c314805d01ba29044a881fb316222349dd92ff0e06535202ec2030c52281c3af801900f61a3c06f801d0c861f1402e83fb26fa520cc7487171fb2539a02ec629040e281c3af805d00f6037c00c801d0d1e190c3e2851f0c5e292cc0291d90d41292e4df8a4a8f8b006400e87c514c600649f283fb03c64df438b807694c7057c4cfc12130f61bba03dca070ebe006400e8b9100f649fc3268a6280f72e4400c8a070ebe0074314807b00ba081c3508a95133e144c2bc87150e6a46140af4b91940e18a403d851f00ba26fc5c8927f040e49dc5254b91937e) (q (ReplayFast.packedGroup 6 0x3fcab387050e26025488a912b024a4c7204ac531012a03141db4095805636ca023c1df00fe057c386806f053203fc095812900324e9c09b8095003a08240fa821304360d341a380468437057c037820903ea277c6c395f70e1a0a6407f95670766119402d870d02be01bc14c811f0a8a1c142eb977525623e54b028f511aca2d8ca778d808427025410481f502be1c340378295101a15f494a8226826f057c037870d053203fc6cd4125806e1c340af806f05321c14389912b018a01b46cd40c590ca078a037c1c1039217da02ac0190e0100de09280c500de00dc02a82c5058e100c77f9453097d049603780372aad0316432805480df01bc201805480df084c01bc037024a4d045e98125006e015428b80c500de0b241618137041217e470a8e43033a1bd43c9887108060bec10d8f73070a23ec7af421b87fe015209bcf6d0c163c0a092ca3d00a900de0ed8e73024a015409b8719018a3aa43d180372b420e14946806f02f20b0c70a8f6d1e7e06742c38a270bf222ea092c055018a0254ad040c5818a049210cc02b144d049609280491e4a049402493410e321c2400d86111eda0ca403793a71bb239ca092c0551c2a00ac1a68e7d00363ada02ac1251ece08ac02a8f0b1ce615bc03740559c2a3c2c09280550456075410c80f1043e398c77b812f1eb10866115812504c2087c7058f0b08da3a1c01481710f1e1f04aa682371d7e09840378edf0432090414484d5043511b611581251c163c2c3e6806f004e3d64af8833707c908ae0ee8055824a3c2c34e846d00aa3e6c712822b03b60744ab28e4f1d7e1d3476f422b9e163e6c03787cd1fee3a1a02ac46d0d3a3c2c0378179058a0b2416193e50f9a01fc0f195ab14c61c4407e84990412587c05b80551bf6384c11588088e233c2c34e812508da4f943e6807f05920b140f195ab14c6559438b87cd1e163a34037852b0cea3d648f58f1b1c3246ca24cc06f1c52126477d446d8d3a4f9434e81251e160b1416487cd00fe078cad5807f14c6009c03780f1043e1c4477d8f9b0a5611b47ac4711858a587c078822b0e2208ac90a4711804e3d1c73785870e224b5436a8e828e230cdc7ac469d824a3c2c037869d2a9a1c44739802914891c4638487110dd201bc16282c70592076c0e88e351ca6395471986d10512313a522c0c51c9e38d47298e5503c608f42958619036a326c7bf469d9e1601fc16482c50d3a56ac53181d1024a29141098f0b00fe0b2416295ab14c60494163945315823d2c7438f9d0da250da560cf0b024a009c03f82c9058a56ac531821f00de14ac7ac8eff1e3529160378f9b1d12067c51b469d824a3c2c93982c70586291456082130d3a26fc77d4ac1872e2b0475f8f4b1f3a4ba443692a12ac2553476f4ac1872e009c16482c315823b0c368802b041217e42d988750fde0bbc194832d156e3aba560c397004e342c05b8ac12955342e2c4806f0a560e5c01382d902b20b1416382c9058608242fc85b11c422154436861306520cb49508ab71b89291603f81e31e16009c09287090e221ba46858d21072e383c7008a450b1247ac96a4e0f872e009c16282c31c1e3d2c7ce86d11e524b52707c397004e01bc0bc8719026e0b0c7c885f91e89348638487110dd201bc16282c31f3638a40d28d209a1749cc03780b71a1600bc7078f9b034a6322707c02700de0e5c02a8ebf20da3e7202ac1a500a9371611295611d9d342e0138e011c5229142849326824b04945e9d3a71ce5049609287cd818a390a092c2c705861f340928697050904960b380c51e1601bc1628719026e049416382c9058639f430581e32b564c741db87a31dd6066c685975b1e725f6c5e947cd82ce0314785806f058a1c6409b82c705920b0c6e29453005639f430581e32b564c741db87a31f9640a45df8cbd154a32143e68c3a9b8b401c78580f11eb238ac11e98570f2e44dc7a387ef06520cac1cb8e0f1b8a3d0a803cf0b00de06740938f589fef0674288802902e21e5c3f788ae9fe7563485b4fed8a6e479a7f3c7150d45050639881409fbb18b4ae74fd58e760b440f78e5e9f9f26c41e84fbfb0e64f0424b4fbd8672495a7dcc4332f91029e28480a6889f113caed4fb1870a16ca7c8c33b034a63d27a6d167180d1fee28387fa9e8b637c1044f2f8e4a12da511c6d10a0e288a079c0f325613ca6690804f14b10bc658282f116a13c9e36885070b12624c4368f1da5421f0430c95a6869300ec1a4805e97570e84834461b8c9a186a4e7cbab28211f1e9a187c725d507b62ef81ec93071ca44c1491b89f6246c4e786ec9e0b21e49414ef5a0fa0e641ff9258904f142c413407580ea26c41bf4ed9800a05d276bd23d071247fc1ff923d071a496276ac0df10d6366a5c2d54f30b5189e00c8b8488e3142c238459b8b36189a1eec50907b93b2e281970a874b05341d24cf3802a33ca763c1611e3936262748d88949b03145264adb8ba62b6a701c7131c050c6e336831a8b3f17142cf4ec1829200ac79749af828e26ba42ac50910a901ce0b18072807f14d401f4d9b8056025a6c4c4e120c514ee957853a8e4300648a544478d5211a422346ff857e1c8432d86fe97432e848794d879b362fe45e682a916312b6e72b8425155f08141018adb0b4a362c7608ec716d211943cf8d8908ee3b546c78d870e76) (ReplayFast.packedGroup 6 0xca419c8f691e56385c29a803b208601ac751400d801a127c24d960b2aa9002e005800d904e39d2005c02900160cdc281847d093e126c0158a4d070a582c177400b9c2e0cdc23e83ef1ba50006000800d0876002c1fd8f808017002c19687f30fce0c14195800d08fa208c0ed95551cf50c16006843b07f63de2005c3e11e190006000800b07c23c347ad8f6f0a1210e2005c38507c211f4250849d093e0eac7868f5b1e820cac00584c7098a0d8c94f83048017128424e849f0fee2014183800b06c9000621d800107c618847b7860b1cae11fe23f84c90032259a23fd8a11c0e11fa264c88f0db20f0a23fc9670a2a60a42ca84fa87c7000400683e2800300ac1f0847d1e1a3d6c195800111fa3d0217fc02105fd0006250849f0a120e2465c87f725460c1c3f3800087c711f40ef8f8287c310ec690800d905a128424e849f1eb60cac23f83e307c20014006447f8942127c41088250fea1fb41828307098a3392006c00d0992399c183447d8876100423f8f6f1ec220b417486b31c8a009c24e849b021611f442388430ede1fb4ae68a311d6a075c73a447f905a0ba47b086b31c8a22bc3f6884308fd3766388857a9b8b4af4abc4d2187ee3d52416c82d087520c627f95bc905b100c786447f893a126c08586d508fd209e9f2843a90470fec21d45958b2a0f0a23dc09701d203bc3a644398942127c24d832b087220b441887f30fda348221dc47b08760ffc786443b88f63dd421d8f6f104639d46e28029309208f44134833819223f2411c83303b6391223dcf7508763dbc4198e451ec2208c786839308f6210c3f68a311ba7076c73a4823906639147b0843b1ede3dd41fc8f5510460e141c68f411b6701c46cd48339eea10ec7b78db31eaa374c7b086cf10660fe47864dd39eea10ec7b78db31b8b0fd47aa4db39b663c346e283ff1ec137161cc88229b67009c1cb9846900b128424f880525461fd43f38d2199ca0c1a419c49d093656c41ca97ae8d6739147b083951e1910ee0ee81df1c8a3dd401581df1a4236cc00d8ec91cea615c3c7881f08766124c25443bb0ae1e5c41987ef0f1e207c11e801b093e126cc248dc5226e556c19b843b0cea1a043598e2701e23be26e2c3f51e2536ce0ea801b03be3dd47648e451d6a39d47b08f0d00ca143c6874d21870a07547228eb51cea0094c2b878f0f2e4a8c3b698432b9a3d041d38f609a1f0e540858010865b0cb4abf4d0b804e1424ae44cb9871261120bbc1f902ed25fe00d81c98392078a4b1cc1b22790f3626781f509450c9619283cd0e2d1d5676b925e8d67182c2ba458d92e25ab47a74321828a5fba123c79f041108460038320841f25fc09d417d8fbe22043ee87c90f4e013c2ab87310bfa544430081b30362142c08b809b0dfa160c0b48247041e08440be44438cb60afc2aa814709361ca42ee896320764ffc75c92a7003e21fc442804b0f92226440d820f0d0e3daca0f86370c66019c221858d02fa1d54a9586b2935b04ec35c89ac995f2194657488f8032223a657c5d30d2e145c65780190c1260c42bd86db077214cc35290e6995f1a5c2be4cab8a1650d40b84c4fa95a150c48d46f19c722302055c0ab2afa1bc20dbc1b72f99306e825839722a906de0db819b0352454a0dbc1b7212d00de01b8ed497a700dc7f3491b806e246a447c037111d15d601b8574972b00dc65c4a1d806e287236dc0370db52b7e01b8d0e8b7300dc2dc4acb806e2b7a339c0370ce504b601b812c819700dc0654077806e01da519c03714652b0601b919c94c700dc78c4a45806e3f62514c0371fdd288601b912c925f00dc4974a1f806e3eca503c0371e45245601b891493cb00dc6554073806e01ca21ec037087926e601b905a8b3300dc2cc49ad806e435a4abc0371c6124de01b8f30926b00dc70e486b806e38f2434c0371c8d20a601b8e3a888b00dc2224809806e28a2044c0370111001e01b800681d700dc07547cd806e26b23afc03713c91d3601b886a8e3b00dc4344719806e20a238bc03725391c5601b871c8e2300dc38a470f806e1c3a320c0370c8112a601b84a8894700dc25143c3806e0f0a12fc03704bd04ee01b813a81c300dc07047098036078a380c1ff29751b1e01b87370d721c522fbc03b03b1166e2fb8a770b36300c6038a2102961a76a71869d054e2f7234ec937126a07e44d78ba68bef080c2cdcbe9180e0ab40a5420d841a414a2b7c037143a073a051c6670e7e028cc0144f3828a17740508c1b12e1129e1489181117d0a3e5ca904917d10936077824d051e00dc34c84a3122a1aec01b8e03118224544dc84f2851f093434c856f01e2074c701869d0b364d6c069424d806e380c0b180ef094e0934363856f0e021c6cc538229051e0a3409d80e1136217da380c0370c12379c38746c78056183c169871b1c120822253c4a705a60a1234ec0370c12287a2b7c037038207cc48a44a7844e2304304871a89331f2c2a9875e88df00ac565446d806e287400e43879d5a355a164c6312ba50b1e28d81610c465d1427d86d90dbe129a162c36d07ad0b0e01b87030e161c4c3634241800606f2115c6051015087e72b857c843708c49714213940e48fc1c3925a826f17a4a609158808b0114add41258a2e374a04ac46f12ad01be6579903217d011e01b804702be01bcafb870d0532)))) (q (q (ReplayFast.packedGroup 6 0x1f0c7e791a3007a3624373875f12c91b9e37382eb12091d7eafd875f24ae08f487747c3904e25943e195fb128e24fc3158a28904f51ec8868947196120962fe93631ff1208e76087e516c10f061e081ef1e6920864d79814860b19341824809b1c64f4a402cb49144d1fd63f7955a8f4b14dcc71478381be525a3afd0cf0afa494a3accaa1195230dcc5f8ca68e5b1cd445e47118eae116a37fd01d245e43dc75892608dcf52ec7e846cd8e4a12e225dc7390dca12ea338cfa513da19c221ec43d032d1b2e0a38cd48ce32a1456b8269157511fe23f8649206d18860fa978e8a5f5a3c74042ff8a160bfa004c67d001113c630c802913b5115e34885990015113628c8865094d110e92d86d124b90c2e28b88be841f00643058f5282fb05f41078b59089a2df42219754841f0814107417d841e0c2c5bc817d08661bfa107c30b16f205f4107843316fa11366678b8326be1e0c5ac420f82fa19d4585903d16fe110c1858b790cb239a444f88a110a61f8c2268b59041e297c3c3935f16f9083e5bf844302fa0c2c5bc86590cea2c2c81e8e6911421f8c107844d888625c4649444382fa2c2c1398b38861711345ac830b02fa110c5b4845716fa1134a4e8b5888af05f422686cb16b11136396844302fa18842218b6902fa4d7c5be814709321c445bf44438ce208142268b7d0056297c0be8675120e242c5bf80df0ebe05345859305267640f45a38261254a2ce4591844316ee0c3c05a825929061c5c4f983f908ae0d54c538380889b4d7c338420f84062d620bec20f04c213c45bf880909562e04015828105062c2c5a38b3916b2220c0be87dd16f21f2422694550eb22c8c3738b4c841f20242788b7f09562e04585852f16b205f45bc87a5041e2d1c32f826911061f743ed87c926865404983817916463e9c0e08a2c841f14bc5ac8b0b10462e0494a87a509e22dfc40484ab0a5e2d640158a5f12124fac41e8f51041e11945b4864f32122e0c03486cd1646062c0c4899313291e965c084f116fe2024255852f16b205f45bc8b0b00561d645a3836986d244523acc4f116fe2ddc2ee880914be051c06c865f04d2220c3a587a50fba069493d452f96922e02278c2050a5e2da43ac8b59040e297c40481fd16162c8c02784f08a5f14bc5bb82070fea2e023acc52f16ee2d645c082070eb2083c3fa8b68841f20245c08431041e2de23acc52f16ee17a45ac8809170209844028b6908621d645bc452f840e297c4048b5917022c2c4108b690ae614bc59c482384de2ce2410c0a10e66013c42c88e908620c2c5bc480997025f6c5be4805840e1fd600d88c68f4b297c5bf873112f62dda3c3c43330291e0e16586c922291cb61018a5e8c432da4130879f16fa00ac52f87110c422dfa388c14703fe2c2c6f58b228c431cac0158a5f086e540c42888810aa64c6c0fc8b228617098410787831701083e16580190cca6104107873d0d3e57d4310897d061628b2338cb590056297c39680490f4a2c2c5a394db0ce25ed417e834b16ee1c44c67826104ea2dfcafa8b808e5b2d643968b813082083c1fd981a8e5b2d643c1872d0cea00ac52f8145059e1f8440d87f505fa0c3c3c38b771e9e2dfa3fbc54506ad1fd6a4183f906a11e960158a5f0032012458582690e222ddca49830f0e2641ca3afc20500b64f1400c80df0f4a4cbc94d853f04fa007496780b10ebd1e965bf87ed17022c2c0249915168e07e41368b230f8e05ec3d298b88fdb053406f828326523ce4506478797021cb40158a5f028a0b3c3f0881b05fa0c3c5bb946503fa2c8a365d5290d961e0e1388b388d971b2c458804916fe1cb40158a5f12e21c443ee87df16ee226444087828d972dfc396802b14be09844b887dd0fbe226444086cb0f07272c5b4975f0aa61bf43438ccf170618d459c46cb8056297c5bf826112e21f8440d8777028a2ddc0508f4f2c0e1b2c17e8b69299a0fe4a41420f96fe5f6c0bec98105fa00ac52f80df12162df43c18b7726522da41078261050225c45858b3902fa2d1a107cb7d0056297c4c082fd0f062ddc4848665059628b43c387350d76083c4eb4787859644523c1c1450e6202842ee8f4f20ba4cdcac8881d0a8a1f8c4b882610daa3ccc5c147598cca2424a94873d16fa04ec7a8947300d2262cbf44711828a02844bd9311124a1bdc3b88b81102652bc4c046ffaa522df2373c1c1047e3e9c0bc8cfd2a0226045bc452f924623920c3c52f030d1b7e11e850f0c2e616c22088891126207c3cc8ed907cd1b660158019267600ecc6e801c8d675b0c4e941238e56048a2e1c5c30dcd04c6b49842b02626172191d589064518765e78db9086210dc6de45b999fe42d22cac39321e115fe0a78a408a1b187c30e870e807f143496d4015802a145c1a38535024a625cad0873d1cc2275c01f8cf489f743dc4329202898b33a422c4245848a128458382a317b512861548e70893f14543888578893b4a2cc0a449b8032248223ec6d90dbe16e4560400180021bfa21dc0010afd10e600092a6883b0004a9b43ef80021e1a1f1c0010eb10f8600087828757000443043658002217a1b1c00110b50cb67808916860f20240cb43059b864232035c3f926ea117a006c00101b20afc427884b10561d64b1e841c8017145438e84fa80033d6c416843b07f6002c23e8001001a) (q (ReplayFast.packedGroup 6 0x29ac272412382462c545e48995131200ac151866d17c526260158b1513122e6c5418c27092a122c6078c23010e03ecb594995962a0aa45fa41238246303c5e48b1505522fd424a85d331960a8c5f141239792262401580c3184e300c21b8a83162a021c1548bf503f2048c5d8498f8a8a0d624c4cb15199e4d7c5fa82ad185d04769a1811d03d526160098189130925f62ee872f29b925d66db81b6826f52ec09b4123813e048a4b9c05b1d45095e12b953a92cf10dc5c6485b90b60eda497c9930f0523b60d480c291cb1a8406147cd831e1f3cbbc47c38a6a4f0a3d8c01914891c2e29b820903de1172375c6310d021f0a336c01b3195170e31885c72925117e87a8fcb24010fae3d89044841b09d42aa8977059e1bf4c3741cb8396259c1f541cb999e072c22f820d17e60aa45e3445f841a072c66784651da61ae439d845f0eea5fb437583f71311117e5e3951b05462f82106c1cb199e2c4a0e5c3851dba11d4232802b14a2051c10680c308be16943368b151cae2c240e5966910a222042e1466d8b92117e2328edd0d723cb423284ab070a3b7423a820d0cda2c2422f83e9234e1bbc1fb89a28cdb11d458a8465070a3b740158a51041a030c0e58a0f22661bba2e1cb09141e17f458a445f9cae1bbc47695df0d72117c08f812907da098472b820d018600ac52881470c62399458794ad26f90fb607a805b0dad083601586b90c9a3b1410688e50809083635c8ec500560fb400d802b00321ae439a864d0e5a1f3433185c32f061a841418a6a8397259c01583850032119433a84372bf62a043478ed31da22c4c1f493e128e61e0c61580872a361c0c38587130cda047c5f0892f006e2f544cd877503962f1c142820c92cf1194c1b457fa6ea3ed42bf4965891261d24aecc191de62c324acc1c30e9a1c222f2c73d03be1794af2494d804228ea4a5c24b11810e361c694868d1310cc34493b91f7114369f1850d27bd24966468ab1188e1edc67549238056006c0804921831a030a48bc2db0a023df20a4c149028e2b5a485c2331e4d24261b883b6920b53e470891c4895b051c25649038a164b62403c729221d1f160118f908f0b198c5e9461b8032186a0e4c57303911cb6326872c8e8b14649db46db9cae3aea20dc6a1083519762558ae68c23021c3c246038a2a1b6a261c3291bbd095e06e825682c70ca43e2407782c601da101c9591a79030e40384c31766030c10144c383f2201a061cb170c2230c40618c29100e054c3a3860309863044a5a8c2c8c23030c6678c2881871974618861101862f92101c2031509184632e8c31162e1d143088bb309561974602894d1296080c54288a1040a30b2308c65d03f2184232ec80700562a1448286bb120630b458b894d129607e45d9898d0cba30449f684652e41241ea029504920b24145f245bd892a16f2482cb17054612fa481c205100f2fdc58b82a9097d1d161568bf68c232c5c5fb82ad186117aea5683f30b8d179e01895208333006474c81990c1e081488a95a113ea3f020ccc1991d3218443a28cdb2229066640386090332179c1ab8523031d179e0cc86090bd6179ca288865036d0666304806b033123a66068c1308ee05f2403c06b312e081c102859d100e3e84bbb81999822100c0c6410f9dd2336a035c86500d6108cab881f9021e2efc0cc977880d7100c03e8e99193e5f6c66186a1152a2efcab883ff131e60440358a049093212457548e580363b22463d13d12064792450c65d27d9227e0da895c88bb078c38493c2871f22dcab9838e88b7117422d812929bd223e5508ca9194a32b48da8ca68dd3057c254c1c103c5072607884a90ada202c39e801901762a543058b490dd207240af44a980be03b4254860b0ada159c39e8691111e13bc4dc8599127239da447c5670e7a0064430c6090015217e42f8029004a418242fcf71219920f64d8801d107a1e8a42dd525107b01e40704625821605f22cfcbc117f5108e20186a0827314a409c42118e26108c1eb410f880601f2080c83d0202053499187030f3e2d2400c859f042203d499e896f01b61f14201810f230a514c14d4211907a04040a693230e0647cc3cf8b490032043c312805e820347cc5a4802b020215f455b885a8203053499187050f3e2d24bf6801926ea03d499e80db0f8a148c71f83ff07f2043c108810111911896009896f0afa00e421681b72d89043e0a6810f01ea036c9918703085a2d248f9857d107a1c1400c87c52de2189471f9568821f05349918703085a2d248f9857d03f2471441e87050f3e5fb401580190b3e2adca9d810f2f9e216e4328a46821f15f4523907324a6100c0878a0f1e9a27dc92b8143185a1b444e7483d96925fb436c814d26461c0c8f9879f16925fb4015885b005610b441e485b9bfe2a8c4b9897519762cdc65a8cb729c626bc0fc8c38908709b4b19483d907a18d41578b6f14ba2dac0a58b710866603241ecc071b5609cc50d91c48db31e0425f442d81be1b64216482da40a472a0ffc19303fe0a12413c02b14991f0e3508dd48ebf18149db46e786563a149fd95548daf2e5400e459fa60a3a8497f403d81e2395c01e860b0b96171410282fb0522275201ec02b003260dc07780f11cae02a42cf840307f20bec53585c12cae4c141418a210b3e202c53580a90dae00640ea81f905a6) (ReplayFast.packedGroup 6 0x26d4a2d89bf00da3ed40f180d3276e289a069c85d1e5901b600c813b01da190438a8f932a4a28b2021c02b003204ec08f812926ea016c00e846d00da1c22020c50d00671a4434a85730ad60064127847f008200cc72b84030056034c98e81f90ae900ce201835100562d2447e958904120f4c019804307f663a2127ce570d221a542b58019133210042018599076504ee34b813b0afa145409d8697049e11fc20187f8849f1a5c28a813b05ea03c43fc42298e561a1c9dc84b683f73404ad1959c8277081434b8515050a04ec311824b13ce093c24d86a513e104ee28a82050d2e0a1406e8e6d0032006c0fd860f0c122174090813a841f142c77841fb8d2e386c86d80190d3d01762ee805c82c302842ee933528950316940901a80f7177c02ec7290c0101062cc8998802f005c02e8040802f138400b82290a32005c27089b70a265c542e3807b0a2e137c0b08fed03fa07ec0f780c503c60ca44de945b305a26fcac483850e3d01760f781fb0a32144c0f188df08f5010627080170a26146426f944f0026073c11481e300823fcc02e813180565622020c5130b8e4e4c2708017289e08a4020825b0a6e249c08f825e80f714dc0fc8f07289e4e4c531804105a2534200bc4df09b2144cae9853709c204c435d8017041e074c2be91850a2e189c03d803906a1083e2be85170a321c2c0fd8a1282631aec4cb40c589ca15f2005c329001614dc0fe94bb28a2031418593be812f26b498e400b8c12182c19480970262002c07e88df2b41002e098860b0dde081439b820f02761ae4352809706520314c18800b0e0e22fc29a83b9262e2bba1dcc9f326f9083e098860b0b8d04c604b800b0e6e076c19480c53062006428a869f0c06376436385330a6a1aec45f83f7084e52041028245192a5df4194865d1191025e005860b0e6e0ca40629831040e0064c6e8a3d15e2025c28a869f0c06376436384590766209a04bc20731ba182c46f8096818b0ca406283290ada1dea062c0191316159c39b89d7041e265a005c00b06520064304860b0e6e04c428a820f3062376406286030d760ee445b91f314590ee6a408329283a14d4c1885150032066451e852307ee4824bbc8acb2bf5083e00c898b0785031628a86090c16006439b98311bb2180c35d83bd0772269c06241318c16237c194820f3062182c78785c70e6e22f40058207003218244eb95a101fa4e9cc6e89b707024bfca9491ed177e32145528cc305ca12fa005c32913da5684005860b0b8e1bbc39b88bd13da0ca43048019126e60c407893a707ea22fc29a813115de5f8c0b14131917e14d419489db0261002e4f68609003224dc39b8609065260c400c800b0a6a568407888be93db0ca44f68caf0c16237a4f9d30f23ed27b630594ce93b718241038019126e13644d3845c93af13a427784e1088a563a01bc14f006d273e23a89c69397037c99449b9b196006c16a49b1861e0db4a1c49958de61bec300498985023cd471649578036395c3e6491d93f236a45718b730c223632199c15702ba42aa054d0811bfa40e201ec3332019006e01e801b1d3202a21d6ca51150211dc543403d8ba6368c1d6803c90c343940d5923c8e9f5dfc929401b8056006c078874e8d3f183c43044e597220c1639a83052f065e1433184c90d3d0c1600c84e5060921ae0e08fa69093002c34a941c864b001c192474f8c162124148840307fe147417d874f007921262e4820513a9067e0cf8fc8908755f49ba886a907752ec67e94471d9a4b0a3a2c74101751b0e6e588a68c8f125412e447f904e01d49af802b041211fc0e180ad2fb64f5438281f70e8a1c2a23fd3a7003211fc01c801c88ff191c23f834b00ea4d7c0158209298224741bf85b703ee3c84c53464780ea4d7c0158209060655c498e8575895228b223fc0752fb615f203ac82700e9097600d857480eb0974ab88303263a22dc03a802b0696410c837857d31ba5784c2043038056006cab880a908fd01d612e802b003255c498e88b700ea41bcc6e8f4906fe5304104814d0c8101d6181957104ba22dc98e84ef00e90c0eab893a704ba4c7418185710ad64eb40f1430384ba55c4c5388b7263a01d67a4801900ea1c52096c2d1025909764ca83030c8e45a42998515276e0374078825c8c8f265418185150e36372400c89b1132a145401580191b920c0cc5386690afa18c402485451372255c32380f10d85191e6dd8849107609b4394865b0d0e2274440903b182e051c323483b9b8e25946da46c390764712323cdb1108636d2181c9950a2a372401580192ae201242a286750d2e191c9d3898913621b0c1818957981a303c53c896518111b0e32386910d2a1a5c28a80192756037412e90ad0a6e00e44ab89990d86587a181c9b904ca46948e291b1217600a4195830308120fec8e149b993722ad24d8c9b1209926e66848d0712ca34124d1c5d925a91b2e2ef86ca932b03c49d38dc90056151403e8989803201246618cc5154a259465e94c113620f5461d85d70d97027c365496581421774365447f8afa41bc393978308fe1cd4331869e907728f48fd8329274e43bcb0087f10f324002091c123185e2c541578bc88cdb0bd44b245ef8bde39842f9899882472624336812310761aec7d649899692048a336c1230c9a12545a4802b00323eb435d8dcf15be))) (q (ReplayFast.packedGroup 6 0x32c09181398036469422b90cd033606a489e819123fd032e144918705160a1c0648457219a007490198570f2a1f4c43c878f2542019428780032402006c8d282371e1204e481b8225047e032c2cb872723fe39640d4827702ea177c2ec81ba8197115c866801d2406615c14380cb027228b414491870006480400d80c9206e089411f8e5705161e543e988790f1e4a8403f850f234a08dc78491ef02b6177c239817504ee4254099417588e60b34150843b0c2a18ea09cc00324020a2c22b90cd003a480cc2b879510f21e5c3b6878f25420194012801b234a08dc7848385011a573415391fd074e47bc23e815a8197000c90082871cae0a248c380c908ae433400e920330ae1e5c3b68025019604e41c283a702e904e600d91a508ae433481b9095044a47fc72c81b881970a1c00192010036395c14491870516032422b90cd003a480cc2b879510f21e5c3b6878f254200948d282371e1247bc0ad98d30bbe47f42398139206e032c11291ff03732864476413980ca0e1404682a70c79032622b90cd003a480cc2b87910ea2009428780032402006c8d285f90c1647fc72c81a902721574295859d2279007600192010036469422b90cd046e00cc8ff85f1035262dc3c7879125421d4400e90610a1a4e0c26680c90bf213142ae40c98006480422b90cd003a418428680c90036469411b803323fe06a4c5b878f25424e0c2c0900f23de217c3cb876d0a361754c76817f870a05d6ae691fc8193115c866801b234a08dc01991ff035262dc3ca87d50d921b9415b810b23f9007600181df2401000e22b90cd0b1200740bf8fff093e03240dc91a5046e05d4901803323fe06a4c5b878f254206f49bb800300c247bc82391fd0daa104c65541758b12142c13c92a1037a000c03081750f2621c420992e884f321b49748385104d094e30c8f8d1e3a523a0dcc45902ff115c8668021003a16242858253240600cc8ff84d10f1e4a843cd81b903ca126c89e94e5047e49fc8c3817f07f647e2129c25320c2115c8668021003a162444a878f0f264a8443881bd25d201841c28d9a84a7115c8668021003a557c950878f09a247fc01988952405059683a8db6803b14349018457219a14548d2823b09ca0a1c2c4850b02ae3c2400e9575044a467c309828b0da205944fe8a4b0f1e1e4c43884c9307d059622b90cd034e066c0d48fff227a50048ff401d89ca11b48308515234a059422b90cd04f2069c0cd8fff227a00e407682530e9a007213cc23f08ae433428692030a2a469411d89fd0f2a1f4c8fd868104f1145628684e508da418414385a508ae088c015827d01e2092c23d88df0fd2361a286c4e5050e587a272c289230d13263c68472898b1a0c8fd449f88ae227a24dd203006647fc22b90cd297647945238eb088fb177c31e84738cee19ec33f843888db115c0da88b888af4e9c9f2920303ba48040e8916b03b641848ff8457234a202c27089e9230e08ac1138e23227a08fc143955f0f5e1e74a72845981e23ffa22bd3e52406098437591fa827347948ff8a4702711146a0f881927d9049641683ff238d00561a38125002a2f7c73f44278382392203ac0ed0056523402f8039156e03c416a842700ea100c9f2864d0afa291c0db8f8480eb1bbc28f85d300ea106a213c049092a10041ff80750d420634523891c87ab1c64c6e8104878700cc6fc43b9988605ec645430baf3242f215fcc85187633145528bbf254a330a127c01b049a078a116c5a11265070e2d58473318d04760e18a2a81c3024c48440a5813e235c190811d0fb500ce9f2803280871824b4d40419a1a09a46b34033808200cc015851500861f3c05280e100be1dec01a880481c300cc28a80430f9e0294020857902763ed4015853110090296019857d0087010401984030056006409d85150c16183c3048043306215ec6eb850d1bb214d452698dd0c061b1c26283b28087100c00c86910786219cb0f804303b2039c076803512720382021c13b01fa07f47f640418066006409d8515008214d42bd86951b923ed420180430c1203f422b8e8a8087145402080332301010602080430066100c09d8515057e375a021c0410066100c021813b0a2a1dec02f84c90072258c052913d229e4514898909724fe0cac7e5822d224501060198403008600ac28a804101da1dec286805f0e320f0c34a86910072205c76d83fb227a453c8a29123212e1b9c8a640418066100c00c813b0a2a1dec6eb86950d22010429b87cf1c3e07f4b0f8fec808300cc201813b0a2a375c4c086950ef63ed407e80a5008222fcbbc83d5049d0afe3489518808700cc09d85150086100c6eb813b00863ed400c8515172e04ec0218179252a260434a8033080603f402088bf2ef2093e2a28bff02462f44600849f17fa177415f865f0e5e1a9c21c404382f200cc0158515147a1decc6e806d008607241e1847f08a20754094cb491fd1010e01985150ef601b401598dd147a0064c18857d0cd254a4021406d80562bc2021c5150af614cc387860b0bf260c409d845106fe47b430e91c520f243bc91c92550336344a020c401306d00ce2018041006604ecbf6850c808300cc020802b0032145423e84010086034c0e993b70aee08241de85350162070c23f8d3e8087010c020938d2c3e00ac00c803308fa04ec28a84010242) (q (ReplayFast.packedGroup 6 0xb5c91e830d077e419212bc38520d21d520bfc5891e3904964328045128e51ec00d81ab063243d48558e9f0da204940bf90a50b123c744368889307e155431d417f870a006c87a81ef20d221841c881d32071049600d90f50da242ac199890b214a07bc4458ba121ba00c429489170b0e074c87295ab1756419414390f1077e40bc3eb8308808b43dc93081ab2039005643280150806106a00aca3d10ca05fc0c8823f00661b4403e8015008a3eec7f88fdb202a074c3408fab004a0fe48d686172025011600a8865006601f451e823f2ef205fc0c886d10a0e04940d390ef214a1a0402290dd1d560fe4876976b105e4e12092c03300fa1b4428385370a2e42ec8b287a526d6074c0f781250f2a415c9c98879286e5e1c2c0852f23850056432803300fa28f411f977902fe064436881b503c60ffc1fc86ef0a7e336412b80152176471c8e18b8526d500560d390ef21da1a0420484bf002a437212bcff1202a405c34087fb00561d5c80642539e3e406a0ddc1bb22c9090ea1d925e847f063c0198174838f45dc0d58fda837b406480d8fbb201a152c64d41bba2ee06b47ed41b9aef65ddc7e681a3203106465db91ca82ff145c305895682eb43dc80e81a72399056e5a48d3682af162412940eb920213ea03dcee50e421f3a032c24b05a20b4c886400f84ae06da001c457219a01948ff8003035606a40ad8ffe8007000c8b5800f038207e4122400f800645ac0e9801d08ae433400788b700f608f4075407b801e0e14001916b03a6007498e88b7089e47e422b885f24024334200888d2405003e001916b003a074c00783bd003a480422b90cd08022052007c01d2402115c866800322d6074c83086f50f2e1db43c7881f00ca47fc0ba91ef2bb610fc03d900b001e042c0bf91fd0dc6113c26a83e723f101ee001916b02ea47bcad582872bb600749008457219a074c83086f50f2621c40ab81910b66132c03d810b18262ea414988a1181901ee05b801d2402115c866800322d6074c83086f50f2a1f5403d97eb056906460be817f855e2efa0bac01d2402115c866800322d6074c83086f50f2621c42c3847125d247f4075c40124050326165827a80f7115c866806523fe01ec7ff81ab0bf217c4001916b09a21d4c3c891e50ea2222c89e8291204d01ee2fc800322d603244d380eb03a601ea075c06523fe000c8b58457219a06a4bd591a503de51440758d98819301948ff8457219a05d406481a902b505d622b90cd046e056e07891a48193081c0ad80c914dd056e22b800322d6074c42f90cd00ca47fcad987910ea217e4830801d040e48042f89643099a157c09cc32901972adc52340c9850e115c001916b03a6217c866806523fe56cc3ca87d50bf201ec83081c703fa007402483851bc64c4c0438fa30e860adc158873d018603241e28f51013e3102064c065098a47fa03dc01d240247bc2c38457219a418498e964280cb00cc9018457219a01ec8d2823b00ca19d4001916b03aa074c064920080f7006c900807b00ca19d40199203000645ac22b90cd03a60326830885f0da246b426a8617286e47e41c2931d089e22da03dc033000645ac22b824d20b1019600e920108ae433401992030a1e000c8b581d320c208f436898570f2a1e4c43c887100ca17e496b838523da22dc227978723f10196001916b08ae4334019920303a64184c2b879310e21e5443c801d240208f4032847f070a288a032c457019214dc3f4913d1ffe14d4bb38527219a008400e92010066480c287800322d6074c17f956d20c21e5411e86d10faa01942a2857d0186048c194807a81933ffc00e92010066480c001916b08ae43349b5878f0f8203240d387e9234a07bcadd93931256004c11f824b230e613414381cf29321c3cc5340c988ae433401992031ffe0074900800322d64dac3ca87d50da208f40e9906100ca15dc22b90cd000645ac00e920103a641840199203047a1b449b587950faa01942878545024615f4061832900f603240f78297227903260199203000645ac36881d320c2115c86680210a1e2ed400b913d15fe00bcab692df099a021c655407b8bbe01ec43d934303d222a496f406583a600cc2fc820703fa36148f695ab050e136415b8087150d007600181d522d5000e00192010036469422b90cd046e007490180650d9203248ff8e5903520e2cc5b40c980ca1b2422b90cd003a480c28780032402006c8d282370c16144c06480cb276e44f40cd838b0c89032e032801d0006480400d91a508ae433411b80190192032c8fe860b1692423435d89910272072c2e98a2c8197182c36492030036469422b90cd092a0c0c7ff838b02e5032600192010c16019433a80c923fa00ac32340c988ae433400e92030a1e000c900801b234a144c3058675276e44f40cd86450f2a1f543c7879b00ca1b2411b8e5703be1f0c83088c7021609ac15c40658006480403281df20c1019622b90cd003a480c28780032402006c8d282371e12009403298570f1e1e5c3ca879125421db443c87d30ea2032c9c193772712133426a858b0b1e03248ff8e59035218ec2ae87230da610ec2ff888510f620449a1839b011a1e2c15688ad048609da064c457219a007490198570f1e4a84065937723de4e0c2c080c90f2e1db4012800324021c9c524817e8197032400192011cae) (ReplayFast.packedGroup 6 0x44da1c0c16f0672032cadb9038845f41e4117816f027641f419b867505d2032c42f9039050233f482588d9118908be83c9081045e0cbe0788faa845f05bc33a80cb20720ce411784f120964d3c82a4253865e179a128ccc120ad09060b782e9148e41ac065903910be3eacae187650fe255520c1c1831d221e82065c25103ba074483f90510b1200ac82b93a702de032c9f290811bee27a436882390c7a415444488911c464a843f78287048217ea065d3a702de0ba419480cb2cd509469d381d120a20e9c143825320e20e04128812c87030e9c143801b20fe16240b793a720fa140c1c293e521022cf49744253803641fc0b780a70da20e8a096c1d12bee00ac00d853b0456094c1c089871f4e4614ae093390e1a04b410443a78746006c83f89e91c4641521d1d3e521010e6e0b7802300364b7483f416fa0c2100c840807b20c2001400a8e5720fe141c1cd9039047a05bc3ca88792f0e0fe483b439b90ca41821c5c03320f90d5e1748014869b0aa465b4333999e36b218cc08729110c0e0a98303291a36b2181cb71055e32da17fc0b11e890b8e0a3808708ea04ce05f8115021902ae09980ab0bd23732059c0b3015e3a8a14dc32905350b5e0e588e88267006c2e48e570266077416b860b040a063c7c442d78266395c055860b053754b4002417f80323a5a099c6db0b96395c2e480ab040e006c30581dd03be081452398dd2bba3e2409991408157395c2dd85c5003620ec2e5817f05360b5c0558fb530b90b5eafc82fb01f90a6ea94860b03ba395c2dd85c5003620ec00c84190b96172406f8a21037e243ca7488f10186471c928824f8d0649620bfc60d0c0e16ec2e585c5003205fc510893508aa25241bd417f9cae16ec2e2801b1076006474b95290c1a181c0ee8419040a172400d8869137e3e7c14d91c481ef0b34201807301de0ffc00c86a10a2e15ac72b8d9f05d201ec00a817e80e7100c07b807305ae219400d83ff05d21a6cc08824e85af0b3407b8865003601cc1ff82e9003204ec28b856b1b3e093e03d8015128e2f3207bc2e90846145c201801500f606f40bf4073859a01cc2018e610d4200641a680f512de03745c79185044501ce16682f510ca0a04074802b146603c438480f700e6093c1ab42cd85d20012110c18b04410ae6368820e856f066c7eb42b5867a43ba158d03921ea0e64878429386924372145cfe121dd0a2691694bb22a909e617493570a12140c019925e84ef00cc8404257a97606da129c37b04a3137c405420ba3c246bc1c491c083ff10fcbd382bb08d62c620ebc5530aae030a0bfc80b02fd06f600180051cae00f20c2c4ff255a331a03dc07b000a000c72b840302ad03ae368925680f70ffc00140058006005420180eb000a0e14ad081bc800b001420183ff00f606140ab86d3251a41ea0c2c07b07fe0014075840300fe219403e86d324a2471c1fc86810db901ee1ff800501d6100c92e8157251a3a6484083a302164904033886500fa22d487b400587fe100c0c2851d251a0bec1fc8385074601ec92e9081249e49040858441090220fc423820b0ede0014c69407b830a147417d83a3070a0fe494680eb00f647149289079249248e411c810b0882120441f8845254622449a384c72f0d01ee0c2851d05f60e8c1c283f9251a03ac201807b031a1bac8e391c92386415c8dc85010c2e042c22086391082120203dc1850a3a0bec1d1838507f24a340758403147a07fc7f891c72386415c8dc801f0b2245940eb807d00f507fe11c86810c7a224444981dd108a1e640ff817330ae3eaa0ffd0ed21e2439481782e2837b06344724185880603ac377886502ff01f45e64125847a5eca075c01b10ca462409280c308060ffc1fc86ef01d65b14a4198971ec616d421b8ee2824b4624432801b080605fcad083f907fe190c092417fa312219400d84030d36373c1ff83f9024b03ac09281579a62110a092cc2b180e10c4c208c1e81d7495c877925524a2072c512407b9fe242ec8e691c3129a471a022c06905ea23da010c4ff21e9005600180130a2e005401080ef008a0a049c986990a6e00640fa81ef0946230403d86bd0879011629b80190276145c00d904f277e08140ff8ddb04a218243078e1f02bd00860018013002a04ec51e80eb0026005409d801b004200f61ff86ee8043004c51e8015003621948b086d107f25df409d851700420b4c5a4820526be09f4c4b969b1182520c4a384bf19b210cc673402180560fe400a8865002628f4bbe80190a8a098489c815f13be0084ad089d507fe61f4027951b030a3e547dd90171dca10c45c98961122208f4716886b1995008607780e90056145c432802105ea28ca010c15f0056006400d824f0dd225fc1048ee51c09004e00a80f1002a2194a3d801b00423f749a7824b0c0a5904ae7908f044601143a7835709d213bc00982fb03260ffc46f96b703ea5304460838305a627545d0922511921b7c01e4021802a100c4328045128e006c0108fbb2032406c7f28505024a055c7ed4125808a3f9430c801b04a6406c80c8fbb128e51ec0f781d31f56615c0128793235a21c40de85551f6241a2010c865008a251ca3d801b024a43cc7b2925f232600849b586d10c321e3c3c991ad0fe621c40bf81c703de222c91581d3006225a412b943725ae13342c185850b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x615421741bb826e0ba4096800903fa01441488511015617e40dd822b0dfe51ec12196411a161fc43cc821b2316464c3a98fe4826f0ba40048137025a07f40288291015617e40dd822b04860e5c6f8422b8a2202ac2fc961503c21e4492f863f245906ee28882fd297651ecb0a81e10f22497c0b7d8fd051104de174812d0156014409b816f072e39720b7c23d1e8d04de6f8816f05d204b400480ab00a20e5c995813722c256da09bc0ab116e0e140fe81371256635c387416f85d204b400480ab00a205bc6f883972f9606444f1416f83fa0ba409680fd297618c400480ab00a2483c8018fb71dcd04b6004812d006628f4001816f037603c46e48ea7039b01f47a341c9a4ae0cac91741bb840e04b40b78329039260c4c6e8a3d000602ac1c2932b30a20dfa0b7c0f102dd066e126894682df05bc0968a3d000600cc05581cd03364734be58df0833705bc0968a3d000607f425281c9015606ec340823b01863f2c0cd8c1a839b05bc0968a3d000602ac8e281bb047640247e541bb82de04b451e800303fa129401980ab316a438c8ab416f825a28f400180ab006600242fc805121ea43dc864816f1a1504b6078812c833343bc14583310525060e92c83fd24c100862828020825b04b4194800503fa002409682e9148e095c09680090306066451b90f2833304b4004833721de04b451b818381560ba4028839731660cdc92a412d801207f405585f900a2060c0cc82e92ed262ac1cb98b32f9606a43da87910ea204b20ccc183001202ac2fc8051000600540cc91c9217620b401295b3238e1e441fe8751031a158a0ccc183002a000c0558eb3039657d4061818d07fa093c9044183801207f402880ab0bf2060c013976905de1fc43f5879910e206640dd90f5217621542d984cd0d921be42ad81b70cea19fca2890db21ed06ee055975b1f9606dc03e862128a2336cc2990da833343cc80091c8830702ac2fc8003002a06640c190f324be590c37a85870f2648f443883a1043a49620c1c1830a0a0094ad987930f2221c43a890270abe133429385b128a245520c1d0f509fe060c43787511e760a4a0c1d0f50b664b8487283a1190d04b679d9027051100262fc8051274e0024096818310ca000c0138397039a0744432800327ca06ea0e6c865040e04e20ddc855099a16248bb916522f219fc2ad4183a74e04b400481fd0bf20144432800301fa074401383972976291c42a858922ee06ec6df916e82e71624a5d8a4710a904b605593a70012472c75993e51f0e498c7088dd4801305cc05593e524c64e9c92f805110ca000c01381fd0bf204b4c1e915524aa14ac19b8008825b02ac0b993a703a22db49f28e8f040a497c43280030bf2406c09687c522aa057c1158294825b02ac9d3817324be2194001901b06762db49f28e8f040a0e1498e880b09be04b41ac90ea82e74f94028886500060e5c9d380ab04f2009c2fc81d101e22684b3c917905de05be96892d681ab02ac2fc9263203a256c8bc40cbabda4292064c1cb072a0052028c0c921020e2c0b780d502e6415c09780510bf2032c81c816f0f6a1e443a885630d0641e20b9c0510a8a04bc2fc80cb207205bc3da87910ea23b2c835851105d203c47d5966b052e1674825412f819603248409039030604bc7d5907d03520732097c0c904ed035619b907881930144055907f0bf205bc17480cb10be40e411e80a9a5ba0ae43ca84d51e09014606a9081015205bc06590390a220ba442f812f1f5608bc1208253034e05cc835879729761d8c825802f05da0144194966b016e15f410486750191090611780d5210202a40b780cb20720ba442f9057003641fc96e86d10f2a1e4c3ea8871294a41c4015801b04120b2c15982872b56078a117c0cb2072035411e9080825f035484080cb207208f4015812f00be00e406a9081015205bc06590390a220ba442f8209059603c482b8b8920f21a0413d412f819640e4269816e81ab032c81c816f025e3d1c06a8237039b03c482b412f819605bc1748385025e4cac45b81cd0b46078a0e6c16f01aa0e1423f907d019640e40e6832904a203c406a41cd82de04bc9958385005602a406581cd20ae08240f1827d24fe41a20e6c16f05d203541c2847f20fa032c81c851110be06a40b887910ea2073482595f120f107360b782e9025e41fc06a838508fe02a4a5d8a470b3d04be06a838508fe41f4054816f019640e428882e910be006c82b81a902e21e443a890790d0657c49c5904b297641aa06acfab20f2060c1c040a9a0f205bc054906b0656032c81c812f01aa420411e95ca81ab04bc05480d50066090206ac1e5015241ac06a816f05d20732097c1e5015241ac06a816f05d204bc0c18fab039b00e402f8033069d060e06590390092069c4b4813b20ad04be83c816f015241ac19580cb20724204aaa87f10f32060c7d5839b025d060e0b780cb207241e4054906b065642040789057047644da06ad079019640e482580d5033a0cbc5c440d582de0cac0658183207102a605480d5025f415c0b79079019640e47d581a7024d0356054905720f2032c81c816f01aa41f40d4812e81ab02a482b81e501aa032c81c816f0a6a58fc23f834b07a617d41c2836f1092073484040a981e208bc83c816f1f560ce406590390a220a5c8258541269e0e044b491690152) (q (ReplayFast.packedGroup 6 0x7f40b280c90012008c007925d02ea4904480892b00e20ea4c6d870e804b0324004801505d2008c055820721e243dc85290ab208e13f44854009801e02ac2fc803f00a200240968033004a0234054800301aa031687a90f70da239e2054c03f011a003c01982e9000a01ec0de918c811b0144004812d004a05540078033004602ac2fc806107fe43c492d80a924b9018600480ab00060354864403f807e000c10381db001e02ac0309047011a43d492a87b50f2e1fbc062975b1cba0cac6e4922c818b02ac001800f070a209c01993252ab6498a046c061040e411c01f800303b6003c055808d070a0e24b8984fd104e1ed4019900d0f2e1fd4920408d807e000c2848061040e411c0ed85f9011a161c1ee887510ee1fbc3cc87b501a6031400140d38006003c2fc8dc91d4e3bf2046c00f21ca48e4bad9531065640346e4921c80c300fc00181db0046003c05585f921e2496c92887b50f2621c41ee923b00e20184bad95310656405c6e4922880c3081c209403f83b6008c00780ab05d228f400283ff06520d1c878925b202e48a428595ae8047003c055801908ca01840118003002a001403d80d32319008e0078033004600fc0ed810e804700fc0ed808d00c2119400780ab0bf204ec0788157146e43d47dd80231cf102360b680ab08ca05940648157011a0184007860f0c1202ac07880c9005217e47a38e79128e252c8b0416d82ca0324087c08d00c20732064c033001d02360b2803f03a601842fc80ab21ea087443a87ef05d2003c85280330b1243dc08785ad1b923a9a030c0ab039600541c9806102ca43d2030c0ab039600541c982e9070a00fc007816703fa00cc931823d226e209c07e403f80a203240288009025a00940aa80ab08ca003c01981570bf200fc87b926301aa00546c24025804a007c7dd403f82aa02ac232800f0066055c00485f9011a01843b7876d0fe221dc3cb803f11f600540b690f4811b042c028406182aa02ac00481e303fa0144abc808d00c205cc1438d9702dd05ce05585f9134e073c872923f0b02083a0b7c00900a202ac2fc879510e6615c96b90f482ab02ac00481e3001e00cc0cd807c821f02ac87a850905d203163618fba801f02ac007925f018a45dc2c4816521e617e40878237047a08c48e49261232603c4b0f964108024064afb947b2a52496476988ba821f03140b280ab03c6003c92f917721e6081c2fc810f0052085c1c288fd1dad04deafb8496821f003c06281650156497c8bb858921e6142c2fc8003002a3a740c781cb03050316055800f24be059487981d301aa0054062832903090316007816521e6074c06a8004804308fc3688190802701fc4e3400f83fa055408785450bf2003c06a8003002a001403d8329026d003e0078021070a1514102816f02aa043c0b285f9002603141748198802700540e3947b002600a40b9400f8042024c1c28545040a059407881bb036e390400741bb82aa151410380c505d204e4bad40c582aa043c2a280ab0bf2000c03d8ebd16320ed46c24021904e05bc0aa810f0a8a02ac10385f9018a008400a81ab038e0ba4014858910aa23f4992402182de03142a280ab02aa043c0b28021040e17e40f082e90f6a06643c8838907261d44813855f0a4e06ec8a3904722a1078605580031d7a000c055840300f6579460980c307fe072c2da40c58a8a05540b2832905361674a3d80c500520012062c32902aa02ac0b2802102e21e4c438800502aa043c2a280ab040e17e417483dd033246ac19d9047018906eeac4932e83331ed43c988712eb6240cb3c418fb07e08f479b887682df074c0b7810f02aa035400a8545030905be0aa80d5065200120aac165015605540b790c907fe0ac20b7c0ab02ca07f408780210bf205bc00a800500f60ca42d9886f0ea23cec81390dd2976425a0b7c165015605540968fbb021e00842fc833b114e1fac43892d70b6643dc2008c8682ab15140b2815502de06645d0416f82de000c1a482b51f7505be194854505d254f42fb966282ab043c0b281d3214a16242fc81551f7603c485d818f1dfa0ba408781650156081c0b7418f800600540c74155821e15140b281d3214a162410280ab03fa01fc0108eb3040e17e40f082e91d7a004c03d8bf921de2a1c5da85af290a06ec43798fd02a90786087816503a642942c480ab040e17e4001802310aa05be27e90470b29043e0b280ab021e43d20b2c1db0011043e0b280150a0a02ac2fc9255021e01440fe812d004a406c19e95b30ea605bc3c8410f83c2059400a8545021e1794061410f8156151492a901b067a000c5b680190cfa498c1fe810f0156000c1fe925b2902081c1fb871100890786055925502ca005400185451d6600641a494d90bca030c33e926307fa520492d96c505ea043c16b41bb8a8a098434195f50185059601485050a8a02ac2fc9255066e05948aa88f907ca409a0b2c0d505d215140dd81fd02c906ee05585f920361674452922c831f098405585451d66100c7c38920830b17e406a800300f604de02886f50f221d443c98871004a061477a85b281fb400ca5d916081ab0ba409680090156014409b80fd00664074c5a8fbd0156498c0f080d51f96066c0ba40fd85d204b400480ab00a206ec0c780fd052207848e5822b06b2086a115c22b00a1086e0558701306a) (ReplayFast.packedGroup 6 0x4dc00d807d072a11fc12e87c3117e43fc56d439583ba04dc17dc01b083504de28d8e5703be0bec09b803300a2077400e86e500361ec47638a47036e0e5456d4137826e02ac857438fa05e43c209bce570a360bec28d80ab0066006c86a8e57085a55cc70381df26fe130c5238137071e2abc8a041378a3602acab981d500360fcc24b813708c643ac08f915c8987435457786650d461d044ea84c301661e8a1cac395123d140697c8115138d13f6868896a89f727fc5e344f181ee0d521c6c06708d237141c644578012115a277c009202e11fc92c44eb81aa25d21f0c2c1013e0f82272c2730aaa260c37e8f6a89b31774baf44d583ea34da238c145038908864da8470814b177c05240cf973e2d041528b50805700ac06740198032088209cc02b02710afe01582be89a700642f744d180321d12266c01920690976015825c875b00ac1d6414980560522265c02b12b11326015892487db00641f644c7803224ba262c0191a7d1176015845c894f00ac44744a5803220f224fc0190b79126e0158822890300ac3ac42478056091a05dc019017511f600c86d6864700ac191447b805611ea239c02b0e1111c600c8c4e88db006437844598032246a22bc02b1e8911560158adc889f006465f444580561b82221c02b0a7104d60158134862b006418a41bf803206fa220c019143d10b600c8a0686fb00ac1be4423805619c220cc02b1ddd104e00c856887fb00ac4ef43f7805629621f3c02b31b90f9600c8cb287bb00ac71743d580321afa1e2c0190cd50ed600c8444874f00644de43a58056411a1d1c02b0fc90e860158918873700644ce438b8032266a1c4c01913310e0600c86bc86ff00644c9411b8056046a1a6c02b2e310d2e00c85ec869300ac976433380321902198c02b11a10cbe01588cc865700ac54f430b80562ac2181c02b15410bfe0158aa285b300ac55342d780562aaa16ac02b14f90aee0158a6c857300ac53c42b7805629ba15ac02b14e10ace0158a50856300ac53a429b80562b12149c02b15850a360158abc851700ac53942898056294a143c02b151109ee0158a9c84ef00ac547425780562a2a129c02b152d09460158a7a849f00ac576424380562a42120c02b159908fe0158af4847700ac564422f80562b92115c02b14ed08760158a8c843700ac579421780562b52107c02b155908260158ab8840f00ac549420580562a6a0ffc02b14a907f60158a8683c300ac57e41cf8056296a0e6c02b14cd07260158a56838f00ac53441c5805629920ddc02b14b9066e0158af8833300ac57d419180562a620c7c02b159d06360158ad2830b00ac56b4183805629820bac02b157d05ce0158af682df00ac56c416d80562aa20b2c02b14fd05560158ad0825b21941ac412983fe309415d8c20821f431c0d591de820f14642bb40178066005a07ecfaf006603f47fd82b71f8903f6bcd830a81ab002406a80f102023a8401581d10412017c40582ff09c21c4c38689852d2e057a06ac0ed00564f940ee807531ba1c644718e8e81a700242be402580560092067c1d12021032619484a6818b0b649d78d0a816f09bc13880c2815312243c140a78132045caa44041829a19942164029805232da01fc08700a100a6014814d005201045b8803f13720abc6d6404196e20a8c695403f8056010401f80a7092e00fc60e803f1b5a2b841c28b710082368407d80a71b4e051c5008a032a1a212c4288857106a4a240fc974b0246318400a82c1013e0f8405f80c1005a033c0408085282e236a01fc03f16e212546c580b7010e01440ed8cb7080211ec03e40a786660c0c5998d4a80830104b9a80298052352a046c6b9091601863ba801b2fd901060148d4b008236b424586b90eea2dc465b801b05460b54695811f03aa0a62020c0291a9600fc6d38b7129c60a9c4258d2b268607e4afb8c61036a027ca50947f1b2253146c5403f80562b82014c34d16e1009605582090036248a011c04104da09d467c400f801600ac00480f100be00e4007810104120704515870d0529003e02f803900562adc004807501e2003c011857d148e06346d78b73054e34b2011c02b00123984094400f80562adc02f803501da0f54ba9871931ba0024007802320de073a011c1c503aa074c229400f80be00e407886a1031a030c0e881b6801700acc6e800901e2039c780807501da2adc38c80390016003c7118101041200940e28029044a2034011402989d605fc2be8524804b28ac0fc8e610afa008e52390ea801f00ac0048101051a08245158e610afa291c0c68daf1a9a0ab45b9400b801249fcb0f83a525fe0a3456382088013002c09680c9001200540b280f100fa003cc908826801f081c005812d001205940e980ab001e372400a82e9004617e487890f5214a3a9c823858909fa3bf2005c009002a0ba405580c90bf20594005885f01aa0184062400b801e183c30481650192002400a80230156081c0e9800b21e243dc87a90a5004a411c368891521ca0a1c053400b83a6032400480150bf200a4046800b22f2240401f85890b3a0e240e488548017023400480150052074c102800f040e17e4054800b047a277c15c804f0b123f6a054c009002a00a410385f90da208f46f8820f070a0e242c488fd22e102360fe81650192002400a82e90156498c07e8106807f))) (q (ReplayFast.packedGroup 6 0x2cd401083bf001232a405080a7193e0c1c0438483194e1cbc4e340a786520bd40538025091e329c59a800919520c0c0108489194a125465686a931ca0f6423285dd027e0284397959105fa11441af80fb001e25b4a418ca306020f6c20484151f1e392c78b85a90189029e012848f194e2cd40048ca90912329407d872f08ca549a012c00f014e60dc06482f501d632b44698b35306e329c0a9846b194a008400780c901d632b401284bf014e0bd40048ca906060d6c1b9897d0866328c9e2813482a7029cc1b80c9001232a4653872f0042003c18180a1002711441ad801311c103ae053983701920bd46538b350042003c1818009195211dc228835b076503266538303166a04fc0048ca9004217740508c9d05c232b423b971d1d720cd44d440a786062cd409f8021077e00246548c9f060e021c05382c705f632b2053cb350606327c0438021001232a40508ca70e5e273a012c9131d8900866508009004a029cc0180212d02029e0ee8b350cea002406494c0804b328401280a704c232740758009032a328ca6083d3063a054c23e88b0832b327425f840704c203ac0048ca90aa60c0c5dd857d137e013ca6088f3203103ae25f800919520c0c61b809f0bbe5fcc4428777166a04fc3e580bf194e021c19240a7804a32840538ca32f6a26fa053cb35097e07740ca80b50bea1964194800919520c0c65387870866213c4258851105620d44408bbb2226260c2ec80eb193e2f5c1e980a7002a32941ad8137287e20da075c00919520c0c653878710a24a24426877d05c500966508025001232a425f8303166a04fc0758195194e10cc651830f01be520c3b483d9194a11acc7286fb06324494b0741958012053cc1b96190043120c01040eb86062cd409f84bf001232a40ca8305194e4f5439c800f24aa494c656803301d50c16b0196690dfa13da0cac009032a32a2012c303004a04fc59a4025897e32740128305064b61f464f4305966a12fc64e8025001232a41818087060a002465485ab199e32b2012c00919520094653431980120c62191d49301be0c3c2f584288633327c1818b35010e329407d96e1195100866678307193e0c0c6548cad001e2cd404394b5054e30dc64781c11f4e2eec02883d31e6a076c419853b04960082183c303194a32a464f8ca106ba20743bc821f166902560508094860b52e45dd42fb81423fd2170cc9d0606329c04484bf086e21f442888811952136465085530902054ca6042c789164ea20cac555177504d6209964c81930c0c6548195010e327c17e8ca70e5e04d400784bf058e328405085dd2b2211dc23580c8858f01fc0a98c9d097e0c4c00780f712123a8a0cac153193a0bf46538ca90e5e0c0c09a829519420c3c6518195097e022465684770a010a564838f4e832b10cc32c841f022e00720a9c153194e0c0c04484bf05fa28fc5dd415385fa329c1818ca9026a2eec0278557207e12fc653830319520ca417e872f026a2eec0278801149e61041ec83e902a50326656872d194902ae37e874a8113065405586431692193405586ef07fe1cd445e8dcf0d6e1ad435d85c72a325f9c2278e2d050211fc33983c1000618a406488bf089a137419181e3128e372c0448f468157006c0558304814b1cc4052425d935e12da111c72b0d11087e09f831883ef395c5a54041850601020eec0091a6d075635d88aa832b395c30d4153826a129a051c4f3079102260078de280b30c940444025826a1262011c5ab24a9007624e94ec80330e8c76084710935003e72b801d015615f4011801d0a2602ac3e7800f0032006c73081d520de134469b8fb503ed008e00e80190156006c72b80232a2e198cbc14023803a02ac10f401d83ba0bec00cc01b124600642e984bb0039006605580231cae146c32998d90c3e0064012800f03aa0a54201829121d500960558195004700cc011851b0156075400d937f0032077472b800f052a1f3493b8bb88047006c86a937f00461cfc3c2871d0735008ebed801c8033077402c80230032089c274801b029e009202cce570032006c113800f04464dd427084e900b1008e00c82270c56088c0118e5709c213a400d800f26ea01660ea8058804702ac011814f1a6e0754a75812b22224ac2012d3a526ea0c1a011c1530145006672b80190036008c849802505f6188ca7382c709ce0e2a051c01b0e8e4c8a012c01b0146009438192fe8147053c00c4025a5620062011c01b0146285200cc01d0156006c2e085d1078a00643e792fe80330bec00e80ab0036146c01986230ba6075474d937f21aa1e24c61839b0032535c23380cd1a6d00660c58d36801f02ac00d81011a6e003c019801b003243540ea8ea11455006600d8101003a174c2e885c101561d24011817f0c42006401240238036040400e85d303aa012412e91c5015634dc67d84231e6a1c9442c802312b9097600d8101001e00cc00e85d303ba02ac12e81b70246030c7c481d7086e63bc8e4425d8156006c080801d0ba61d24007862110d1003e00e825d147a003a12ec01b03ba106a05dc31f017612fa0efc5532ccd04de1709814803b02ac00d8137003a395c0ef90950d41077e055801d03be07740ea8e07026e006c22e841a81772acc2b092710d02499a00ec137003616fc2e7801d0e6a02ea00ec1df0156395c74c801d03ba) (q (ReplayFast.packedGroup 6 0x51c2ef898d07c222a4a8e89d128fa54e4b02802d09fe029a066c0fb08d600a4397822f028e301c0d680cd319906b611780290e5e59ec42888812512282c50486fb0d5e1ab44ca85ff09fe15240fc92e51a9e3a4c0d68ff8819b301c01498e507b24b0c06640e583f2353a066c35b045e00a4397967b10a22204944884b1026033412c8d95002a0d74a82982306be0392066c0cd03f20704875451b83f202e660380b91a9d146637d8995106217fa28ac0891b0d144e0eb8122819f2f7458482a31779002600480ce8603002418044d580121352083c009020d00a60048028805700240154075801201d21dcc00907710afe00482be8a2300244c4447f801211fa091c0090245132600484c8848f0024123450f801219ba286c0090d99142e0048e2c8a1300242cd40478012011a178c00905e1141e0048f2e8433002410c444580121112282c0091735052e004814a8a070024317428f80120a3a27bc0090f9d13c600490ce89df002440644e9801241ba273c0092d9d1366004871a89a30024c5344c38012178225ec0092da112ee0049698894f00249db44a580122d0224ec00919150a6e004829a8937002464b448f8012315a241c009188512060048d6488e3002469c421b8012086a10bc009042d083e004820e839b00240e6446f80122d8a233c00919ad118e0048d7e88bb0024671444f801235e2226c0091a4510b60048d728853002463e419b8012066a0ccc00903310646004819088470024678441f801233aa20dc00918ed10560048b2a881f00246f44407801237ba1fdc0091a290fae0048d6a879300245ce43c5801231b21e1c00919890ed60048d32876700246c043b1801237821cdc0091be90e560048cdc84171944105438b814610442c6420b80c21cec30f822082b732ec17a8cc8826300243af41058012056a003cccf0112076c0e9800708ca12540988db30c4e0e2cbf6840107fe003c0828245145a0e54105823d0b710e5613980b71eba3e62082c4bf0042041413a82448717001c24a847a820b00847a88c94800f0e5400786ef0066192432894ad136a0e2c0e9808908f603bc0498ea3073607e439d98cb1e0e4c1422c8e5f020a001c2a1439b801234dc8e98284872b002400786ef006652b44da838b03a65fb469b840326ea28ac9c6961f28b633f41aa8ffd0c510e2e413838b012625ca1c5c009001e022402f8db70bee15f401a81310012237c24a86510c9226d4110873b04310e1e9f286ee86f32d4c25f43778012339c2d58ce285e7142496982f286d3027c04d95ea864b3f4c36890450b260faa04ec09d01810c660498ea2860f0024acd8d368607000c092c8651fe2049418142eb808a0ca41754125947a345c8e484ff217600548e2867d07fe471c36781248607003c8e542e387220ec20b1c00902c50856333874107861a8a0b1cb490af901063f6804081eb00b401794fa80b303d410a82e3029e5f6cc1b83ff117e0a4429a98311e92016207ad18901ea11ec0b1801b263908569af821482c7333c9af911482a718dc0a940f585c622c40a780f526be333cc1b80db07fe058c4ea430190d634da171c0f101aa002423f814f097a100420d42e1908614d429e86a2858f0374132d3d50e0a33cc0a784a482a718cc972406b804a333c0be8d5d055e0082012c00908de355c16381471ab21cbc01281530972212c409806b1aa217747a79765018b0bf43fb406b858e0b846ad89cb1aa6355c2378d590e5e051c0a984b9109e1f240758c5300d60a040108cf701b20992035c17d01d6314c171825906b60b846ad85f51aae11bc1638d590e5e051c0a984b910a2220401283291392273403584f10a8a15c42b596030bfa26542ec85db135635541bb83b5208235741c38613054e16a42808d1b018a4c2c0e0916c85c70b1c1708d5b1396354c6ab846f1ab21cbc0a381530972213c41582fd28ba0da467b42e18cea054c6ac846f1aae051c5f585551f420c120a9c2c701d6314c6ab8d590e5e11bc0a382e11fbe037c0be82e3061e054ca4182590ed212dc1ec835b1aaa0bee874884a85c70b846ad82c7004a35642378d571aa202845f58555002a4cdc174943085c30b1c0128d5908de355c1708d5101422fac00a82e906b20d442a282fd266d0b8616380eb18a6355c6ac872f08de051c4e58d5300420da467b80d905c212dc42787c904c90b860a982c684cb2fac32f826528aa092468d817910d50b1e0048d591aae350423782c701120e1c5f5804f0aae13bc24b80250fa2354c2189014858f355c2378d411ab62fac02784ad058e027c6f642c788de355c6a0843710fa214494481470182027c629872b10b235446ac98253225065601780a682a7355c0078387142e1cb47ef80df061e1da2075c1e503b9035e06b840e8193177c04f872f028e3d3cac884771381029e00f80570ed61d82012c04908de355c0a380ed01e2039c0048d590e5e029c4b98beb004a2e5442c96691aa251f41e98c52814f11fc6ac804908de355c0a38d41000a0ba452382fd00765324c898d511ab64354252402597d611fc05380251fbe1a843269114814f11fc6a08c912f760012012c47f1ab201246ab8973172a00946ad984107f61a82012c46f028e15549ff86cb1aa20de4629402180420efc0048025014e03242478483060d029e01284650606) (ReplayFast.packedGroup 6 0x847a8888304d6393425f808917990276025809c85df151c2ed961085b304d400182d9187e00b4669400d909e20aca2e82fd07a20f3c04c870d0019083e187948283cf0c3c4b98350833b07e4010413580060bbc25f872b026a00841078123029a12940fc8483013e12b40ce841f0e765fb413e8e5f07720c84456836b03ce162c1b4436b810e273a1b4c00f002a3bf48aa4321800604d4010820f05de12fc0fc8123033a107cbf6827d0772127413084a50e56051c00787b90f7a1f244299501096e59ec233846507c20e520cec00305de12fc091820f026a00840fc8483013e12943958147001e11dca7182a728fe271c425885109360f0c03f9343106a4a24060819d2bee078c1ca8865287e06861ad83b6833b083c241809f036a07440f383b90342067413e90ba85df04d45a48020826b0b5c17784bf000604d442b87e3318a048a09ac4bf0e66083c0a387b3096e140c21b80df00524ec425284752cf60f0c1ca86c105ea04d2177c08905af107c15684a480270284397801283bf10dc0ef42039366200c1b5410787a600541ad837106de0ba4c66846527dd00ee0ff84a5283e2cea001c03b000600840528f15178d02960448f9480772d2422e82d7178e00ec00184bf03f231042ef809f100e221443d877726861a3201dc2d7027e2cfa001c00310ca076c22e82d7178e1184194803b001e005402881d108da00840ee873112e207943f087df1036220405283971a16330c3f383b725420d6caf6941f199a02d4c308511020e12fc2aa9176814b11745e3803b2226608c25f85111999000e22e82d7178e080c01d800f08da00840a28003110e406c0d590f4800700ec5e3846d03ba00540018377072e11e2001c2d708ba080c00a800f04f200ec236802108c20ca4242804d0e623f2c17787e72542000c190805106d24a62001c45d002a1184194800f05ae00ec2368021014a0ba400181c1192912166c98fbb072e3f2a101c03b040611b45e342038092118422e82d7004207743988d9312f6333459f80870406330a230c03b08ba0b5c65a8461178e155c242846d88ba0b5c0fc828304fa11b4620448580420774398814512f62e2c666817910d63252230ccb508c20b5a236cc890f6e12fa22fd821118500ee16b845d007600844b887df1102117c25f8729167e11b45e38555263640ec8898c41199a080c661837708fb021c23cc00700a100ee5e3803b08be12fc22e82d7260a32243db81f9188111b616b803b1fe2118465a403b88be032c65a805f238a012418182e9019600ec069909a88bf117c0448ce688c3013c5e3445f967e0fa65a482ad00410e66065835886f3100c1ac434b81963fc218ec9732609096e6678f151799035693f9673118100ae01580d4837f1564289403f897e0a8c69a4025863a06fc01284890bc606fc6c1825b1af62d9423b818508c650bca168d6706b61142012c18504b62d9401f8024863b06fc6c1818508c6096c6bd8b6508ee01fc1538f7b1a4a566c62c41bf96ca0d2c1bc86b9063a35b4a3986c10e0617340df431d84b635ec0c284630d9231644e0809f06f21234007831d1ace5ea4a0c835b07310c760c28c59013e118c2ef837904b635ec3978149093e0c721f0d4ad28e50e666a6800711c10de612d8d7b030a118c0128b65131a31641a5cf5d020652f212dcb6504b634941538ccf1b050c766a694b10185096e18e8493063a040c362848508c20d6c6c1825b05310c76231831d1b06356c08186c5030a566c62c85df013e276443d934303d606d414c431d82061b1495c8739090e5994a54939f271a16fc2e7862d0b6e0d2c236425b830a118c0da81c118b222a43de9343103621eca0f89d91ace311403542478bbe239a073d35f03b9034601590ba819703b4073805b1d4601dc3a6847300574f9401540af8cea0224057407780b601da057c15f16920de2015c1db1cae2194015805b08fa0eda056cc7f03c227446f9405589922f32015c0f103a20c7402d80551cae03b4015870302424c8c0af402b81da039c02d847d1d46074418e880b09ba015423f86a104b602b406881db1cae0d3c98e80af2b7e00ac43187a2815f395c9be83f50dde135a056c1db03a2395c05680af03ba091cb5897ed019653a44a2431d83b625cc5ca880b1c46137427084cd2e0a089c161892725fd032e35889051bee0e6431240038006117c7e580ca860b024c42d422faeb6000a07acb490a29039617e829481b303d404e40cd93aa02e6051935f1b55028e0728d03017203640668cbb08ca12ac5ba88f708f21f446c780a31b39036606c80b908ca039425588f703b632ec5e1927681b302e423280cd0956003c23c8d8f01ee0ef2051c0d9019a08bc01482610506353c9f580a30fba36543e4942f28aa34ba05cc0e51a0603345a480b881cb033407289d4842b1d6c0ee40e585020852066cdaf060a039450d92c307d236940668b74860b36bc681830504da301a182cd031b5e08bc0148147180e15543db830518c6286c06f822f00522dd40668da50ed20bf467e831d19be365218ecfa7063a0f8443590ea87c3037c0a68a1d1d4506560ca81ec835b0e1497240e5845e00a46d7887d10ae1f8c3978147180e51f4c6280e518c50336117802908d600b463180cd0a36340a016c72f2cf62144440928910964d0c42b80fb08d6)))) (q (q (ReplayFast.packedGroup 6 0x9cc00c849880ab16ac4124037b1ce0772010d87d00b20084c3e806a80435f6cc278385199e00c44a8805d012a01540108d831aea061401b8d66804300842d59113110a1dfc3bb87d9026a021c09f8132826b09044678154812b085c23783b3090210b446788392512087a02ed84f070a077416383c080ab11bc5b38b5b00aa2d7a010c16f004235a2018c03102da2fca01bc6a9012900c6018803717f211dc58340378062072c0358135160d00c6583824502460ac49f6884d0efa0544afb8bf101f600c40868bea8063048c158816102a20bbcafb8bf127da2144440892d12620e1401886fb0d521ab4357899505ce27ea018c123056205840a882ef2bee2fc4498892d11422e949f6885111024a240a3803706521ca44d598e506b60f4c5f680a10bba564402e950526220d841af80310a9a02141ef875d2b8504d6007803702c219d4158812308d62fc417a8007093e38345f6835b12fa04d46e04151836a00dc19481610cea24b449882b1024607045d28151114237040e5806b14722c1c0168bf0831701ac24a8007284900de001816102460ac45f48675051e00dc5fc8ccf17e610dc0a384990472603201bc00f031661f40c5812317d2058433a828f01a62fac2d5926d086a2fbc01b837d2115062e5f9812302c219d41478be9086e0ac40a386c90a1a2144440980d0da217f202ac0551901058628a80c282b753040ee41519a5260520a7c01916c22d947328b5c828306dc01581b881ff19d40df40dba166000a02fc075267500e601c897300bd031617482f5000901560a8888480a31aeca144021843e4d8c81d400380060154010403b80920312001c00302b612fa001c67501fe00ec0a28003199e05840c58b45029e096c0a096190fc233243bb808709e602fca428cd104ca0264623986101ba036c1e9983700a2065c11697008317058400180ff0596333c156818b16764f543828cf302be4614751418b807605141658003199e17744bb8d8681ff000c07f82cb02db333c6c340ff81fe05860018ccf05ad03fe07f803b0006333c00781450596056c25f84f11e2a567444387dd0a1e1e9c0278d93036601fc0b386e903b9056ebed800281ff61f4001403b807601569af8002807700840ff8003199e0ab4185400381fe056c01d800300aa5d5478a82b680ab015401d800303fe03fc156830b02b612fc0078443086e0bfc09a816d08d60a7c7a8832b04c21334a5e413589160f8202ac03b026a056c25f80ff000607fc0a182870bbe015207fc15b097e00ec0ff8003026a1cbc0108161061602340b6967b10a222040ce80fe82c3056c25f8003007607fc09a94e310a222040fc80ff81fe0a1a0adc03b03fe02241f4830a81ff201c15b405592ee0ada01dc0ff03ba04d40b08b49097e177c00181470f9600ecbf6827d1906062c4c6815b00a9062e58087b71661056e01d81610006051c09a872f08ca12549f6947d177d015601d808d029a1cec07f97ed04fa397c130813502c2177c0018147169212fc3e5800f00c21bbc4da86b70c6219440198e6508820b6201dc13502c2177c0018147169212fc3e5803b01fe003c5a280b9131a00b402a8cc902b6338418e80930775058607f803b188e022425f873b0006051c09a872f001e5fb45d1826104fa2c6c2aa84992c6630e461f868f278a010415f816100e7021c2804041892a237ca56865108b100ee07f8003026a00ec5d18b49097e15540a68b1b08ee538cc638eb9109e16ac61e87ff0f4e0a9c61d8c35008230cc13e93230e06461497f831d02f230e402784372cfa3d1c0d7404181fe04d40018555028e003c13682e52c6630e461f82f501c2079a01dc041013e04d42ef8003028e1cbc580980100762cdc3de8885115a4c644c18601034a068c59884bf04fe0d2a020c003028e04d42ef85650e5e11dca7182471ef627444fd884b28fa13fc9a188a9115a00bc053814d0652075c19e833506761d04141807300820b848f4403b826a000c429877710364fb4a71951d08ca0584100807f007503fe0fc80fe82c3119427a87fd0d72018201dc00f0076238459b403b86b60db401d40ff826a008407f8003028e1cbc1358161055a11ac0448e5b09ea33840c580a3142250cc668418b81fe000c2358135055a338427a8465286633443e88cd903160e2cbaa418ba8660984134864f191a03749d5929509fa062c1b9837507da047c1f2416184d6022407f96ef004209ac09a80ff08ca000c39782f71cb62d1427a832104c209a459893ab252a13f40c5835b06e60db41c48b3b0d4215140b04321826a03fc001814712e21f843ef877710362204a198b3b00764c44a828955009a0e32135c003028e03fc0108135097e09ac232872f001e1bbc318820d160211ac5e2959b048909ae25f8135004203fc00181470e5e396c2aa8f1511aa08344439633293a1b3c66c80cd301e334207fc13500064fb442b87e3064207e4010897101fe3c546c340ff800604d40fc802127da215c3f1826b064225c413086610cce26141b494eb01fe3a8a1b4d37f00662a52190c003026a4fb442b87e3001e001c19081f9004225c40448f15048a0704a5e81e300564dd2190c003026a4fb442b87e304c225c40ce426b83f209ac0018321191a00847a88089137d0c861358b31055a0672135c003026a4fb442b87e303f2) (q (ReplayFast.packedGroup 6 0xff402d84c30042006400e8961096a2144440884b102600c44f789eb16ce031c04d8d6f022e3d3c0898d6907b60f4c007835b135600549289255132a1abc13c84970a9206b208bc03100b6031c5b384c30042006400e8961096a214494483fd013a220417e81171422216475c80a300921fda08bc2fd13d6130c6b4825906b626ac4ca86ad0d5e153c2a485571349026e1fe801d00b60094010803101360bf44c0409b818e130c00c8961096a212c4098f4f011635a4c0780a28117013ca784067803a04cc5af406386b60136b46801480975e4c2d5839702de008e02780bc8023016c26184b110a24a2442787ff0062008c10b83b3009e1aa498880c10902026408a809f01366334247835b0bea0f5c17e8343067e1544008402380b6130c25888511102212c41a80310aae3c44bc997650bba012c198832f02de022c12b824100461d9c951878d06ce111c64c83d907b60a340c7853f10d5012e2ab97650bb2177425888511102265442787ff009e04dc1a2811501366334a4d92bd2599008e2a785a90bf9007e00a812f04f222cc03180673199007602d803100460074083804f028e130c01484b928fa31440518b57054e566c68c401d82c2073c0ee80230062012c026805b028e05b40b0801f0652009423788ff302a0074427884d022e026c050882b101e2d6ca1989cb00d63ab45ae85ab0aca599c1ce839f0dfa17642ed854f1cd6080c210416d96ce058600f805b098600c40b083b302de031c00e8115014235a4a1996b300d5058602d801f020e11dc2618500803f007c0ee40c789860ecc0b78c5b2146605200fc0230092016c0078107003e3cf4043846f16ce16acb3392690a8a5e0200fc05b0986008400c8023020e12e44288881003e10fc035943302c211bc5ad80c716cd05860b083b3054e566c2264161820e01aca198021003210fc02d84c3006204cc6b485dd29ba64ccb01858705c6153c94b40c7828e1774a6e993319023714171402380b6031c0b081dd09862164007846f16b62d9ca19802300d5058606381ce820f0c1c1fb40c787fa016c2618021074612e44289289017a01fc018861100d60054174800f1f2d02d6044802480b7009401080a4804f03844b9800f05ea03841a883131d45009605a8027004200c402d8d7b004a06140a4872f1aea031c6c1950d28fa041c62c413581f60432083c0251aea0524a8688512512212c41a881308d2061401d8d6707a60d6ca1f8b6480773ae47a7803b2621031e02d80251aea02d40108d7b0e5e009c0078b6515d259ec426877d031600946ba80fb021a061202dc02100b6041c03580c7031a11f45b040c780620d5c02d810700d6003c063848b000e22da063c0b50062155402d8107026a01ac0078161000e031c0a881dd2bb6005c7d34161816a00c42aa805b020e01ac010846500324db442888810bfa001c0a741539d2a095a00bc017094d05461e981dc829f00541cb812e826b01ac0078031002a001c99588b731f6122c268837a820f016c24a802705ea003c054c0070779016e0108f950042016c05a8135009202a46b88019097600c42aa800f096e21444408807029e05bc5b38d7718b62594752899501f635a403f8106829f00c405a802100b635c425d8019096e2144440884f1132139400140a980b604d423f806b016a00c42aa8021001e42440a784971afa16ac937405b804e04d402d802b009202d40188555004202a4035814f16c2063402a8d7c829f008400c806b009202d401885551d5a4db442888810bfa16ac0b7813d16cd02a61bf8329001e0e1417a866d091202a40a785550032054c4b28d691abe2d6c23b815082a710640c78151886658cc139905e829f06346b1801927fd04d60108f95016a00c40138021026a2d9c0e7801900063e6431a814f01be05442328e510ed20c5c26341518aaa581437e8228826b008425d80b5006215540138329074604cc0b7813500d6000c13996331ade054c9ba815082a702d40b780270042003c14291392f6a4f841fa8d691ae2004a0a8c0a91aee35c40168eb918b6603c6b4413582de01ce23a807282670abc00140b588de000c05a82af076502d6003802708de085c0078133010e02d2099c007025e00c205ad18f00d501761398002804f0a3c010803100ba000c05a84bb04e6009c22789dd13c22d846a483a3009e28446b1813302f262e43d587a90f4e1ddc44e887f1ff204d42fe413380420c0464a4027816a01740a38003006209cc147963301a604cc01381531a8a472414293e102a1054e0a382732c665c6c51f84990caa0bf4a6c83ea82a3351c2358b56826b09cc30084e50dfa17642ed81530d0d009e0a3803104e6008425d84b7109e21443ff87a711324a244408135004e054401489c3138a581427286fd0bb2176c0a9822882a3013c21b8344826b003c92f4027828e0274139963302a202f40d880c12622009c04f81352e3628fc1728657061a4aa40c34151809e013409ac0292c0a13944d1413380620a3c069800f002a497c3aa82e9072663ec1d29258816b3534147805d000600846bd8031028e118c3978a11009e600462c8d670bea02d46b380251aea118c3978b6515d259ec09e8ea52c22631c42780850df617643ff89ab06b60f5c17e82af05e60d0204ac09f095901760c2823b0042063410b80310006) (ReplayFast.packedGroup 6 0x502201dc12301fe138c35981df109e1bf42ef88991dc21b44018c1f91769009e09180ff17aa07e432d8baf0d0a58a4bf9402184c2007e1948100803b0074061801f066e005200fc027003a007c01080110552000a010c9671731007e01380110652007c01080c3001e1a3c0018f1511960aa4b69800707920754a5e8a430e96047c09585d700be573c22b402783f2007e00e81dd0186007c01384070852066c1e4804f027e027c060877125124d0c42884b70a0e1bdcbf688ad04fa05ec1fd4027803e030c0eb8027069231e411f8b990582177c027813f28d60304a588d110ee21bcc3918df3007620d411f813f01f6112c1f183d9081a4b0c6ee40278e5e10c401381c7165a051cc004027801e58444dd85df18e221441028c732512013c34780df1ff20c6c6378027026602b2013c73b0081007e061801f080e0f242358477081e02341cd401f803e1cbc2578027038e600459640278e5e1194235847700626004013403183c2009608d8060803f1194007834918f208fc5cc85df027e52c43918df3319634ec1518002803b030c19480d3003a077400f81d7004a00c4061801f03ae012cb08814309661bec2eb85df18e2212c4288205106a4a24027808b1ff204dc17e8c6f01320f5c162835b114631d2025c0c3003e075c19480d3069208fc027813f01821dcc3ff834506860ba417e8a46807702346f24031803e009400784650212042c018834918f208fca0380bf009e1b543b987711be61ffc9a186ef068607b417e8179041500c623584772eca177c013cc7f011a31d2012c1c7165a62fc5cc401f801e101c214819b013e013c0a380c12512214428684b30e76119437686b9081e11ac1e4401d8186007420381f900223c54baa401d8042007c00e81f901863c54008401f86520084061801f03de034c0e897ce804307e40088149028a08fa00fc1f903de07cc0f881d70186004401b8731059e5d543a588871a761f743f0823f0bb20a8414e87ff0f4e1ddc02783450366008c1cb9436803b075c061801d03f2009200ec731059e5d5448687dd047e37443d3804f19da3e9a009c12317ce030a008c0b50026000c03180b5000600441d982af08dd00460188357003a0044035805b028e02d42618013082e12dc00f884d0efa003c0268021026a2d9a010c5ab131e631a00fc05b016a000c00f91490145007e01880b500260044035805b003a051c2618417096e21449448881002a013c025861108dd004600880210026016c00e8147016a130c007803112c212dc4258851106a4a24013803b1a86007c014403b802a0ba40278023262201fc6b481a10179009e6a3842d14223582008c0210026007405a801100b6009401883bf12c2000c031803b07b2610403382af004d018e6bb82af16bd00ee0a384c3096e21444409289109620d401d80a32e962d5a01dc04f0046030408a809a804f2d5c2188b5c8043004c02d801d028e02d4010800f05ea35c4031842d27da212c4288813251200ec0138d6080c7008405a80131ae20bd402d801d028e02d4261800f006212dc425885110264a2403183b328fa00ec62d8d690bea03846798ea280c7016c00e8147016a130c25b88512512212c41a800f0062027406384812a0a01fc2378063287d031e0a384b710a24a244258813007604cc5ad40bda87e2d6a04ec15b02a20c4c1b88ea281374fe422584490a320eca009c01d00b602d4018801300d63cf4001809d055e021c1d98f7b0136316a04ec14709863cf425b846f28fa2c7c04dd59b02bd01360a384c31e7a12dc4289289009200ac06080bd013e01fc37481528027122401287d100b6007405a84c30022003c026846f16ce2d742188b570cda2d6c009809b06b6507c409887b0daa608a04dc489285a057a026c0250fa2007405a801100b600c4026800f0cda5314033809b08620a9c68f409b854e3462033cd6f08620332026c4890fa2051c261800f009a0ecc6b78d6908620284051801300ce0d6c470942d00fe349c14a82bd01f210441f740678766507c40e877902165412026c4890fa2051ca71884b10a2204c944804d054e0fac240844d08624c44a1696b7005201241ad837305ea0f1c1d38352809b538c428928908ee12243e8814728fa007c6af8c550862350c17a8003054a34743628427285a5adca638bc306e625cc94a83a7232d007e007950508a201fc031401d803a055405a8106803b073c02d80b502de00841d1950d1096204c35484c313560d6c10b98e507b2214c008802502a209042ee801d3082063a00ec40908160f2c08c8364802302d400e801100ce35da008c011076604cc237401187fa016c2618021003200744b084b510a24a244258813001e00c4008950512fa0d7403f835b009a01aa008c01f01360ff402d84c30042006400e8961096a21444409289109620d442787ff0062027401197930aae013c1a28397115e00443f3956f287d027602d84c30042006400e8961096a2144944803107fa027400780c70fe61f9c00a92550b5663ca063c309113614b4359401fa44e0774018805b004200641fe808b098600744b084b51096204c7a7809b106a003c00f8b5b287e5d2c1ad83d93136494424b804d03b65df46e497bc803f026c354805b003a258401080190986003c01883d306b626ac9289255092e16ac1d4801e8137))) (q (ReplayFast.packedGroup 6 0x3d8c0278b490286048c39785df029a0b04061802d03fa0eb415a85650cb60ae402d884b268610741b1828b0d520594afb8103036a07aca50809904a21c5c1b682d507420032016c05f0246177c194809f005a11dca7182a713f63dec4e8884b0b4e0214017805726861d74b2e81ea805b048c4c6809f02861cbc2ef832905822f64016865b03023094030884b10a24d0c1b19289110207ac4ca951d018254e42a680a680c3048c4c68c1327da1e1c232899f183e26c4a418c1905fa032202fc1430246177c194805f013e22b43dc87bd26861f24429877710f66054a71951d0182274c341867912a6253c5ec8081010a092406c80d680bf048c39785df058207f41d682b50cb6016c4259343083a0d8c0f4828b0d5206d4afb816480ab09f40154025a6be00945898003001e0a8c0338be0804b5fb413e935f01121414061804f0246177c160805505660ad40a180250cb61cec091800f26da212c1b186a72c4a1dd2012c46508d6009202dd36d02450156bf6827d04c24d7c044850501861b24091804f013e270402d805505b60b7c16e88ef28ca263449e893b093e250c23582fb2cf5016e091815902ba24a40f697312eb101560a6873b2fda09f472f8261009e048c2ef800f0652023402d84651ef64fb44fd88a100aa0e44425898d106a2c1464c8b1080b7048c36489c1028e0224061873b00c21bbc35b86b50c62194401984130442399418a82fd0622519460a4055813e177c9f6960513a2212c27f934300a70654454404f809e014a01ec00f080600f2027c1dd1692013c02a81331659013e02a805b009e041463f8ccf18f1016e02a8205011209ea027c05503ba016cbf68283165a0154214872f00e6013a02dc05503ba2d2463f4055809e016c02a855500be070c394806b00e62cba035c05500b6155402f800f009e001c00a812f029e09e40418d0f318d017e33a804f0026003c0ee806b0439015602f8b2900b615540278055009207746678b2f0b5617f4982887f163a226432d826d1ed6000a02fc1dd26be0774007800300be0a8c6268067b1961004ae9405b83ba016c9af841a80b7013c0c88415010e1cac23a850080ab039c02780550322106c39586110829015607385550e52016c027800f03ba019c1298b2900aa3fe463d87730eee5fb444c88850006098430086fd05461a1c1648c4c80cf0774027806700d70a240a187ad08ea1bf42ee936d0486214444085fd0b5609ecbf682612c6608a42e1820680cf013c0ee814712ca04f459281c3165e5fb4130963306462c9a02dc04f0cea004c014821d18be04f45904059875e0d3a028d1010005013e02d81dd00b2142c0098003009e0144078947680c764ec200832480a32c8415182af18960144066405f98f60abc594404f80b6142c26c804f03b9016e0ee802b00b62d2401993a7000613645e5405b83ba053402d805f2a764dd4414405f80a6077408080cb00bb04b47d7405b83ba00ae06e814d260a0be4015814d1d4200e403b874d08e501660ee8b4900b2004c62e405980a609dc0be813f01ce31ac63783c50aaa0174b198c6701be016463297b501960f140298c6f0aaa07740a680e718d609dc0be813f189209b4b198c67278a037c0c9805918ca0c3ca49820f0166131410880790e2d016613b83c501423ae499b846b05fa1da4634405383ba014c9af8bae80a7077457f800300a60abc5da4053820a2bfc091872f057602345d680fb08d659ec426877d00262e9c029810d1751014e003800f231d012e9d3803300fa000a021c0f70a2e129c0198053059a0d1c51e8fb51c6e010c780886501b5010e0298517094e010c268817f09b200cc025814d2646461411293a701b5014e029813b04c20b341a382e90a8a077400894c1002a048c03d81bd1832581c0fe405396921364027d3a70276000c026c4db128d012e08e81dc80774bec5e18405008a00c607b8012804f07e44144023aa362f0cad5845a8043100c06d401f80a628d2009c01330fa0ca402c401d802202dc0014013803a007c008801304ea527400e801f00320774009801104ea56743ee87a701fe3254010821b121a23d4127886b02f206c419c801480430704008801904ea56743f087770fba1e9c07f800f009e008c9ce81b28027007c0088019003a03fc0918013004209c40014021815607ea009c01f002200740098003016e0082009c6310652007c0088019003a034c4fb86310652048c07f800f01a6567424c80132d8a001c46f85c70dde30349be83f131f500860918003009613ea00fc32901a6007401d850501fe007c13e803100060b4c00780210c6208cc2e386ef2e2a0fd4460937d2d8a466a010c329003a00ec282801f04fa00c40018021001e0134589802705465b145f0812126fa574c1f998ca809b048c07f8437093260341ee82b280633d8c21b80308097126431a83dd163100ee194803b008303c4080403b8006008400e80ff001e00ec21b872b00820abc15181430932012c4278fc680971e9c44c868b0c6208f40d9804f0332574c14d404183f2010420a80950399010624c8111028e0a242ef808f2fbe117c0e48179322a060a01dc329003a03fc010800301a6257c007821b038a07e439482af0546094c0b982932ba6124431882090cb61f1c44b4031824603fc01d83ad317e6034a8180310d9e) (q (ReplayFast.packedGroup 6 0x5b54273834d16aa361c2aa886b2c0e2e1a006c011003252f425e96d300b60912004c12d001200341ff911b06a900361fa847b0a7e0052004c12d001a007c004800d801a0a045a1400d83ba00341428189063211ea006c215001a007e13f8b42801b0854004d4b3000601249828cfd06aa0fe429f840300163f0c5bd86ef1eae0bac8af84c116a62d3c2aa8433001200341d840178016441c36891088017003c001800b002e059c00f80332165007e001800b002e059c00f80db00a200e4201812700a5007e001800b002e019c02280508017000c01180650042007c201823102ce11ec0f1816b002e002c148802f03f22d2413e8028805f08c400f816703c605ac00b800b00220774374829d05521d6c0e0864d05e2017c7f5402380060194001800b004211ec02c8fa90522059c325801703c606d401781f905a62d2413e8001004641a498e402f82ce078c00881dd03821282010c385002e059c01080db0066015c01740218006019402b96750041016e394820c80af0bd4010c021070a005c0b380db0066100c017c01700060144034805280430084141808900ae2752010c021005e074c1c28017002603bc03082d303f2005c06980610006016c00f81690016059c13e806b21b603340c9806280d7002c0b386c91cbe2374926970d1fa5018600189d527820952017c0f50006004c01780131eed00860308385002e059c001802101b60144029803300d300e4a988067008b069c022402180c20082033c00b035206ac7f840658276007a030c05700c20224066816703c6142c0fc81c12a69018602c800300ae059c0f180d30c9601840fc81c104a901861c2800b1f520774169800301a6007c0da8017001609f40118231005300a402f819f1fd5017e00b8297035644a2014c1dd1faa436c0c940238052013c2ef82c1002e002c115975b018605c45e888a90e521e5c32d87bf0ec60eac3538eed00460bb41188fe280b7100c00f40598806007c001405782ce005c00580030062015c09d9059046a0ce45bd405780160a4202ac385003622dc6d9821280a708c400b823722f9014600582371fe1011611891828043059c00b80208073005c7c591c48047005c118911e803f446400bc0170806007c00b80230f3e000c0b3803d07fe00ac01d831e8047005c2018039003f005c2018017003e010c0ee8057018a11ea00fc0170806007c00b804302ce01443cf800f07f21a8401e83ff0176004c0fc81e300460112028c01f0073000c00b8043009200e4005869280930b4c125806503ea230201cc3ff296600f4169804300a6030c13e803b0b69007e00b84030006005c021800b02ce007c00d81dd0eb600f43498d86803f000c0b3807c802f000c00f803300a2002c0b3803900aa034c26c804903de04c429b89b7179657dc00b847312822024049849700d20c7a024c01f0072015426c80d3000601440b38049049a089c7d3827d08e628ac003804680ab007c0288b4900b20154025801e80b3022400f8b4900060144024824d1f4e011c51540498016059c11e80fc8073000c00f803301ea004c02481310071012600f80f50066034c009816700920934239847b070a08ba02ac6052bce0f341ea84f6803f000c00f8051001607e40088055269e133c04482a905560d547fe8b7480ab007c02881f900aa000c0b480110036002c0b38fd3249a1a4c15586231c12078c46e847b0b120e14179405580a207e400f80550a2a0a1202ac05103f2059c00f801b04960a0400980550c4638240f180071b0d015600181670036192c02a401f80a2002c0b381f90022000c007805724fe587c0e0959b03c6100400393750afe0b0c14c8985065a4dfc0498071016e01a4131801e80af000c008800b02ce1a8405b8ff100ae08f40874057a6ea0914a5e8d8680a3002c0ee8051020a1364982822680a301440ee806505a6000c00d81670c96014c009805504fa49fa02ac23d00161a4cadb9005052e450a029d8c301a901460ee805116921364015822680a3059c005810109f20002024c00302ce003c0488051001608dc11e8ff12276302c14b4039ab6e28ba01ac0b104bd002e078803500920d2c001800b0072002c07a4039804a02dc0fc8010806b00d41748003009203c411b8124806b03c401a8827070a00e4020c0f10202074c75081dd09a628aa01ac0f1001600d4080807500263e2201ac03501e225e40208d86806f04ac01b402fa6be001c017403980160124009975b060642a4015842e806b03c401a400b80160d5c07880cb007200d600783e701da00d4199403981960f9c0788039028100d61f3847f0066034c27484531cc201b2005c0530092002c078834a802b01641d49030801703c408081d9006a36dc029816703ba086438987050be617d400580d3002613ac6db807f2c8e00a40698011009203cc6c984552f79002e00a80f10015005600a82e9011204e44ea4053846e000a005c47f008600cc00580da805f048c600822b019a1a74584402d83f2013a012c00103b9003623b81430c6a0a9c238842304ce088a000d35f0652013c09185df004a3d8c3978055001a0acc58c88ef11d62c0c0a3856502fa2d240618001160a097441081291472469a000c65b028e177c2b2809f0e5e0b04355841d000210e421d87710f761534a8e8053018100369af802500aa) (ReplayFast.packedGroup 5 0x1000a002400380030202034c00882a902964722003c007000a1482004c0050002000c0048013002e5fb401590a904e61e02004c089169200441378d86800f001c5a48009000e000c0008089225d0026004800701ee002a004c001001e001c5a480eb011201040114007802600040028007085e0032003c00500020402002c0f1003600149d3801b000a0004069828102c6000c01984ef0086022449f8227046a416419c912e8003001c0258000800f001c5a48001274e000c000800709b204ec02640078002001c004801503a603ac09d81f70042011c00f4015800204ec00381f701d64e9c72b80228013000400385710ad64e9c72b821509aa11ec251809307aa0e0407780090879001e00080eb000603bc14293a701d20094004801904c2001c00a40199cae000400180ef050a4e9c07580e9004a002409d826103c609348fb85c700290026075801d1d4500060658009004e0064016805d0001009e0048019029a4dd498280268013395c0044019803203dc1cc40199cae006200ac015009d00060f28000804b132c02740238dd2013a010cfa7009d007e515804e8017002c6e5401d8312013a00cc01d00160014068835900160014432803d080601bc4654017816e0042006c00b21750016078800500320a0c0094005803207e40278005000609f400b8089001221940ed82d305a203a49f2880b09da1bbc2e397152ba613741fa842b019e12544f2800d1b9a025a00bc019050600140e880190006002416881db10ca09f40bb801f002e02e440584df09c2089c01180e904c212241db830507063a8c071802080473efc6ff4017a7ca055c05c4005803e002400c8283002e001400583f507fe001c24a812126fa432430e90ee800b002437784030152002c002847b00aa0e3c0be401780320a0c13e801f0012000c13080b9004600941fa84010a7e005c1928508804b002c6ff82af22be052c47b9102804702e4010c6d9055e18d40dd8b6f16d6051c732401fa05a006600c8865052200240ed88651016137c0ee803513aa4f941c388df084a3d2498e40198016006401896628033002400189d504aa077400384a8801303c4004400d82fa0a8c01f83b502ea1edc6774009af0204b400694b305a209f407481f9004a00243ba89b90d6e15bc00381e28013002400183791fa200ec193400d8012000c00c93e5001a59cc222401983ba0044004800305560aa400680af011203dcc01886b09ce0d343748355014a2e1c03f80e4801b07741308015199e1bbca5689b50c6247dc00680372c3d005600882ab0552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39686 : (runProg 6 (evenMask 217) (s39686,get4 s39686 0) p39686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z6843 u108 108),(R u1 Z3 1)⟩,⟨(R u88 Z1218 88),Z4577,(R (R Z7752 u40 40) u104 104),(R u88 Z1218 88)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5273 u84 84),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z5970,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3829,(R (R Z7021 u40 40) u104 104),Z249⟩,⟨(R u76 Z1430 76),(R Z4780 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2373 u42 42),(R Z5510 u90 90),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3087,(R Z6216 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),(R Z4146 u78 78),(R Z7286 u108 108),(R u79 Z659 79)⟩,⟨Z1782,(R (R (R Z5059 u78 78) u84 84) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2543 49),Z5615,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),Z6492,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z934,(R Z4402 u90 90),(R Z7573 u108 108),Z934⟩,⟨Z1922,(R Z5163 u78 78),Z1922,Z1922⟩,⟨Z2700,Z5751,Z2700,Z2700⟩,⟨Z3458,Z6663,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z6870,(R u1 Z38 1)⟩,⟨Z1274,Z4636,Z7774,Z1274⟩,⟨Z2215,(R Z5303 u84 84),Z2215,Z2215⟩,⟨(R u113 Z2946 113),Z6014,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,Z7187,(R u15 Z309 15)⟩,⟨(R u30 Z1504 30),(R Z4815 u90 90),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5534 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3121 u108 108),Z6272,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4184 u78 78),Z7324,(R u79 Z743 79)⟩,⟨Z1813,(R Z5092 u78 78),Z1813,Z1813⟩,⟨(R u113 Z2576 113),Z5659,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3265 63),Z6566,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z978,Z4456,Z7643,Z978⟩,⟨Z1955,(R Z5192 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2745 113),Z5780,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3505,Z6712,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z6916,(R u65 Z128 65)⟩,⟨Z1343,Z4718,(R (R Z7802 u40 40) u104 104),Z1343⟩,⟨Z2300,(R Z5427 u90 90),Z2300,Z2300⟩,⟨(R Z2990 u42 42),Z6070,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3982 u84 84),Z7234,(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4844,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),(R Z5554 u90 90),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3164 127),Z6344,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4234 u84 84),Z7360,(R u15 Z761 15)⟩,⟨(R Z1841 u40 40),(R (R Z5112 u78 78) u90 90),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2636 113),Z5708,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u86 Z1051 86),Z4510,Z7666,(R u86 Z1051 86)⟩,⟨Z1989,(R (R Z5227 u84 84) u90 90),Z1989,Z1989⟩,⟨(R u86 Z2789 86),Z5809,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3553,Z6761,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R (R Z6994 u40 40) u104 104),Z194⟩,⟨Z1394,(R Z4762 u78 78),(R (R Z7831 u40 40) u104 104),Z1394⟩,⟨Z2345,Z5470,Z2345,Z2345⟩,⟨(R u127 Z3045 127),Z6184,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4034,(R Z7260 u108 108),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4865,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z5580 u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,Z6444,Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4356,Z7395,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R Z5144 u78 78),Z1886,Z1886⟩,⟨Z2671,Z5727,Z2671,Z2671⟩,⟨Z3353,(R (R Z6639 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u86 Z1121 86),Z4539,Z7687,(R u86 Z1121 86)⟩,⟨(R Z2104 u42 42),(R Z5254 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z2821 63),Z5861,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3618,Z6806,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R Z6851 u108 108),(R u1 Z7 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4585,Z7758,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2191,(R Z5277 u84 84),Z2191,Z2191⟩,⟨(R u88 Z2892 88),Z5984,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z270 u22 22),Z3842,Z7031,(R Z270 u22 22)⟩,⟨(R u30 Z1452 30),(R Z4799 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u106 Z2379 106),(R Z5517 u90 90),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3094,Z6226,Z3094,Z3094⟩⟩,⟨⟨(R u30 Z687 30),(R Z4154 u78 78),Z7291,(R u30 Z687 30)⟩,⟨Z1788,(R (R Z5063 u78 78) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2547 49),Z5622,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),(R (R Z6541 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z960,(R Z4410 u90 90),(R Z7592 u108 108),Z960⟩,⟨Z1930,(R Z5178 u78 78),Z1930,Z1930⟩,⟨(R u49 Z2707 49),Z5757,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z6672,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R Z6877 u108 108),(R u1 Z45 1)⟩,⟨(R (R Z1286 u73 73) u90 90),Z4680,(R (R Z7778 u40 40) u104 104),(R (R Z1286 u73 73) u90 90)⟩,⟨(R Z2237 u108 108),(R Z5308 u84 84),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2955 113),Z6022,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,Z7215,(R u79 Z334 79)⟩,⟨(R u30 Z1512 30),(R Z4821 u90 90),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3127 63),Z6292,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4201 u84 84),Z7329,(R u79 Z747 79)⟩,⟨Z1818,(R Z5098 u78 78),Z1818,Z1818⟩,⟨(R u49 Z2597 49),Z5663,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3269 63),(R (R Z6574 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z985,Z4470,Z7648,Z985⟩,⟨Z1959,(R Z5213 u84 84),Z1959,Z1959⟩,⟨Z2764,Z5784,Z2764,Z2764⟩,⟨Z3512,Z6721,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z6924,Z141⟩,⟨Z1366,Z4728,(R (R (R Z7818 u40 40) u104 104) u108 108),Z1366⟩,⟨Z2317,Z5434,Z2317,Z2317⟩,⟨(R u106 Z2997 106),Z6080,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4000,Z7248,(R u88 Z391 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4849,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z5558 u90 90),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3177,Z6404,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z768 15),(R Z4242 u84 84),Z7373,(R u15 Z768 15)⟩,⟨Z1848,(R Z5127 u78 78),Z1848,Z1848⟩,⟨Z2654,Z5713,Z2654,Z2654⟩,⟨Z3316,Z6616,Z3316,Z3316⟩⟩,⟨⟨(R u86 Z1058 86),Z4517,(R (R Z7670 u40 40) u104 104),(R u86 Z1058 86)⟩,⟨(R Z2001 u40 40),(R (R Z5232 u84 84) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u86 Z2794 86),Z5813,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3575,Z6766,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3797,Z7001,(R u1 Z213 1)⟩,⟨Z1399,(R Z4766 u78 78),(R Z7844 u108 108),Z1399⟩,⟨Z2351,Z5476,Z2351,Z2351⟩,⟨(R u127 Z3056 127),Z6196,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4048,(R Z7267 u108 108),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1712,Z4872,Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R Z5584 u90 90),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3225 u94 94),Z6464,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z878,(R Z4374 u90 90),Z7431,Z878⟩,⟨Z1896,(R Z5148 u78 78),Z1896,Z1896⟩,⟨Z2679,Z5731,Z2679,Z2679⟩,⟨Z3373,(R (R Z6643 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z1151 u24 24),Z4548,(R Z7736 u108 108),(R Z1151 u24 24)⟩,⟨(R u106 Z2110 106),(R Z5258 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z2840 127),Z5866,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,Z6814,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z6859,(R u1 Z18 1)⟩,⟨Z1239,Z4600,(R Z7762 u108 108),Z1239⟩,⟨Z2198,(R Z5283 u84 84),Z2198,Z2198⟩,⟨(R Z2906 u104 104),Z5996,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u86 Z276 86),Z3848,Z7176,(R u86 Z276 86)⟩,⟨Z1492,Z4805,Z1492,Z1492⟩,⟨(R u106 Z2386 106),(R Z5522 u90 90),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3099,Z6236,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z728 15),(R Z4160 u78 78),Z7299,(R u15 Z728 15)⟩,⟨Z1797,(R (R Z5068 u78 78) u84 84),Z1797,Z1797⟩,⟨(R u49 Z2551 49),Z5648,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3256 127),Z6545,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4418 u90 90),(R (R Z7614 u40 40) u104 104),(R Z964 u84 84)⟩,⟨Z1934,(R Z5183 u78 78),Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z5765,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,(R Z6684 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,Z6901,(R u1 Z92 1)⟩,⟨(R u30 Z1293 30),Z4692,Z7786,(R u30 Z1293 30)⟩,⟨Z2247,(R Z5312 u84 84),Z2247,Z2247⟩,⟨Z2965,Z6040,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z3883,Z7224,(R u79 Z343 79)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z4825 u90 90),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R Z2475 u40 40),(R Z5545 u90 90),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3140 63),Z6316,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4211 u84 84),(R (R Z7336 u40 40) u104 104),(R u79 Z751 79)⟩,⟨Z1826,(R (R Z5102 u78 78) u90 90),Z1826,Z1826⟩,⟨(R u113 Z2621 113),Z5676,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),(R Z6584 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z995 u24 24),Z4480,(R (R Z7653 u40 40) u104 104),(R Z995 u24 24)⟩,⟨Z1969,(R Z5219 u84 84),Z1969,Z1969⟩,⟨(R Z2776 u22 22),Z5790,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3521,Z6749,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,(R (R Z6939 u40 40) u104 104),(R Z162 u12 12)⟩,⟨Z1376,(R (R Z4751 u78 78) u84 84),(R (R (R Z7823 u40 40) u104 104) u108 108),Z1376⟩,⟨Z2329,Z5454,Z2329,Z2329⟩,⟨(R u106 Z3008 106),Z6092,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4007,(R Z7252 u108 108),(R u1 Z426 1)⟩,⟨(R u88 Z1649 88),Z4854,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2516 49),(R Z5565 u90 90),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u30 Z3195 30),Z6416,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4250 u84 84),(R (R Z7379 u40 40) u104 104),(R u79 Z793 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5135 u78 78),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2663,Z5717,Z2663,Z2663⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4522,(R Z7679 u108 108),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5237 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2798 86),Z5833,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3582,Z6775,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R (R Z7009 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1407,(R Z4771 u84 84),Z7850,Z1407⟩,⟨Z2358,Z5486,Z2358,Z2358⟩,⟨(R u127 Z3063 127),Z6204,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4130 u78 78),(R (R Z7274 u40 40) u104 104),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1736 u42 42),Z4896,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2535 113),Z5595,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3229 u94 94),(R Z6474 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4380 u90 90),(R (R Z7461 u40 40) u104 104),(R Z887 u22 22)⟩,⟨Z1901,(R Z5154 u78 78),Z1901,Z1901⟩,⟨Z2687,Z5743,Z2687,Z2687⟩,⟨Z3392,(R (R Z6648 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u88 Z1158 88),Z4552,Z7742,(R u88 Z1158 88)⟩,⟨(R u106 Z2167 106),(R Z5263 u84 84),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z2849 127),Z5870,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R (R Z6822 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z6866 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1256,Z4612,Z7767,Z1256⟩,⟨Z2210,(R Z5291 u84 84),Z2210,Z2210⟩,⟨(R u49 Z2921 49),(R (R Z6004 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z3860,(R Z7183 u108 108),Z300⟩,⟨(R Z1497 u94 94),Z4810,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,(R Z5530 u90 90),Z2401,Z2401⟩,⟨Z3115,Z6260,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z738 15),(R Z4176 u78 78),Z7305,(R u15 Z738 15)⟩,⟨Z1801,(R (R Z5072 u78 78) u84 84),Z1801,Z1801⟩,⟨(R u113 Z2571 113),Z5653,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3261 127),(R Z6552 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z969,Z4428,(R Z7623 u108 108),Z969⟩,⟨Z1944,(R Z5188 u78 78),Z1944,Z1944⟩,⟨(R u113 Z2738 113),Z5775,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,Z6700,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R (R Z6910 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u30 Z1301 30),Z4710,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u30 Z1301 30)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5421 u90 90),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z2986 u42 42),Z6064,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3907 u84 84),Z7230,(R Z374 u24 24)⟩,⟨(R u30 (R Z1526 u22 22) 30),Z4834,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R Z2479 u40 40),(R Z5549 u90 90),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3153 127),Z6328,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4216 u84 84),Z7341,(R u79 Z755 79)⟩,⟨Z1833,(R (R Z5106 u78 78) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2632 113),Z5695,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3293 127),Z6596,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z1045 u22 22),Z4494,(R (R Z7660 u40 40) u104 104),(R Z1045 u22 22)⟩,⟨(R Z1974 u104 104),(R (R Z5223 u84 84) u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,Z5803,Z2781,Z2781⟩,⟨Z3539,Z6755,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3765,(R Z6977 u108 108),(R u76 Z172 76)⟩,⟨Z1389,(R Z4756 u78 78),(R (R Z7827 u40 40) u104 104),Z1389⟩,⟨Z2341,Z5462,Z2341,Z2341⟩,⟨(R u63 Z3024 63),Z6172,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4018,Z7256,(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4858,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2520 49),(R Z5576 u90 90),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3208,Z6428,Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4322,(R Z7389 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5139 u78 78),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2667,Z5722,Z2667,Z2667⟩,⟨Z3327,(R (R (R Z6634 u40 40) u104 104) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u86 Z1112 86),Z4534,Z7683,(R u86 Z1112 86)⟩,⟨Z2083,(R Z5246 u84 84),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z5855,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,Z6781,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,(R (R (R Z7017 u40 40) u104 104) u108 108),(R u65 Z238 65)⟩,⟨(R Z1418 u12 12),(R Z4775 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2368,Z5504,Z2368,Z2368⟩,⟨Z3079,Z6210,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z621 15),(R Z4138 u78 78),(R Z7278 u108 108),(R u15 Z621 15)⟩,⟨(R u106 Z1755 106),Z4901,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2539 113),Z5600,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3237 63),Z6483,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z917,(R Z4388 u90 90),(R (R Z7473 u40 40) u104 104),Z917⟩,⟨Z1912,(R Z5159 u78 78),Z1912,Z1912⟩,⟨(R Z2696 u84 84),Z5747,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3399,(R Z6655 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z4568,(R (R Z7748 u40 40) u104 104),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5267 u84 84),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2859,Z5956,Z2859,Z2859⟩,⟨Z3647,Z6827,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z6846,(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4579,(R (R Z7753 u40 40) u104 104),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5274 u84 84),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z5978,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z251,Z3830,Z7025,Z251⟩,⟨(R u76 Z1439 76),(R Z4781 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 Z2375 106),(R Z5511 u90 90),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3091,Z6218,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z660 79),(R Z4148 u78 78),Z7287,(R u79 Z660 79)⟩,⟨Z1783,(R (R Z5060 u78 78) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2544 49),Z5616,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),Z6534,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z940,(R Z4404 u90 90),Z7575,Z940⟩,⟨Z1923,(R Z5164 u78 78),Z1923,Z1923⟩,⟨(R u49 Z2701 49),Z5752,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,Z6667,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z6874 u108 108),(R u1 Z39 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4644,Z7775,(R (R Z1282 u73 73) u90 90)⟩,⟨Z2229,(R Z5304 u84 84),Z2229,Z2229⟩,⟨(R u113 Z2947 113),Z6016,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,Z7190,(R u15 Z320 15)⟩,⟨(R u30 Z1506 30),(R Z4816 u90 90),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3122 u108 108),(R Z6276 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4186 u78 78),(R (R Z7325 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1814,(R Z5093 u78 78),Z1814,Z1814⟩,⟨(R u113 Z2577 113),Z5660,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3266 63),Z6568,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z979,Z4458,Z7644,Z979⟩,⟨Z1956,(R (R Z5208 u84 84) u90 90),Z1956,Z1956⟩,⟨Z2750,Z5781,Z2750,Z2750⟩,⟨Z3506,Z6714,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,Z6917,(R u65 Z129 65)⟩,⟨Z1350,Z4720,Z7806,Z1350⟩,⟨Z2303,(R Z5428 u90 90),Z2303,Z2303⟩,⟨(R Z2991 u42 42),(R (R Z6074 u40 40) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3994 u90 90),Z7235,(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4845,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5555 u90 90),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3165 127),Z6346,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4235 u84 84),Z7361,(R u15 Z762 15)⟩,⟨(R Z1843 u40 40),(R (R Z5113 u78 78) u90 90),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2645,Z5709,Z2645,Z2645⟩,⟨(R u127 Z3298 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u86 Z1052 86),Z4513,(R (R Z7667 u40 40) u104 104),(R u86 Z1052 86)⟩,⟨Z1990,(R (R Z5229 u84 84) u90 90),Z1990,Z1990⟩,⟨Z2790,Z5810,Z2790,Z2790⟩,⟨Z3557,Z6762,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3793,Z6995,(R u1 Z199 1)⟩,⟨Z1395,(R Z4763 u78 78),(R (R Z7832 u40 40) u104 104),Z1395⟩,⟨Z2347,Z5472,Z2347,Z2347⟩,⟨(R u127 Z3049 127),Z6186,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4036,Z7264,(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4866,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z5581 u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,Z6448,Z3217,Z3217⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4364,Z7396,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,(R Z5145 u78 78),Z1892,Z1892⟩,⟨Z2672,Z5728,Z2672,Z2672⟩,⟨Z3357,(R (R Z6640 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R u86 Z1127 86) u94 94),Z4540,Z7733,(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2105 u42 42),(R Z5255 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z2826 63),Z5862,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,Z6808,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z6854,(R u1 Z8 1)⟩,⟨Z1235,Z4587,(R Z7759 u108 108),Z1235⟩,⟨Z2192,(R Z5279 u84 84),Z2192,Z2192⟩,⟨(R u88 Z2898 88),Z5990,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z271 u22 22),Z3843,Z7034,(R Z271 u22 22)⟩,⟨(R u30 Z1456 30),Z4802,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u106 Z2380 106),(R Z5518 u90 90),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3095,Z6228,Z3095,Z3095⟩⟩,⟨⟨(R u30 Z691 30),(R Z4155 u78 78),Z7292,(R u30 Z691 30)⟩,⟨Z1789,(R (R Z5064 u78 78) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2548 49),Z5623,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3253 127),(R (R Z6542 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z961,(R Z4412 u90 90),(R (R Z7598 u40 40) u104 104),Z961⟩,⟨Z1931,(R Z5179 u78 78),Z1931,Z1931⟩,⟨(R u49 Z2713 49),Z5758,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3465,(R Z6676 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z6878,Z88⟩,⟨(R u30 Z1289 30),Z4684,(R (R Z7779 u40 40) u104 104),(R u30 Z1289 30)⟩,⟨(R Z2238 u108 108),(R Z5309 u84 84),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2956 113),Z6026,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R (R Z7220 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u30 Z1513 30),(R Z4822 u90 90),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2454,(R Z5540 u90 90),Z2454,Z2454⟩,⟨(R u63 Z3128 63),Z6300,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4206 u84 84),Z7330,(R u79 Z748 79)⟩,⟨Z1820,(R Z5099 u78 78),Z1820,Z1820⟩,⟨(R u49 Z2598 49),Z5669,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3270 63),(R (R Z6575 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z986,Z4472,Z7649,Z986⟩,⟨Z1960,(R Z5214 u84 84),Z1960,Z1960⟩,⟨Z2767,Z5785,Z2767,Z2767⟩,⟨Z3514,(R (R Z6724 u40 40) u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z147,Z3758,(R (R Z6925 u40 40) u104 104),Z147⟩,⟨Z1369,Z4730,(R (R Z7819 u40 40) u104 104),Z1369⟩,⟨Z2318,Z5444,Z2318,Z2318⟩,⟨Z3002,(R Z6081 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u88 Z393 88),Z4002,Z7249,(R u88 Z393 88)⟩,⟨Z1606,Z4850,Z1606,Z1606⟩,⟨(R u49 Z2512 49),(R Z5560 u90 90),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u30 Z3184 30),Z6410,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4245 u84 84),Z7375,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1854,(R Z5128 u78 78),Z1854,Z1854⟩,⟨Z2656,Z5714,Z2656,Z2656⟩,⟨Z3317,Z6618,Z3317,Z3317⟩⟩,⟨⟨(R u86 Z1059 86),Z4518,(R (R Z7671 u40 40) u104 104),(R u86 Z1059 86)⟩,⟨(R Z2002 u40 40),(R (R Z5233 u84 84) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u86 Z2795 86),Z5814,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3577,Z6767,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R (R Z7002 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1401,(R Z4767 u78 78),(R Z7845 u108 108),Z1401⟩,⟨Z2352,Z5477,Z2352,Z2352⟩,⟨(R u127 Z3057 127),Z6198,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4121 u78 78) u84 84),Z7268,(R u76 Z599 76)⟩,⟨(R Z1733 u42 42),Z4874,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2532 113),(R Z5585 u90 90),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3226 u94 94),(R (R Z6466 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z879,(R Z4376 u90 90),(R (R Z7446 u40 40) u104 104),Z879⟩,⟨Z1897,(R Z5151 u78 78),Z1897,Z1897⟩,⟨Z2681,Z5740,Z2681,Z2681⟩,⟨Z3375,(R (R Z6644 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z1153 u24 24),Z4549,Z7739,(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),(R Z5259 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z2841 127),Z5867,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3635,Z6815,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R (R Z6863 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1242,Z4604,Z7763,Z1242⟩,⟨Z2199,(R Z5284 u84 84),Z2199,Z2199⟩,⟨Z2912,Z5998,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z283 86),Z3849,Z7178,(R u86 Z283 86)⟩,⟨(R Z1494 u94 94),Z4807,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2388,(R Z5523 u90 90),Z2388,Z2388⟩,⟨Z3106,Z6244,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z731 15),(R Z4168 u78 78),(R (R Z7300 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1798,(R (R Z5069 u78 78) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2568 113),Z5649,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),Z6547,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4420 u90 90),(R (R Z7615 u40 40) u104 104),(R Z965 u84 84)⟩,⟨Z1941,(R Z5184 u78 78),Z1941,Z1941⟩,⟨(R u113 Z2727 113),Z5766,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,(R Z6686 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,Z6907,(R u1 Z104 1)⟩,⟨(R u30 Z1295 30),Z4696,(R Z7788 u108 108),(R u30 Z1295 30)⟩,⟨Z2248,(R Z5418 u90 90),Z2248,Z2248⟩,⟨Z2969,Z6042,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z344 79),Z3884,Z7226,(R u79 Z344 79)⟩,⟨(R u30 (R Z1522 u22 22) 30),Z4827,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R Z2476 u40 40),(R Z5546 u90 90),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3149,Z6320,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z752 79),(R Z4212 u84 84),(R Z7338 u108 108),(R u79 Z752 79)⟩,⟨Z1827,(R (R Z5103 u78 78) u90 90),Z1827,Z1827⟩,⟨(R u113 Z2622 113),Z5677,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),Z6588,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z996 u24 24),Z4482,(R Z7655 u108 108),(R Z996 u24 24)⟩,⟨(R Z1971 u104 104),(R Z5220 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2777 u22 22),Z5792,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3524,Z6751,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3762,Z6959,(R Z163 u12 12)⟩,⟨Z1381,(R Z4753 u78 78),(R (R (R Z7824 u40 40) u104 104) u108 108),Z1381⟩,⟨Z2330,Z5455,Z2330,Z2330⟩,⟨(R Z3013 u90 90),Z6094,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z429 u10 10),Z4008,Z7253,(R Z429 u10 10)⟩,⟨(R u88 Z1650 88),Z4855,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2517 49),(R Z5572 u90 90),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u30 Z3196 30),Z6420,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4251 u84 84),(R (R Z7380 u40 40) u104 104),(R u79 Z794 79)⟩,⟨(R Z1867 u104 104),(R Z5136 u78 78),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2664,Z5719,Z2664,Z2664⟩,⟨Z3324,(R (R Z6630 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4524,(R Z7680 u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5238 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u86 Z2799 86),Z5834,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3585,Z6776,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3814,Z7010,(R u65 Z232 65)⟩,⟨Z1409,(R Z4772 u84 84),Z7852,Z1409⟩,⟨Z2362,Z5497,Z2362,Z2362⟩,⟨Z3068,(R (R Z6206 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z608 76),(R Z4132 u78 78),(R (R Z7275 u40 40) u104 104),(R u76 Z608 76)⟩,⟨(R Z1737 u42 42),Z4898,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2536 113),Z5597,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),(R Z6476 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z888,(R Z4381 u90 90),(R (R (R Z7469 u40 40) u104 104) u108 108),Z888⟩,⟨Z1905,(R Z5155 u78 78),Z1905,Z1905⟩,⟨Z2690,Z5744,Z2690,Z2690⟩,⟨Z3394,(R (R Z6650 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u88 Z1159 88),Z4556,(R Z7743 u108 108),(R u88 Z1159 88)⟩,⟨(R u106 Z2168 106),(R Z5264 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z2850 127),Z5871,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,(R Z6824 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R (R Z6867 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1257,Z4616,Z7768,Z1257⟩,⟨Z2211,(R Z5299 u84 84),Z2211,Z2211⟩,⟨(R u49 Z2932 49),Z6006,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3861,Z7184,(R u15 Z302 15)⟩,⟨Z1499,Z4811,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3118 u108 108),Z6264,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4178 u78 78),Z7306,(R u15 Z739 15)⟩,⟨Z1808,(R (R Z5088 u78 78) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z5654,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3262 127),Z6556,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z972,Z4432,(R Z7624 u108 108),Z972⟩,⟨(R Z1945 u40 40),(R Z5189 u78 78),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2739 113),Z5777,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z6702,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z6911,(R u65 Z118 65)⟩,⟨Z1303,Z4712,(R (R Z7799 u40 40) u104 104),Z1303⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5422 u90 90),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z2987,Z6065,Z2987,Z2987⟩⟩,⟨⟨(R Z375 u40 40),Z3934,(R (R Z7231 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4836,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5550 u90 90),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3154 127),(R Z6332 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4219 u84 84),Z7342,(R u79 Z757 79)⟩,⟨Z1834,(R (R Z5107 u78 78) u90 90),Z1834,Z1834⟩,⟨(R u113 Z2633 113),Z5703,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3294 127),Z6598,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z1046 u22 22),Z4498,(R Z7662 u108 108),(R Z1046 u22 22)⟩,⟨Z1975,(R (R Z5224 u84 84) u90 90),Z1975,Z1975⟩,⟨(R u86 Z2783 86),Z5804,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3540,(R (R Z6757 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3767,Z6979,(R u76 Z176 76)⟩,⟨Z1390,(R Z4757 u78 78),(R (R Z7828 u40 40) u104 104),Z1390⟩,⟨Z2342,Z5463,Z2342,Z2342⟩,⟨(R u63 Z3025 63),Z6174,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4020,Z7257,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4859,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5577 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R Z6432 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4328,Z7392,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5140 u78 78),Z1871,Z1871⟩,⟨Z2668,Z5723,Z2668,Z2668⟩,⟨Z3328,(R (R (R Z6635 u40 40) u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4536,Z7684,(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2095,(R Z5247 u84 84),Z2095,Z2095⟩,⟨(R u63 Z2811 63),Z5856,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R (R Z6786 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3826,(R (R Z7018 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R Z1420 u12 12),(R Z4776 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2369 u42 42),Z5505,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3084,Z6211,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z622 15),(R Z4142 u78 78),Z7282,(R u15 Z622 15)⟩,⟨(R Z1761 u66 66),Z4902,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2540 113),Z5604,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),Z6486,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z922,(R Z4390 u90 90),(R Z7479 u108 108),Z922⟩,⟨Z1918,(R Z5160 u78 78),Z1918,Z1918⟩,⟨(R Z2697 u84 84),Z5748,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3403,(R Z6656 u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z4572,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5268 u84 84),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R Z2881 u24 24),Z5962,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3649,Z6828,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z6847,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4582,(R Z7754 u108 108),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5275 u84 84),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2886,Z5980,Z2886,Z2886⟩⟩,⟨⟨Z258,Z3831,Z7026,Z258⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4782 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2376,(R Z5512 u90 90),Z2376,Z2376⟩,⟨Z3092,Z6220,Z3092,Z3092⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4152 u78 78),Z7289,(R (R Z669 u73 73) u78 78)⟩,⟨Z1786,(R (R Z5061 u78 78) u84 84),Z1786,Z1786⟩,⟨(R u49 Z2545 49),Z5617,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),Z6536,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z941,(R Z4406 u90 90),Z7577,Z941⟩,⟨Z1924,(R Z5170 u78 78),Z1924,Z1924⟩,⟨(R u49 Z2705 49),Z5755,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,Z6668,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z6875 u108 108),(R u1 Z41 1)⟩,⟨(R Z1283 u90 90),Z4676,(R (R Z7776 u40 40) u104 104),(R Z1283 u90 90)⟩,⟨Z2235,(R Z5306 u84 84),Z2235,Z2235⟩,⟨(R u113 Z2952 113),Z6018,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R (R Z7195 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u30 Z1507 30),(R Z4817 u90 90),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5537 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3123 u108 108),Z6280,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4188 u78 78),(R Z7327 u108 108),(R u79 Z745 79)⟩,⟨Z1815,(R Z5094 u78 78),Z1815,Z1815⟩,⟨Z2593,Z5661,Z2593,Z2593⟩,⟨(R u63 Z3267 63),Z6570,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z980,Z4464,(R (R Z7645 u40 40) u104 104),Z980⟩,⟨Z1957,(R Z5211 u84 84),Z1957,Z1957⟩,⟨Z2753,Z5782,Z2753,Z2753⟩,⟨Z3508,Z6715,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,Z6920,(R u65 Z130 65)⟩,⟨Z1363,Z4724,Z7807,Z1363⟩,⟨Z2304,(R Z5429 u90 90),Z2304,Z2304⟩,⟨Z2992,(R (R Z6075 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z382 88),(R Z3996 u90 90),Z7236,(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4846,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z5556 u90 90),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),Z6348,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4238 u84 84),(R (R Z7363 u40 40) u104 104),(R u15 Z766 15)⟩,⟨(R Z1844 u40 40),(R (R Z5114 u78 78) u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2647,Z5711,Z2647,Z2647⟩,⟨(R u127 Z3299 127),Z6608,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u86 Z1053 86),Z4515,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u86 Z1053 86)⟩,⟨(R Z1998 u40 40),(R (R Z5230 u84 84) u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u86 Z2792 86),Z5811,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3559,Z6763,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R Z6996 u108 108),(R u1 Z200 1)⟩,⟨Z1396,(R Z4764 u78 78),(R Z7833 u108 108),Z1396⟩,⟨Z2348,Z5473,Z2348,Z2348⟩,⟨(R u127 Z3050 127),Z6188,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4044,(R (R Z7265 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4867,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5582 u90 90),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,Z6456,Z3220,Z3220⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4366,(R (R Z7427 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R Z5146 u78 78),Z1893,Z1893⟩,⟨Z2673,Z5729,Z2673,Z2673⟩,⟨Z3359,(R (R Z6641 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z1129,Z4542,(R (R Z7734 u40 40) u104 104),Z1129⟩,⟨(R Z2107 u42 42),(R Z5256 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2834 127),Z5864,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,(R (R Z6811 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R (R Z6856 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z1236,Z4588,(R Z7760 u108 108),Z1236⟩,⟨Z2193,(R Z5281 u84 84),Z2193,Z2193⟩,⟨(R u88 Z2900 88),Z5992,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z272 u22 22),Z3845,Z7173,(R Z272 u22 22)⟩,⟨Z1490,Z4803,Z1490,Z1490⟩,⟨Z2382,(R Z5520 u90 90),Z2382,Z2382⟩,⟨Z3096,Z6230,Z3096,Z3096⟩⟩,⟨⟨(R Z693 u10 10),(R Z4156 u78 78),Z7295,(R Z693 u10 10)⟩,⟨Z1791,(R (R Z5065 u78 78) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z5630,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),(R (R Z6543 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z962,(R Z4414 u90 90),Z7604,Z962⟩,⟨Z1932,(R Z5181 u78 78),Z1932,Z1932⟩,⟨(R u49 Z2717 49),Z5759,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,(R Z6678 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,Z6881,(R u1 Z90 1)⟩,⟨Z1290,Z4686,(R (R Z7780 u40 40) u104 104),Z1290⟩,⟨(R Z2240 u108 108),(R Z5310 u84 84),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2958 113),Z6028,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R Z7222 u108 108),(R u79 Z340 79)⟩,⟨(R u30 Z1516 30),(R Z4823 u90 90),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2466,(R Z5541 u90 90),Z2466,Z2466⟩,⟨(R u63 Z3136 63),Z6312,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4209 u84 84),Z7331,(R u79 Z749 79)⟩,⟨Z1821,(R Z5100 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2606 49),Z5670,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3271 63),(R (R Z6576 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z990,Z4474,Z7650,Z990⟩,⟨Z1967,(R Z5217 u84 84),Z1967,Z1967⟩,⟨Z2774,Z5787,Z2774,Z2774⟩,⟨Z3517,Z6728,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z153,Z3759,Z6928,Z153⟩,⟨Z1370,Z4731,(R (R Z7820 u40 40) u104 104),Z1370⟩,⟨Z2319,Z5450,Z2319,Z2319⟩,⟨(R u106 Z3003 106),(R Z6084 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4005,(R (R Z7250 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u30 Z1619 30),Z4851,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2514 49),(R Z5562 u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3185,Z6412,Z3185,Z3185⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4247 u84 84),(R (R Z7377 u40 40) u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1860,(R Z5129 u78 78),Z1860,Z1860⟩,⟨Z2658,Z5715,Z2658,Z2658⟩,⟨Z3318,Z6622,Z3318,Z3318⟩⟩,⟨⟨Z1063,Z4519,(R (R Z7672 u40 40) u104 104),Z1063⟩,⟨Z2016,(R (R Z5234 u84 84) u90 90),Z2016,Z2016⟩,⟨Z2796,Z5816,Z2796,Z2796⟩,⟨Z3578,(R (R Z6772 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,Z7007,(R u65 Z225 65)⟩,⟨Z1403,(R Z4769 u84 84),(R Z7846 u108 108),Z1403⟩,⟨Z2356,Z5478,Z2356,Z2356⟩,⟨(R u127 Z3061 127),Z6200,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4122 u78 78) u84 84),(R (R Z7272 u40 40) u104 104),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1734 u42 42),Z4879,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2533 113),(R Z5586 u90 90),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3227 u94 94),(R (R Z6468 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4377 u90 90),(R Z7448 u108 108),(R Z885 u22 22)⟩,⟨Z1899,(R Z5152 u78 78),Z1899,Z1899⟩,⟨Z2684,Z5741,Z2684,Z2684⟩,⟨Z3378,(R (R Z6646 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z1154 u24 24),Z4550,Z7740,(R Z1154 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5260 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z2846 127),Z5868,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z6817,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R (R (R Z6864 u40 40) u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z1251,Z4608,Z7764,Z1251⟩,⟨Z2203,(R Z5286 u84 84),Z2203,Z2203⟩,⟨(R u49 Z2914 49),(R (R Z6002 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3854,Z7180,(R u86 Z289 86)⟩,⟨(R Z1495 u94 94),Z4808,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 Z2391 106),(R Z5528 u90 90),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3108,Z6248,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z732 15),(R Z4172 u78 78),Z7303,(R u15 Z732 15)⟩,⟨Z1799,(R (R Z5070 u78 78) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2569 113),Z5650,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),Z6548,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z966 u84 84),Z4422,(R (R Z7617 u40 40) u104 104),(R Z966 u84 84)⟩,⟨Z1942,(R Z5185 u78 78),Z1942,Z1942⟩,⟨(R u113 Z2731 113),Z5767,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,(R Z6688 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z6908,(R u65 Z115 65)⟩,⟨Z1297,Z4704,(R Z7789 u108 108),Z1297⟩,⟨Z2250,(R Z5419 u90 90),Z2250,Z2250⟩,⟨Z2978,Z6050,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),Z3885,Z7228,(R u79 Z346 79)⟩,⟨(R u30 (R Z1524 u22 22) 30),Z4829,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2477,(R Z5547 u90 90),Z2477,Z2477⟩,⟨(R u127 Z3151 127),(R (R Z6323 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4213 u84 84),Z7339,(R u79 Z753 79)⟩,⟨Z1828,(R (R Z5104 u78 78) u90 90),Z1828,Z1828⟩,⟨(R u113 Z2623 113),Z5678,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),Z6590,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1023,Z4490,Z7657,Z1023⟩,⟨(R Z1972 u104 104),(R Z5221 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2778 u22 22),Z5794,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3525,Z6752,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3763,(R (R Z6964 u40 40) u104 104),Z164⟩,⟨Z1382,(R (R Z4754 u78 78) u90 90),(R (R (R Z7825 u40 40) u104 104) u108 108),Z1382⟩,⟨Z2338,Z5456,Z2338,Z2338⟩,⟨Z3018,Z6098,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4014,Z7254,Z512⟩,⟨(R Z1655 u94 94),Z4856,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2518 49),(R Z5573 u90 90),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u30 Z3197 30),(R (R Z6422 u40 40) u104 104),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z811,(R Z4314 u90 90),(R (R Z7381 u40 40) u104 104),Z811⟩,⟨(R Z1868 u108 108),(R Z5137 u78 78),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2665,Z5720,Z2665,Z2665⟩,⟨Z3325,(R (R Z6631 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4530,(R Z7681 u108 108),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5243 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2800,Z5837,Z2800,Z2800⟩,⟨Z3602,Z6777,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R Z7011 u108 108),(R u65 Z233 65)⟩,⟨Z1412,(R Z4773 u84 84),Z1412,Z1412⟩,⟨Z2363,Z5501,Z2363,Z2363⟩,⟨Z3071,(R (R Z6207 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4134 u78 78) u90 90),(R (R Z7276 u40 40) u104 104),(R (R u76 Z616 76) u108 108)⟩,⟨(R u106 Z1749 106),Z4899,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2537 113),Z5598,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),Z6480,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4383 u90 90),(R (R Z7470 u40 40) u104 104),(R Z889 u22 22)⟩,⟨Z1906,(R Z5156 u78 78),Z1906,Z1906⟩,⟨Z2694,Z5745,Z2694,Z2694⟩,⟨Z3395,(R (R Z6651 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u88 Z1162 88),Z4560,Z7745,(R u88 Z1162 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5265 u84 84),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z2852 127),Z5872,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,Z6825,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3688,(R (R Z6868 u40 40) u104 104),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1259,Z4620,(R (R Z7769 u40 40) u104 104),Z1259⟩,⟨Z2212,(R Z5301 u84 84),Z2212,Z2212⟩,⟨(R u113 Z2940 113),Z6008,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3862,Z7185,(R u15 Z305 15)⟩,⟨(R u30 Z1501 30),Z4812,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5532 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3119,(R (R Z6266 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z741 15),(R Z4180 u78 78),Z7320,(R u15 Z741 15)⟩,⟨Z1809,(R Z5089 u78 78),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z5655,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3263 127),Z6558,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z973,Z4436,Z7629,Z973⟩,⟨(R Z1948 u40 40),(R Z5190 u78 78),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2743 113),Z5778,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,Z6706,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,Z6913,(R u65 Z126 65)⟩,⟨(R u30 Z1306 30),Z4714,(R (R Z7800 u40 40) u104 104),(R u30 Z1306 30)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5423 u90 90),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z2988 u42 42),Z6066,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3978 u78 78),Z7232,(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4838,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5551 u90 90),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3162 127),Z6336,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z758,(R Z4223 u84 84),(R (R Z7355 u40 40) u104 104),Z758⟩,⟨Z1838,(R (R Z5110 u78 78) u90 90),Z1838,Z1838⟩,⟨(R u113 Z2634 113),Z5704,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),Z6600,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z1048 u22 22),Z4500,Z7663,(R Z1048 u22 22)⟩,⟨(R Z1976 u104 104),(R (R Z5225 u84 84) u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,Z5805,Z2787,Z2787⟩,⟨Z3542,(R Z6759 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3769,Z6981,(R u76 Z185 76)⟩,⟨Z1392,(R Z4758 u78 78),(R (R Z7829 u40 40) u104 104),Z1392⟩,⟨Z2343,Z5464,Z2343,Z2343⟩,⟨(R u63 Z3031 63),Z6176,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4028,(R (R Z7258 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4862,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z5578 u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4336,Z7393,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R Z5142 u78 78),Z1873,Z1873⟩,⟨Z2669,Z5724,Z2669,Z2669⟩,⟨Z3351,(R (R (R Z6636 u40 40) u104 104) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4537,Z7685,(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2096,(R Z5248 u84 84),Z2096,Z2096⟩,⟨(R u63 Z2814 63),Z5858,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z6789,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z244,Z3827,(R (R Z7019 u40 40) u104 104),Z244⟩,⟨(R u76 Z1426 76),(R Z4778 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2370 u42 42),Z5506,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3085,Z6212,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z634 15),(R Z4144 u78 78),(R Z7283 u108 108),(R u15 Z634 15)⟩,⟨Z1765,Z4903,Z1765,Z1765⟩,⟨Z2541,Z5606,Z2541,Z2541⟩,⟨(R u63 Z3241 63),Z6488,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z925,(R Z4392 u90 90),Z7568,Z925⟩,⟨Z1919,(R Z5161 u78 78),Z1919,Z1919⟩,⟨(R Z2698 u84 84),Z5749,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3452,Z6660,Z3452,Z3452⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z4574,(R (R Z7750 u40 40) u104 104),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2179 106),(R Z5269 u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z5964,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3651,Z6839,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R (R Z6849 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4584,Z7757,(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2189,(R Z5276 u84 84),Z2189,Z2189⟩,⟨(R u88 Z2889 88),Z5982,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z262,Z3832,(R Z7027 u108 108),Z262⟩,⟨Z1447,(R Z4783 u84 84),Z1447,Z1447⟩,⟨Z2377,(R Z5515 u90 90),Z2377,Z2377⟩,⟨Z3093,Z6222,Z3093,Z3093⟩⟩,⟨⟨(R u30 Z679 30),(R Z4153 u78 78),Z7290,(R u30 Z679 30)⟩,⟨Z1787,(R (R Z5062 u78 78) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2546 49),Z5621,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z6540,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z943,(R Z4408 u90 90),(R (R Z7590 u40 40) u104 104),Z943⟩,⟨Z1929,(R Z5171 u78 78),Z1929,Z1929⟩,⟨(R u49 Z2706 49),Z5756,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z6669,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z6876 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z1285 u73 73) u90 90),Z4678,(R (R (R Z7777 u40 40) u104 104) u108 108),(R (R Z1285 u73 73) u90 90)⟩,⟨(R Z2236 u108 108),(R Z5307 u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2953 113),Z6019,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3871,Z7199,(R u79 Z331 79)⟩,⟨(R u30 Z1510 30),(R Z4820 u90 90),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3124,Z6288,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4198 u84 84) u90 90),Z7328,(R u79 Z746 79)⟩,⟨Z1817,(R Z5096 u78 78),Z1817,Z1817⟩,⟨Z2594,Z5662,Z2594,Z2594⟩,⟨(R u63 Z3268 63),Z6572,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z984,Z4466,(R Z7647 u108 108),Z984⟩,⟨Z1958,(R Z5212 u84 84),Z1958,Z1958⟩,⟨Z2755,Z5783,Z2755,Z2755⟩,⟨Z3510,Z6719,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3749,Z6922,Z139⟩,⟨Z1364,Z4726,(R Z7808 u108 108),Z1364⟩,⟨Z2316,(R Z5430 u90 90),Z2316,Z2316⟩,⟨(R u106 Z2994 106),(R (R Z6076 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z385 88),Z3998,Z7237,(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4848,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z5557 u90 90),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3175,Z6402,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z767 15),(R Z4240 u84 84),(R (R Z7370 u40 40) u104 104),(R u15 Z767 15)⟩,⟨Z1847,(R Z5118 u78 78),Z1847,Z1847⟩,⟨Z2652,Z5712,Z2652,Z2652⟩,⟨(R u127 Z3300 127),(R Z6612 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u86 Z1057 86),Z4516,(R (R Z7669 u40 40) u104 104),(R u86 Z1057 86)⟩,⟨(R Z1999 u40 40),(R (R Z5231 u84 84) u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2793,Z5812,Z2793,Z2793⟩,⟨Z3572,Z6764,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3795,Z6998,(R u1 Z201 1)⟩,⟨Z1398,(R Z4765 u78 78),(R Z7843 u108 108),Z1398⟩,⟨Z2350,Z5475,Z2350,Z2350⟩,⟨(R u127 Z3051 127),Z6194,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4046,Z7266,(R u76 (R u74 Z593 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4870,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z5583 u90 90),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,Z6460,Z3224,Z3224⟩⟩,⟨⟨Z864,(R Z4370 u90 90),(R Z7429 u108 108),Z864⟩,⟨Z1894,(R Z5147 u78 78),Z1894,Z1894⟩,⟨Z2678,Z5730,Z2678,Z2678⟩,⟨Z3372,(R (R Z6642 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z1150 u24 24),Z4544,Z7735,(R Z1150 u24 24)⟩,⟨(R Z2108 u42 42),(R Z5257 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2837 127),Z5865,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R Z6813 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z6858 u108 108),(R u1 Z12 1)⟩,⟨Z1238,Z4592,(R Z7761 u108 108),Z1238⟩,⟨Z2197,(R Z5282 u84 84),Z2197,Z2197⟩,⟨(R u88 Z2903 88),Z5994,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3847,Z7175,(R Z273 u22 22)⟩,⟨Z1491,Z4804,Z1491,Z1491⟩,⟨(R u106 Z2385 106),(R Z5521 u90 90),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3097,Z6232,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z727 15),(R Z4158 u78 78),Z7297,(R u15 Z727 15)⟩,⟨Z1796,(R (R Z5067 u78 78) u84 84),Z1796,Z1796⟩,⟨(R u49 Z2550 49),Z5645,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z963,(R Z4416 u90 90),(R (R (R Z7613 u40 40) u104 104) u108 108),Z963⟩,⟨Z1933,(R Z5182 u78 78),Z1933,Z1933⟩,⟨(R u49 Z2718 49),Z5760,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3488,(R Z6681 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,Z6882,(R u1 Z91 1)⟩,⟨Z1292,Z4688,(R (R Z7781 u40 40) u104 104),Z1292⟩,⟨Z2241,(R Z5311 u84 84),Z2241,Z2241⟩,⟨Z2961,Z6036,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7223,(R u79 Z341 79)⟩,⟨(R u30 Z1519 30),(R Z4824 u90 90),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2467,(R Z5542 u90 90),Z2467,Z2467⟩,⟨(R u63 Z3138 63),Z6314,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4210 u84 84),Z7333,(R u79 Z750 79)⟩,⟨Z1822,(R Z5101 u78 78),Z1822,Z1822⟩,⟨(R u49 Z2610 49),Z5671,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),Z6580,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z993 u24 24),Z4476,Z7651,(R Z993 u24 24)⟩,⟨Z1968,(R Z5218 u84 84),Z1968,Z1968⟩,⟨(R Z2775 u22 22),Z5788,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3519,Z6748,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z6929,Z160⟩,⟨Z1371,Z4732,(R (R Z7822 u40 40) u104 104),Z1371⟩,⟨Z2326,Z5453,Z2326,Z2326⟩,⟨(R u106 Z3005 106),Z6090,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4006,Z7251,(R u1 Z421 1)⟩,⟨(R Z1631 u24 24),Z4853,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),(R Z5564 u90 90),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,Z6414,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4249 u84 84),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5134 u78 78),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2660,Z5716,Z2660,Z2660⟩,⟨Z3319,Z6624,Z3319,Z3319⟩⟩,⟨⟨Z1075,Z4520,(R Z7678 u108 108),Z1075⟩,⟨(R Z2024 u104 104),(R Z5236 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2797 86),Z5826,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3579,(R Z6774 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3811,Z7008,(R u65 Z226 65)⟩,⟨Z1405,(R (R Z4770 u84 84) u90 90),Z7849,Z1405⟩,⟨Z2357,Z5479,Z2357,Z2357⟩,⟨(R u127 Z3062 127),Z6202,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4123 u78 78) u84 84),(R (R (R Z7273 u40 40) u104 104) u108 108),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1735,Z4895,Z1735,Z1735⟩,⟨(R u113 Z2534 113),Z5589,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3228 u94 94),Z6472,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z886 u22 22),(R Z4378 u90 90),(R (R Z7454 u40 40) u104 104),(R Z886 u22 22)⟩,⟨Z1900,(R Z5153 u78 78),Z1900,Z1900⟩,⟨Z2685,Z5742,Z2685,Z2685⟩,⟨Z3380,(R (R Z6647 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u88 Z1156 88),Z4551,(R (R Z7741 u40 40) u104 104),(R u88 Z1156 88)⟩,⟨(R Z2135 u73 73),(R Z5262 u84 84),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u127 Z2847 127),Z5869,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z6819,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R (R Z6865 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1254,Z4610,Z7766,Z1254⟩,⟨Z2204,(R Z5288 u84 84),Z2204,Z2204⟩,⟨(R u49 Z2920 49),(R (R Z6003 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z3858,(R (R Z7181 u40 40) u104 104),(R (R Z295 u66 66) u78 78)⟩,⟨(R Z1496 u94 94),Z4809,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2398 u78 78),(R Z5529 u90 90),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3112,Z6256,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z735 15),(R Z4174 u78 78),Z7304,(R u15 Z735 15)⟩,⟨Z1800,(R (R Z5071 u78 78) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2570 113),Z5652,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3259 127),(R Z6549 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z967 u84 84),Z4426,Z7622,(R Z967 u84 84)⟩,⟨Z1943,(R Z5186 u78 78),Z1943,Z1943⟩,⟨(R u113 Z2732 113),Z5774,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,Z6696,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z6909,(R u65 Z116 65)⟩,⟨(R u30 Z1299 30),Z4708,Z7794,(R u30 Z1299 30)⟩,⟨Z2259,(R Z5420 u90 90),Z2259,Z2259⟩,⟨Z2980,Z6056,Z2980,Z2980⟩⟩,⟨⟨Z353,Z3886,Z7229,Z353⟩,⟨(R u30 (R Z1525 u22 22) 30),Z4833,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R Z2478 u40 40),(R Z5548 u90 90),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3152 127),(R (R Z6324 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4215 u84 84),Z7340,(R u79 Z754 79)⟩,⟨Z1832,(R (R Z5105 u78 78) u90 90),Z1832,Z1832⟩,⟨(R u113 Z2624 113),Z5679,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),Z6594,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z1044 u22 22),Z4492,Z7659,(R Z1044 u22 22)⟩,⟨(R Z1973 u104 104),(R (R Z5222 u84 84) u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2779 u22 22),Z5802,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3536,Z6754,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3764,(R (R Z6975 u40 40) u104 104),(R Z165 u12 12)⟩,⟨Z1388,(R Z4755 u78 78),(R (R (R Z7826 u40 40) u104 104) u108 108),Z1388⟩,⟨Z2339,Z5461,Z2339,Z2339⟩,⟨(R u63 Z3023 63),Z6100,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4016,Z7255,(R u15 Z524 15)⟩,⟨Z1659,Z4857,Z1659,Z1659⟩,⟨(R u49 Z2519 49),(R Z5574 u90 90),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3198,(R (R Z6424 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4316 u90 90),(R (R Z7382 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5138 u78 78),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2666,Z5721,Z2666,Z2666⟩,⟨Z3326,(R (R Z6632 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u86 Z1109 86),Z4532,Z7682,(R u86 Z1109 86)⟩,⟨Z2029,(R Z5245 u84 84),Z2029,Z2029⟩,⟨Z2806,Z5853,Z2806,Z2806⟩,⟨Z3603,Z6778,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3817,(R (R Z7016 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1416,(R Z4774 u84 84),Z1416,Z1416⟩,⟨Z2364,Z5503,Z2364,Z2364⟩,⟨Z3075,(R (R Z6208 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z618,(R (R Z4136 u78 78) u90 90),(R (R Z7277 u40 40) u104 104),Z618⟩,⟨(R u106 Z1752 106),Z4900,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2538 113),Z5599,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),Z6482,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z4384 u90 90),(R (R Z7471 u40 40) u104 104),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1911,(R Z5157 u78 78),Z1911,Z1911⟩,⟨(R Z2695 u84 84),Z5746,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3397,(R (R Z6652 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z1181,Z4566,Z7747,Z1181⟩,⟨(R u106 Z2170 106),(R Z5266 u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2855,Z5914,Z2855,Z2855⟩,⟨Z3645,Z6826,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3697,(R Z6869 u108 108),(R u1 Z36 1)⟩,⟨Z1260,Z4628,Z7773,Z1260⟩,⟨Z2214,(R Z5302 u84 84),Z2214,Z2214⟩,⟨(R u113 Z2943 113),(R Z6012 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,Z7186,(R u15 Z308 15)⟩,⟨(R u30 Z1503 30),(R Z4814 u90 90),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5533 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3120 u108 108),(R (R Z6268 u40 40) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4182 u78 78),Z7322,(R u79 Z742 79)⟩,⟨Z1812,(R Z5091 u78 78),Z1812,Z1812⟩,⟨(R u113 Z2574 113),Z5657,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3264,Z6564,Z3264,Z3264⟩⟩,⟨⟨Z974,Z4438,Z7631,Z974⟩,⟨(R Z1950 u40 40),(R Z5191 u78 78),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2744 113),Z5779,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3501,Z6710,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,Z6914,(R u65 Z127 65)⟩,⟨Z1341,Z4716,(R (R Z7801 u40 40) u104 104),Z1341⟩,⟨Z2295,(R Z5425 u90 90),Z2295,Z2295⟩,⟨(R Z2989 u42 42),Z6068,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3980 u78 78),(R Z7233 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4840,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),(R Z5553 u90 90),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3163 127),Z6338,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4232 u84 84),Z7358,(R u15 Z760 15)⟩,⟨(R Z1840 u40 40),(R (R Z5111 u78 78) u90 90),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2635 113),Z5707,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),(R (R Z6602 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1049,Z4502,Z7665,Z1049⟩,⟨Z1977,(R (R Z5226 u84 84) u90 90),Z1977,Z1977⟩,⟨(R u86 Z2788 86),Z5807,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,Z6760,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3773,Z6992,(R (R Z190 u66 66) u84 84)⟩,⟨Z1393,(R Z4759 u78 78),(R (R Z7830 u40 40) u104 104),Z1393⟩,⟨Z2344,Z5469,Z2344,Z2344⟩,⟨(R u63 Z3037 63),Z6182,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4032,Z7259,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4864,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5579 u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,Z6438,Z3214,Z3214⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4348,Z7394,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1885,(R Z5143 u78 78),Z1885,Z1885⟩,⟨Z2670,Z5726,Z2670,Z2670⟩,⟨Z3352,(R (R Z6638 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4538,Z7686,(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2102,(R Z5249 u84 84),Z2102,Z2102⟩,⟨(R u63 Z2815 63),Z5859,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z6790,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z3828,(R (R Z7020 u40 40) u104 104),Z247⟩,⟨Z1427,(R Z4779 u84 84),Z1427,Z1427⟩,⟨Z2372,Z5508,Z2372,Z2372⟩,⟨Z3086,(R Z6214 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4145 u78 78),(R Z7284 u108 108),(R u79 Z658 79)⟩,⟨Z1770,(R (R Z5058 u78 78) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2542 49),Z5608,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3247 63),Z6490,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z926,(R Z4400 u90 90),(R (R Z7571 u40 40) u104 104),Z926⟩,⟨Z1920,(R Z5162 u78 78),Z1920,Z1920⟩,⟨(R Z2699 u84 84),Z5750,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3456,Z6662,Z3456,Z3456⟩⟩,⟨⟨(R u88 Z1217 88),Z4576,(R (R Z7751 u40 40) u104 104),(R u88 Z1217 88)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5271 u84 84),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z5968,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3654,(R (R Z6841 u40 40) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39686 ok39686)
