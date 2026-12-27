import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s33226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 846774590507466788) (lf 57349)) (node (lf 1548459) (lf 963880277192015888) (lf 1548459) (lf 1548459)) (node (lf 7584096335) (lf 1135017065582231616) (lf 7584096335) (lf 7584096335)) (node (lf 7986896947) (lf 134153237332024) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 837759151089598488) (lf 1062957271447273510) (lf 13624270987)) (node (lf 134152566751380) (lf 9150422813661565763608) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 1008926170815397978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200477940) (lf 972892981051457618) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429642899) (lf 102265520652346) (lf 115455700910136) (lf 14429642899)) (node (lf 11658900734477227950108) (lf 7896107269240841109532) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8389402717) (lf 1004396185324437524) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 882782497342275596) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 702645106632753168) (lf 8117513257211776352326) (lf 8117414157133615890572)) (node (lf 1646665) (lf 900818889037381684) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 122608700391462) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 1098959680723779604) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3506553) (lf 134148203675684) (lf 1597575)) (node (lf 32439284441139) (lf 1008926169741606928) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151123) (lf 1117015860944044096) (lf 5839151123) (lf 5839151123)) (node (lf 8121131061) (lf 1098983325056270396) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973581) (lf 810737553593761820) (lf 9002893906963499352106) (lf 1140973581)) (node (lf 104465887019158) (lf 7896134288639582126104) (lf 104465887019158) (lf 104465887019158)) (node (lf 5973286937) (lf 115461539487826) (lf 5973286937) (lf 5973286937)) (node (lf 16846250203) (lf 990910671653404760) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563877015) (lf 119857706909760) (lf 7969876248729490063420) (lf 14563877015)) (node (lf 516143) (lf 9298167905236374257692) (lf 516143) (lf 516143)) (node (lf 138553499295900) (lf 990873288258060308) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034785) (lf 1098955282677432332) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 837755296490422288) (lf 990902975675990090) (lf 1269903)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 134155384815654) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 945837291111645204) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1613957) (lf 3539327) (lf 972886377069330468) (lf 1613957)) (node (lf 8929061901273753084066) (lf 8264843990133075312664) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241804357) (lf 981894677446475848) (lf 6241804357) (lf 6241804357)) (node (lf 2023543) (lf 107764958167108) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 9002902918560800620594) (lf 14161240211)) (node (lf 11511308765289750364184) (lf 9150593950447406153752) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136903761928345) (lf 122604942196748) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067245805) (lf 1098999268176199772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 972880880585080892) (lf 14698111123)) (node (lf 1663171) (lf 1135017065582231598) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 14965735460) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 136347495284752) (lf 8707854113463434182744) (lf 6509830161)) (node (lf 7315480645) (lf 927841586313281590) (lf 7315480645) (lf 7315480645)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 7453367392674450538516) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1253509) (lf 109964249595920) (lf 129749620686884) (lf 1253509)) (node (lf 33538930286613) (lf 8264952076524132401176) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262711091220) (lf 9150566958536455831630) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2039929) (lf 1062958370959122502) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 837769597188259894) (lf 972885277557686328) (lf 99516339626117)) (node (lf 9224227824150620029082) (lf 819740898383806492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1004421473555382284) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872510601273245884) (lf 7231790286609372577804) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386186389) (lf 1008926176385433690) (lf 8117513256112264724548) (lf 103914386186389)) (node (lf 47833655336967) (lf 9297978767246163886132) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990885) (lf 122610311200804) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 990868890815528972) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927598900822020) (lf 1008906378532012048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214727) (lf 1116994970222854202) (lf 5302214727) (lf 5302214727)) (node (lf 16980484331) (lf 107764957872184) (lf 16980484331) (lf 16980484331)) (node (lf 3440987) (lf 7969939277134040809492) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3260781) (lf 972875381952888868) (lf 155655)) (node (lf 1548429) (lf 1117002666804314128) (lf 1548429) (lf 1548429)) (node (lf 925769) (lf 113257214492736) (lf 925769) (lf 925769)) (node (lf 16443662547) (lf 891817742196850748) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 1098987168514752550) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 963853888912883736) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 1135026961187209306) (lf 6510288983) (lf 6510288983)) (node (lf 140754200461528) (lf 990907373118521426) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7896026202252887867526) (lf 981891933633462330) (lf 118754235842616) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 9150485866255372320796) (lf 12685107357) (lf 12685107357)) (node (lf 1024093) (lf 846758100181942292) (lf 1024093) (lf 1024093)) (node (lf 2056383) (lf 1098955282677284876) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 837753097467133968) (lf 9002983994349209714758) (lf 221207)) (node (lf 5973286983) (lf 8265105214304626065460) (lf 5973286983) (lf 5973286983)) (node (lf 7315693605) (lf 122609103093798) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 1098959680723795988) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3375485) (lf 990895278289027108) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 123152819290128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 1135043453861691456) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 909834889686761540) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 89620667170844) (lf 990889780730855474) (lf 5570207763)) (node (lf 35737953558581) (lf 9150512885654113337368) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769369) (lf 860268902083624972) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 1062968272133914712) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 136350381572160) (lf 9002893916859104002108) (lf 14563942553)) (node (lf 11806208975238779568160) (lf 1135006070465789998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778327) (lf 122605479460884) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 846753702739410956) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 963856087935844368) (lf 1098989367538286666) (lf 1564823)) (node (lf 120410416439435) (lf 963870381587300406) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 1004410480452206634) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 1062930883168108564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 89620666875920) (lf 990902974870536228) (lf 1105927)) (node (lf 1482805) (lf 819738698689396760) (lf 1482805) (lf 1482805)) (node (lf 5570600981) (lf 9150593976835685220424) (lf 5570600981) (lf 5570600981)) (node (lf 7986798647) (lf 1062957271447494724) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 138551552344110) (lf 8707854092572713254962) (lf 29139004497941)) (node (lf 67624059232307) (lf 900805692213280796) (lf 67624059232307) (lf 67624059232307)) (node (lf 1117012018962432152) (lf 1004410478438940684) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224719085) (lf 129749620686943) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 1098981670956892220) (lf 8043618171440365453450)) (node (lf 827461) (lf 123152819290158) (lf 827461) (lf 827461)) (node (lf 1153045214564909216) (lf 107764957872164) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 8117477196528920117260) (lf 3490065) (lf 3490065))) (node (node (lf 15100813465) (lf 98960341893136) (lf 9003074076237361938520) (lf 15100813465)) (node (lf 7315480589) (lf 8265123229802647207990) (lf 7315480589) (lf 7315480589)) (node (lf 15906726059) (lf 945860937054306354) (lf 15906726059) (lf 15906726059)) (node (lf 3227987) (lf 882786897804951572) (lf 3227987) (lf 3227987)))) (node (node (node (lf 109961364422788) (lf 119857706909712) (lf 1098976173398310950) (lf 109961364422788)) (node (lf 64325255864341) (lf 819738699360550936) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 972888583004946506) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 810731505810817156) (lf 900819991971561526) (lf 1098986069003108408) (lf 810731505810817156)) (node (lf 35738222026805) (lf 7896044218846057807900) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 105012756545548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 8117234002149041668108) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638229) (lf 1135026963804553306) (lf 8117540277710028996676) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 8264979113515059462196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 129757338239012) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 1098955282677825548) (lf 3195173) (lf 3195173))) (node (node (lf 10847144907794593103878) (lf 900822184887795728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532684431) (lf 9150485882748046737466) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 122609103093816) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 9002956945263654748180) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 103358120001572) (lf 1106053)) (node (lf 129754989936780) (lf 1008919572671741968) (lf 129754989936780) (lf 129754989936780)) (node (lf 925713) (lf 1008923970718318656) (lf 925713) (lf 925713)) (node (lf 16846315731) (lf 945859282216828988) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 963877532842246168) (lf 1062968266563715110) (lf 10537246859)) (node (lf 65424767508519) (lf 1116976278525181976) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769431) (lf 1135043453861691504) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332411) (lf 122609640210514) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428900450345598996) (lf 107214866874426) (lf 1062970465587003448) (lf 10330428900450345598996)) (node (lf 16980091061) (lf 8265069172313467502620) (lf 16980091061) (lf 16980091061)) (node (lf 139103322218715) (lf 1004410478975811604) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 882782497342423052) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 963853888912556048) (lf 7969939306820854759498) (lf 778263)) (node (lf 7047028805) (lf 9298140896832749518900) (lf 7047028805) (lf 7047028805)) (node (lf 16443613413) (lf 122610042732582) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 7231925398996240449556) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 909834881834975268) (lf 1409392645)) (node (lf 133602945179827) (lf 138546787516432) (lf 133602945179827) (lf 133602945179827)) (node (lf 981902380672499858) (lf 927851481917931592) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641205941) (lf 945863680263340100) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 7231970451485188653106) (lf 5570453523)) (node (lf 66524816023607) (lf 963853890657894424) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930391) (lf 76972189581324) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329235005) (lf 1098997064119607384) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 963880284506996808) (lf 8117477222917199183932) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 100063074762798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827031) (lf 1098959680724262932) (lf 1827031) (lf 1827031)) (node (lf 141304157634784) (lf 7453367388276404027404) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 2214830105) (lf 100059182383120) (lf 8707836095766389784658) (lf 2214830105)) (node (lf 1053955576127045770) (lf 1116992771199598646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196222757368004680) (lf 972882534281707562) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 7453331363877431509012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 107214463729680) (lf 1062964968028782628) (lf 1171591)) (node (lf 64325255864371) (lf 981868287690653720) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241853461) (lf 9298276015816687157320) (lf 6241853461) (lf 6241853461)) (node (lf 16712130775) (lf 1099000917779185732) (lf 16712130775) (lf 16712130775))) (node (node (lf 3557007381) (lf 98966985769012) (lf 972880879511109688) (lf 3557007381)) (node (lf 94905178124558541550665770) (lf 6862999529118679597084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626206978131) (lf 909832137485139980) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664527037) (lf 1099008064269221996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 9002902928456405270596) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 1135043453861691438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876647) (lf 111057050353700) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 7969939272735994298380) (lf 3408153) (lf 3408153))) (node (node (lf 352291) (lf 981883680853491728) (lf 1099008059235991656) (lf 352291)) (node (lf 893021) (lf 9150593966940080570422) (lf 893021) (lf 893021)) (node (lf 16846250155) (lf 105015306682418) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 891794097059708948) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033271307) (lf 10939662352) (lf 129749620293670) (lf 5033271307)) (node (lf 64324987297813) (lf 8043600154838469885976) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 981902374027870294) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 111063493050442) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 1062958370958917688) (lf 3691192343)) (node (lf 68723570860085) (lf 900805692213428252) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321755) (lf 1062926485121916940) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 76969572335628) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 1117015863829921888) (lf 8707854102468317904964) (lf 121506572181645)) (node (lf 127008023060679) (lf 963869282075672628) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 105015306240038) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 846758097832935444) (lf 3326245) (lf 3326245))) (node (node (lf 58827831894059) (lf 113254932676624) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 9298167921729048674362) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131407344877774) (lf 118753631862840) (lf 131407344877774) (lf 131407344877774)) (node (lf 3514795) (lf 9002983966861419020308) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 118753161838628) (lf 1597573)) (node (lf 11142328850567594852390) (lf 1008923970718318608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096273) (lf 119854284357696) (lf 7584096273) (lf 7584096273)) (node (lf 2007157) (lf 105015977771068) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 1116982327987077144) (lf 882798990016839722) (lf 3154255887)) (node (lf 65424633159703) (lf 8043681219631762702360) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 105015306608690) (lf 6510288969) (lf 6510288969)) (node (lf 16980599003) (lf 1098993770618060882) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573028833030774806) (lf 109962102112320) (lf 1099008059235991608) (lf 10330573028833030774806)) (node (lf 1564735) (lf 963856089681149980) (lf 1564735) (lf 1564735)) (node (lf 138553499295962) (lf 1004418175557320724) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067569) (lf 972854491232010252) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 1116976278524854288) (lf 8117540281008563880010) (lf 1319055)) (node (lf 13490512069) (lf 1135006070466281524) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 129755190755366) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8707664924895688933396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 107759119400996) (lf 4630683653)) (node (lf 133603213631667) (lf 6862891440528599253016) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241853523) (lf 963880278936961096) (lf 6241853523) (lf 6241853523)) (node (lf 1135043461982863540) (lf 1004421477313478724) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 8707709977384637136946) (lf 14161191059)) (node (lf 66524279119897) (lf 981868289167409176) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 860280996711710732) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672658288700) (lf 122610311299164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1117002671837872200) (lf 8117513251714218213436) (lf 10537361547)) (node (lf 614467) (lf 136347495432238) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 105014769303588) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 882782499758440460) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 117653515911184) (lf 1062964968028962898) (lf 2214797329)) (node (lf 761931) (lf 8265042165009354391606) (lf 761931) (lf 761931)) (node (lf 7315742795) (lf 122607492333618) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 846758100785922068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 107214866432016) (lf 1062968266563715108) (lf 13355901063)) (node (lf 29140480991253) (lf 6715425574329711493144) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852499013) (lf 9150548944137946316878) (lf 7852499013) (lf 7852499013)) (node (lf 16577781975) (lf 990900776048754758) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 107214464221236) (lf 1098981670956531768) (lf 99516339626131)) (node (lf 138001260109995) (lf 8264952078723155656732) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 945832893937762316) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 666609713215078412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 909834883848290372) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 7896026217641687826484) (lf 47834058006599) (lf 47834058006599)) (node (lf 942115) (lf 122609640030244) (lf 942115) (lf 942115)) (node (lf 3391773) (lf 8117540246923703418892) (lf 3391773) (lf 3391773))) (node (node (lf 1315079680977813508) (lf 1135006070465789968) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6241689613) (lf 927843783054721082) (lf 6241689613) (lf 6241689613)) (node (lf 7584194667) (lf 1098983324385181746) (lf 7584194667) (lf 7584194667)) (node (lf 3490135) (lf 8117477200926966628372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10403029131) (lf 138549404860432) (lf 909834881834975270) (lf 10403029131)) (node (lf 134702322573461) (lf 9297978751853001097240) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 9150593984532266614870) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 1062960569982378058) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268893319) (lf 1116992774085738550) (lf 1062960569982206008) (lf 10268893319)) (node (lf 68723839311901) (lf 85769423683612) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869853) (lf 1099000914021089292) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 945832893064970252) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 136352529055856) (lf 9003074065242245660740) (lf 8117288054694580748428)) (node (lf 7896134315035445444742) (lf 1135006070465888308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8929278100447367282850) (lf 105015977410598) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 972858889278357524) (lf 3326247) (lf 3326247))) (node (node (lf 12550758539) (lf 7516717072) (lf 12550758539) (lf 12550758539)) (node (lf 925775) (lf 981894675969933376) (lf 925775) (lf 925775)) (node (lf 13577380161132323242088) (lf 6980100152) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 1098959680724336660) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 882803388063301668) (lf 90117)) (node (lf 1400973) (lf 981894675969933328) (lf 1400973) (lf 1400973)) (node (lf 6510206993) (lf 963883575726948416) (lf 6510206993) (lf 6510206993)) (node (lf 7718199347) (lf 134155384815672) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 878304192119652376) (lf 1098986069003108390) (lf 11476885643)) (node (lf 1098981675319574676) (lf 9297996766251510611992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 9150593986731289870426) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 972892974609006674) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 1062964968028782648) (lf 12282159239)) (node (lf 12685107381) (lf 8043681221830785957916) (lf 12685107381) (lf 12685107381)) (node (lf 6510321693) (lf 860285395295158292) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 909804095509151756) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 83565970915344) (lf 8707809067571555745862) (lf 270363)) (node (lf 4899528773) (lf 9298059832039456702516) (lf 4899528773) (lf 4899528773)) (node (lf 7047258149) (lf 108864469516326) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 882786895388786708) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3539321) (lf 882808885621522468) (lf 1204363)) (node (lf 32439284424723) (lf 119854284357648) (lf 32439284424723) (lf 32439284424723)) (node (lf 6107586579) (lf 1135030259721961536) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 891820491177246788) (lf 8389566517) (lf 8389566517))) (node (node (lf 1224996691971784716) (lf 819744752848519196) (lf 846774590507515954) (lf 1224996691971784716)) (node (lf 135252682399922) (lf 8043708241229526974488) (lf 135252682399922) (lf 135252682399922)) (node (lf 8120901657) (lf 118760074371160) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 118760074444888) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780629) (lf 123156241842240) (lf 8117450201319434911804) (lf 10805780629)) (node (lf 1564859) (lf 1116978477548830748) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 7231970430594467725324) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 85766202163216) (lf 8707854105766852788298) (lf 1564827)) (node (lf 6107553867) (lf 9297996782744185028662) (lf 6107553867) (lf 6107553867)) (node (lf 16040911047) (lf 105014769418282) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 972858889278521364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 10939662403) (lf 108858631045156) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 702645112269930520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852499027) (lf 9150566955237920948296) (lf 7852499027) (lf 7852499027)) (node (lf 8121147479) (lf 107759119622212) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 8117477217419641045042) (lf 14161436819)) (node (lf 11511308769138242387992) (lf 1116976278525575192) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1117015867454570696) (lf 860290892316508172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139105067245789) (lf 1098999263142862940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 113262784806990) (lf 9002983988851651575868) (lf 12550627467)) (node (lf 1728707) (lf 117655261069358) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764448) (lf 105015977410596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293453) (lf 9002902897670079692812) (lf 3293453) (lf 3293453))) (node (node (lf 6510092321) (lf 138546786975760) (lf 9003002018643323879512) (lf 6510092321)) (node (lf 5033730061) (lf 9150512902146787754038) (lf 5033730061) (lf 5033730061)) (node (lf 16040960235) (lf 882803389875388466) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 7748515297854340235284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490135173) (lf 113262784528400) (lf 134148204068900) (lf 13490135173)) (node (lf 64325524332597) (lf 810731503327019032) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 1099000917913403462) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6641530511650192507012) (lf 878304194132918326) (lf 990899676335603768) (lf 6641530511650192507012)) (node (lf 9224227824150619963546) (lf 9150404801462079504412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 990896930777956364) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 7453151215494289850380) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 119857707090010) (lf 945863680867319876) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 837768491032854580) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 12818645028) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 8707854071681992327180) (lf 3490079) (lf 3490079))) (node (node (lf 30239724199943) (lf 100063074762768) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717255) (lf 1135009369000771642) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 107758515421240) (lf 16980484325) (lf 16980484325)) (node (lf 3490139) (lf 8117513229723985657876) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 97863514603556) (lf 155659)) (node (lf 1941693) (lf 1135017065582231568) (lf 1941693) (lf 1941693)) (node (lf 598033) (lf 1117005965339246656) (lf 598033) (lf 598033)) (node (lf 16443662515) (lf 909830485197799484) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 927831143637172248) (lf 1062960569982205990) (lf 1155085)) (node (lf 31339772796951) (lf 981868287690801176) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401673) (lf 9298276025712291807322) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 1004423677276291154) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 1008908582051905594) (lf 1062968266563715128) (lf 1253401)) (node (lf 16980091067) (lf 9298059818845317169180) (lf 16980091067) (lf 16980091067)) (node (lf 761885) (lf 1004406080929234964) (lf 761885) (lf 761885)) (node (lf 2023663) (lf 801717703244398604) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 83567178874896) (lf 8707854103567829532742) (lf 221199)) (node (lf 7047028807) (lf 963869283820683316) (lf 7047028807) (lf 7047028807)) (node (lf 7852564549) (lf 115461539381286) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 6936741465019331723284) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1062952873400696868) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 1117015860944044048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 7896134315027861192776) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 909834883244310596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422740499) (lf 927831143905607708) (lf 97863514652722) (lf 3422740499)) (node (lf 31339772813337) (lf 9298086838244058185752) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426767385) (lf 666609717040283660) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558077) (lf 1062968266563772504) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 972865490711134356) (lf 136352529055808) (lf 7969885255928744820796) (lf 972865490711134356)) (node (lf 11806492703664705601592) (lf 100059853537326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778319) (lf 1062954525352886292) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 8707709956493916209164) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 1008892084880637968) (lf 9003074068540780544074) (lf 1826967)) (node (lf 129206509461643) (lf 981884780365217846) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205487820872) (lf 891817740988891178) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473729) (lf 1098959680723943444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 107212852920336) (lf 1062960569982205988) (lf 4764852231)) (node (lf 33538930286643) (lf 83567179055128) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852417045) (lf 9298167929425630068808) (lf 7852417045) (lf 7852417045)) (node (lf 7986667575) (lf 1062972120760156228) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 819754099167117364) (lf 1098976173398753330) (lf 1946361877)) (node (lf 33539064422427) (lf 1008892084880785436) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454455960) (lf 891817738975625228) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 141304224719069) (lf 129757338239080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 981902377450422358) (lf 7969885260326791331908) (lf 1286173)) (node (lf 565253) (lf 1117015860944044078) (lf 565253) (lf 565253)) (node (lf 843877) (lf 107758515421220) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 909804097522712588) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 900818886352863248) (lf 1062970465587101788) (lf 1335331)) (node (lf 761925) (lf 981884781841825846) (lf 761925) (lf 761925)) (node (lf 16040943819) (lf 972882534818578482) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 8707745989688981749780) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 119859854393360) (lf 103358120001574) (lf 1138699)) (node (lf 33538661720085) (lf 7379517368183718068248) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215052822) (lf 1117005965339525198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621024313) (lf 1004421477716131914) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 810733704834072708) (lf 927848737836482614) (lf 909835981346619448) (lf 810733704834072708)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 76972794044428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 666609717644263436) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 972885278631592004) (lf 121506840682645)) (node (lf 118211393167559) (lf 837768494254080052) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 134153237332004) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 9003074034455920082956) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912192639614982) (lf 102262098051088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 9298059835337991585850) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 115461539381304) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 8117540251321749930004) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 107756703383588) (lf 1138821)) (node (lf 25841409253391) (lf 113257214492688) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096329) (lf 117655261069376) (lf 7584096329) (lf 7584096329)) (node (lf 16846315699) (lf 972882535489667132) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 1098997064119549990) (lf 10537246853)) (node (lf 30239992635415) (lf 1134990677303099416) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 105012756471820) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 1062964973599031378) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330573015638421454868) (lf 1135009371618508858) (lf 1098999263142838328) (lf 10330573015638421454868)) (node (lf 139100905971869) (lf 927827292662120476) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 891789696731381772) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 981868287690473488) (lf 8117513259410799607882) (lf 86441664369572614215221262)) (node (lf 57730333745221) (lf 1008905280094470196) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 120959097602086) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 7305712375291212873748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 945863679390810148) (lf 2483134469)) (node (lf 102816485367955) (lf 702645107840745496) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 9298086864632337252424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664461493) (lf 1004418178778546244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 7748479285549995622450) (lf 10134659219)) (node (lf 66524279136281) (lf 9150548914451132366872) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 122604942032908) (lf 123709622509721) (lf 123709622509721)) (node (lf 68726792364093) (lf 1099000919121363032) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 1008916278633300040) (lf 909830485801779260) (lf 3959644179)) (node (lf 1597507) (lf 1116992771199516718) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 1099000914557960212) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 7748515293456293724172) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 102258474074128) (lf 9002984000946279481426) (lf 2214830097)) (node (lf 1053962173196812426) (lf 1135007169977516086) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860044872) (lf 105014769811498) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162439) (lf 7748479269057321205780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 100066497314832) (lf 1098993765584617508) (lf 1237127)) (node (lf 33538661834789) (lf 1008889885857529880) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852466245) (lf 8043744299713359953998) (lf 7852466245) (lf 7852466245)) (node (lf 16712130743) (lf 909835982755938374) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 963869287243235380) (lf 990895278289027128) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 810733699129049116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 909804096918732812) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 1099008059235991647) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85835946946058649289785356) (lf 117658683834454) (lf 7748542345840383574084) (lf 85835946946058649289785356)) (node (lf 1026930679425286276) (lf 6863008549512073887796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942183) (lf 122609103093796) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 8117513225325939146764) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 1008905279020367888) (lf 417827) (lf 417827)) (node (lf 761869) (lf 1116992771199991862) (lf 761869) (lf 761869)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 8707754996888236507156) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885902347) (lf 13087146000) (lf 134148203675686) (lf 2885902347)) (node (lf 93091568025198314593222676) (lf 8264961083723387158552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 9150566962934502342742) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 111057654505546) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 972888576092618808) (lf 5838675991)) (node (lf 68723570860061) (lf 927827290380304412) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321755) (lf 1062972117002059788) (lf 6510321755) (lf 6510321755)) (node (lf 974943) (lf 846753699786424332) (lf 974943) (lf 974943))) (node (node (lf 121508719730837) (lf 1117015865977405536) (lf 9003002007648207601732) (lf 121508719730837)) (node (lf 127008023109831) (lf 1008905279020466228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 122607492284454) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 882786895388770324) (lf 3162407) (lf 3162407))) (node (node (lf 10994520702000933650442) (lf 117653516058640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 1135009369001164858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 122610042732600) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539297) (lf 8707854076080038838292) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 120952453529636) (lf 1138823)) (node (lf 11142328850567594852366) (lf 117655261069328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1117012562409111616) (lf 1728595) (lf 1728595)) (node (lf 8121131123) (lf 103361073111100) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892706443) (lf 1116999920173121560) (lf 972870983906426922) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 8265042148516679974936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 12818571320) (lf 8120967257) (lf 8120967257)) (node (lf 16980598971) (lf 1098993765584724050) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573028833030774804) (lf 113260637044800) (lf 7305793462074738245692) (lf 10330573028833030774804)) (node (lf 532543) (lf 9150548916650155622428) (lf 532543) (lf 532543)) (node (lf 123160135155868) (lf 972882532805312532) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067553) (lf 990868890009927692) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 1134990677302771728) (lf 972888577166475338) (lf 1564833)) (node (lf 14564270279) (lf 837769590544482358) (lf 14564270279) (lf 14564270279)) (node (lf 7047274567) (lf 129749620613158) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 9002812830075578630164) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 1062957271447273508) (lf 4630814725)) (node (lf 133602945163411) (lf 702645109048705048) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973368901) (lf 9150548940839411433544) (lf 5973368901) (lf 5973368901)) (node (lf 1117027414004498612) (lf 990899682979577924) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013723795) (lf 89620667564060) (lf 9002857882564526833714) (lf 12013723795)) (node (lf 66524816023577) (lf 9150566928849641881624) (lf 66524816023577) (lf 66524816023577)) (node (lf 136904298930377) (lf 860285394758287372) (lf 136904298930377) (lf 136904298930377)) (node (lf 114852675792889672121417788) (lf 1062970471157170268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 1135017068199903304) (lf 8707809062073997606972) (lf 12550643867)) (node (lf 680003) (lf 963880277192015918) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 105015306240036) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 8707745985290935238668) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 119852807602192) (lf 1098993765584797778) (lf 4362346521)) (node (lf 893003) (lf 900819988549009462) (lf 893003) (lf 893003)) (node (lf 7315742763) (lf 860290894866645042) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 8707709960891962720276) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253511) (lf 10939269136) (lf 1098997064119549988) (lf 1253511)) (node (lf 64324987412517) (lf 810731500105793560) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241689621) (lf 9298122896727891165262) (lf 6241689621) (lf 6241689621)) (node (lf 16577781943) (lf 1004423676470984774) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 1135006073083625524) (lf 891820483057057848) (lf 86321931657349)) (node (lf 138001260109979) (lf 810733702350274588) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 1004418175020449804) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 6567707499954620760076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663780156267462668) (lf 1135024764781297750) (lf 8707773037675025088580) (lf 85837127663780156267462668)) (node (lf 56630151028807) (lf 8264961099116549947444) (lf 56630151028807) (lf 56630151028807)) (node (lf 106994141370981130044981282) (lf 118760074313764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 972854492306014220) (lf 3440925) (lf 3440925))) (node (node (lf 1315106070263537698) (lf 100059853537296) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7315431437) (lf 963872580610555962) (lf 7315431437) (lf 7315431437)) (node (lf 7584194661) (lf 1099000916571226162) (lf 7584194661) (lf 7584194661)) (node (lf 3178841) (lf 909808495569223700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11476770955) (lf 138551552344080) (lf 945863679390810150) (lf 11476770955)) (node (lf 134702859460757) (lf 837753097870065688) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1117010363386036310) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554777) (lf 1062972121162809418) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282175639) (lf 1116999922186387510) (lf 1098989367538040888) (lf 12282175639)) (node (lf 68723570810909) (lf 1116978477548437532) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869853) (lf 105013292859412) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 972854491231846412) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 138549404860528) (lf 7748542346939895201862) (lf 8117414157133615939732)) (node (lf 8486430125394151096454) (lf 7600959377255090946100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 103360468844582) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 990873288056274964) (lf 3162411) (lf 3162411))) (node (node (lf 15772115115) (lf 136347495432208) (lf 15772115115) (lf 15772115115)) (node (lf 647185) (lf 1008916274136809536) (lf 647185) (lf 647185)) (node (lf 1990771) (lf 129755190755384) (lf 1990771) (lf 1990771)) (node (lf 3342691) (lf 9003074038853966594068) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 909824986230177828) (lf 155653)) (node (lf 1941675) (lf 1008916274136809488) (lf 1941675) (lf 1941675)) (node (lf 7583948817) (lf 981897974504865856) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 882810542942093372) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 89620398735384) (lf 972886377069330470) (lf 13624369291)) (node (lf 134153036538004) (lf 900803493190172696) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798001593970114710) (lf 9298167939321234718810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437720) (lf 1004421478253002834) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 1098993765584617528) (lf 14429642887)) (node (lf 103916399665309) (lf 8265042150715703230492) (lf 103916399665309) (lf 103916399665309)) (node (lf 8389402717) (lf 122605479067668) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 945832893064986636) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 810731499300257808) (lf 8117540278809540624454) (lf 270359)) (node (lf 48933166964805) (lf 927840486801653812) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 122608834625574) (lf 7852630117) (lf 7852630117)) (node (lf 3522863) (lf 972858889278373908) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3187075) (lf 945859281344233508) (lf 1335435)) (node (lf 92484965266054652776169490) (lf 1117012562409111568) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7718199315) (lf 136347495825472) (lf 7718199315) (lf 7718199315)) (node (lf 112434676557187077582389300) (lf 891820484734795844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 878301993364799516) (lf 882803388063350834) (lf 1204243)) (node (lf 1107989974220161174) (lf 8265069170114444247064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769417) (lf 12818645087) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 118754235899992) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307817394325) (lf 10939662400) (lf 882808888037507132) (lf 119307817394325)) (node (lf 1564855) (lf 1134992876326748188) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 7453331359479384997900) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 900805692213133328) (lf 9003002010946742485066) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 900819985864589366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 882810541734133802) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 990873288056438804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 89620398407696) (lf 1098987168514752548) (lf 13221601413)) (node (lf 8929061900174174208146) (lf 9150287705672744402968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241804309) (lf 9298140907827865796680) (lf 6241804309) (lf 6241804309)) (node (lf 8121147447) (lf 122608700686404) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 123158389325870) (lf 9002920932959310135346) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9298275989428408090648) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 882810539720867852) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139105067245757) (lf 1099000919389798492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 1117005970372755534) (lf 9003002003250161090620) (lf 14698111115)) (node (lf 1613893) (lf 1135024762163740718) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 103360468844580) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 7748542315054057996300) (lf 3375377) (lf 3375377))) (node (node (lf 10805813401) (lf 819754091852234768) (lf 1062968266563846232) (lf 10805813401)) (node (lf 7315628107) (lf 8043744286519220420662) (lf 7315628107) (lf 7315628107)) (node (lf 16846266603) (lf 1004410480989077554) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 7969876226739257507860) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1646725) (lf 117658683621392) (lf 1099008059235991588) (lf 1646725)) (node (lf 31339638464533) (lf 9150395792063801491480) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1008919573745631310) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 945866978798223434) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 702645114753925252) (lf 100066497396790) (lf 107759119401016) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 837755296893321244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 990868890211549196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 119859854573658) (lf 8707809066472044118084) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 7379535397975390371892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 129755190755364) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 9003001976861882023948) (lf 3522847) (lf 3522847))) (node (node (lf 56628540203047) (lf 1116992771199516688) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 8043681238323460374586) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371817700) (lf 122608700391480) (lf 138554371817700) (lf 138554371817700)) (node (lf 3539291) (lf 945837292588253204) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 1062947375842476068) (lf 548883)) (node (lf 1941645) (lf 963883575726948368) (lf 1941645) (lf 1941645)) (node (lf 925793) (lf 1135020364117164096) (lf 925793) (lf 925793)) (node (lf 16577880275) (lf 1004413780195098684) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946296333) (lf 927848735823216664) (lf 1062964968028782630) (lf 1946296333)) (node (lf 65424767508531) (lf 1008889885857677336) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901719) (lf 1117015860944175200) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 115461539561554) (lf 8389615707) (lf 8389615707))) (node (node (lf 31338296188949) (lf 1008913531397734458) (lf 1098997064119550008) (lf 31338296188949)) (node (lf 139100906021021) (lf 7896134290838605381660) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369885) (lf 882810540257738772) (lf 8389369885) (lf 8389369885)) (node (lf 2023647) (lf 6936777489418304241676) (lf 2023647) (lf 2023647))) (node (node (lf 516123) (lf 900803493189845008) (lf 1098987168515031110) (lf 516123)) (node (lf 57730333745223) (lf 9298122882434240004148) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 122609640030246) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 801722101290909716) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 1098981670956531748) (lf 7158066364012550996100)) (node (lf 102816619602099) (lf 1135030259721961488) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361344659) (lf 8043708267617806041160) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 1004413780731969604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 927848736091652124) (lf 1062947375842525234) (lf 3422773267)) (node (lf 66524279136309) (lf 8043744270026546003992) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 1004384090159480844) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 68727329366109) (lf 1062972122102333528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 138549404860480) (lf 891816087292264508) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 900819985864507438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843423) (lf 1062930883168428052) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 9002857861673805905932) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 85769423388688) (lf 8117540285406610391122) (lf 1564815)) (node (lf 1053962173398212802) (lf 1008906378532094006) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044900) (lf 909820589593149482) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 7231970434992514236436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 10939121680) (lf 972892974139195428) (lf 2617434119)) (node (lf 31339638579237) (lf 900803493190025240) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853509) (lf 1117002666804641864) (lf 6241853509) (lf 6241853509)) (node (lf 16712130803) (lf 1098986074036666436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677893637) (lf 837768497676632116) (lf 9003074055346641010738) (lf 1677893637)) (node (lf 32439015923739) (lf 85769423536156) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 891789698409218060) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 134153237332072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 891820485338775620) (lf 18143888187405)) (node (lf 125357748953282) (lf 136347495825454) (lf 125357748953282) (lf 125357748953282)) (node (lf 876645) (lf 122608700391460) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 8707773006888699510796) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 927840484519739408) (lf 1098999263142936668) (lf 303139)) (node (lf 892997) (lf 9150566945342316298294) (lf 892997) (lf 892997)) (node (lf 16040943787) (lf 990896933328093234) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 9002893894868871446548) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1812045835) (lf 123156241842192) (lf 107756703383590) (lf 1812045835)) (node (lf 64325524299813) (lf 7600878297068635340824) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038389123694614) (lf 9298276019115222040654) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 990902975072010314) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810733705035423876) (lf 963870386754863158) (lf 972886377069330488) (lf 810733705035423876)) (node (lf 68723839311931) (lf 837755300114546716) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 122604942589964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 9002677717688710758412) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682637) (lf 123156241973344) (lf 8707836088069808390212) (lf 121506840682637)) (node (lf 127007486189767) (lf 9297996781644673400884) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 134155384815652) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 801722100888141844) (lf 3260709) (lf 3260709))) (node (node (lf 1400875) (lf 1135009369000722448) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 8043744288718243676218) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 122609640030264) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 972858890352525332) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 111055640920100) (lf 1204357)) (node (lf 61026049810471) (lf 1117005965339246608) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510157841) (lf 1117010363385823296) (lf 6510157841) (lf 6510157841)) (node (lf 16309182643) (lf 990896933999181884) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771370446980) (lf 1008913529116033048) (lf 1099008059235991590) (lf 85771370446980)) (node (lf 65424633258023) (lf 7600959361861928157208) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 105013293342740) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599027) (lf 1062964968028889170) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 1135009369000796218) (lf 129749620686904) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 8043744272225569259548) (lf 16980091037) (lf 16980091037)) (node (lf 139103053766813) (lf 909808494965243924) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 909804095509299212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 1008889885857349648) (lf 945866979402203210) (lf 1319067)) (node (lf 7047159881) (lf 9298167918430513791028) (lf 7047159881) (lf 7047159881)) (node (lf 16443547845) (lf 122610311200806) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 7969795161945964691476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 972885277557686308) (lf 4630618117)) (node (lf 133603213615283) (lf 6641530511643681980440) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 8043744296414825070664) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 972885284470063172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 7969840214434912895026) (lf 10403094675)) (node (lf 35737953542169) (lf 9298122867041077215256) (lf 35737953542169) (lf 35737953542169)) (node (lf 136903762043081) (lf 105012756004876) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419804) (lf 120959097700444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1008916280780783688) (lf 8707773033276978577468) (lf 6107389979)) (node (lf 565315) (lf 102262098051118) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 12818104356) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7969876222341210996748) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 4295344144) (lf 8707854110164899299410) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 7896107283534492270646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860028488) (lf 1062972119015325738) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211591) (lf 7969840197942238478356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 107214597963792) (lf 990910671452045348) (lf 1630343)) (node (lf 33538661834773) (lf 83570400280600) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973254165) (lf 8265105228598277226574) (lf 5973254165) (lf 5973254165)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 103361072824376) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 7379508363183486566428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1004413776973873164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 1099008066416705644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127537679366701088780) (lf 117660831318102) (lf 7969903274725300846660) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 819754092523339828) (lf 125357547602052) (lf 125357547602052)) (node (lf 942187) (lf 115461539381284) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 945832894541742092) (lf 3490073) (lf 3490073))) (node (node (lf 1400995) (lf 98963563118608) (lf 1400995) (lf 1400995)) (node (lf 892941) (lf 9298276005921082507318) (lf 892941) (lf 892941)) (node (lf 9224444023324234301610) (lf 1062947375842844722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408215) (lf 9002902902068126203924) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 136350381572112) (lf 882808885621522470) (lf 5033517067)) (node (lf 103915996995733) (lf 819738702581776408) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 9298140915524447191126) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 122609103339594) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 100066497790006) (lf 990902974870536248) (lf 5838921751)) (node (lf 35738221977629) (lf 963856087936139292) (lf 35738221977629) (lf 35738221977629)) (node (lf 761947) (lf 1098983321835044876) (lf 761947) (lf 761947)) (node (lf 909407) (lf 882782497342259212) (lf 909407) (lf 909407))) (node (node (lf 121508719730829) (lf 1135030264486920288) (lf 1062957271447568452) (lf 121508719730829)) (node (lf 118211393151111) (lf 98963563216948) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 12818251814) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 891794094777729044) (lf 3211559) (lf 3211559))) (node (node (lf 10994736874783047434250) (lf 119852807749648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 647241) (lf 927851479636181056) (lf 647241) (lf 647241)) (node (lf 70926084186217) (lf 120959097602104) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162467) (lf 9003001981259928535060) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 6979780644) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1117010363385823248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 1135026961187029056) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1062954528037240892) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706439) (lf 1134996726496591896) (lf 93465468141610) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 900803495874592792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 107764958093380) (lf 6510288921) (lf 6510288921)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893333) (lf 117658683621440) (lf 7453367414664683094076) (lf 10268893333)) (node (lf 516155) (lf 8265123215508996046876) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 972858889748545556) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 76972793724940) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 85764994203664) (lf 8707836091368343273546) (lf 1826977)) (node (lf 14564270277) (lf 7379535399074901999670) (lf 14564270277) (lf 14564270277)) (node (lf 7047274535) (lf 129757338239014) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 846758097833099284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3473791) (lf 1098986069003108388) (lf 1155205)) (node (lf 133603213598867) (lf 7379400274593406222360) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852466259) (lf 9298122893429356281928) (lf 7852466259) (lf 7852466259)) (node (lf 1135041812513980596) (lf 990899676537126980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 107212853608476) (lf 7969876243231931924530) (lf 14161207443)) (node (lf 11511056563710617616408) (lf 9298140881439586730008) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622395033) (lf 1004400582834143244) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852565098911132447113276) (lf 1062970465587028060) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 1135017070347386952) (lf 9002956967253887303740) (lf 14698127515)) (node (lf 1614019) (lf 1008916274136809518) (lf 1614019) (lf 1614019)) (node (lf 123709890961569) (lf 122607492284452) (lf 123709890961569) (lf 123709890961569)) (node (lf 3318163) (lf 9002893890470824935436) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 123151745138704) (lf 9003074072938827055186) (lf 6509830169)) (node (lf 614413) (lf 9150485880549023481910) (lf 614413) (lf 614413)) (node (lf 7449960491) (lf 846774592856358962) (lf 7449960491) (lf 7449960491)) (node (lf 3162443) (lf 9002857866071852417044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490135175) (lf 13086752784) (lf 1062970465587003428) (lf 13490135175)) (node (lf 64324987412501) (lf 7379508360984463310872) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852498965) (lf 8265123242996786741326) (lf 7852498965) (lf 7852498965)) (node (lf 16577650871) (lf 108858631249990) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 1135006070465912884) (lf 909834881834975288) (lf 99516339658901)) (node (lf 7010609527555859234970) (lf 9297969746852769595420) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 972882532268441612) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 666609714423037964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736230924) (lf 1135024766928781398) (lf 9002920942854914785348) (lf 85837127663781805736230924)) (node (lf 43435608825863) (lf 819754095744565300) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892581) (lf 120959097602084) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8707836057283482812428) (lf 3490077) (lf 3490077))) (node (node (lf 1315106069256880132) (lf 900819985864507408) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315628045) (lf 1008908577555349562) (lf 7315628045) (lf 7315628045)) (node (lf 8389533805) (lf 103360468844600) (lf 8389533805) (lf 8389533805)) (node (lf 3359067) (lf 8707773011286746021908) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624254603) (lf 819744752580083736) (lf 972885277557686310) (lf 13624254603)) (node (lf 103366241173652) (lf 7379535382582227583000) (lf 103366241173652) (lf 103366241173652)) (node (lf 9076798002144061571270) (lf 1135024762163953750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 1098989367538212938) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429659287) (lf 1135007172595253302) (lf 972892974139195448) (lf 14429659287)) (node (lf 11658630518499585720348) (lf 1134992876326354972) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 68725718605853) (lf 122605478903828) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 1062926485121433612) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 138551552344176) (lf 8707773038774536716358) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 8043681235024925491252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 107764957872166) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 81370840072212) (lf 3244331) (lf 3244331))) (node (node (lf 15771984011) (lf 138546787123216) (lf 15771984011) (lf 15771984011)) (node (lf 7583948873) (lf 109958679560256) (lf 7583948873) (lf 7583948873)) (node (lf 7852679251) (lf 129749620613176) (lf 7852679251) (lf 7852679251)) (node (lf 3178857) (lf 107756703236132) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 945853783786012708) (lf 90119)) (node (lf 15906201741) (lf 109958679560208) (lf 15906201741) (lf 15906201741)) (node (lf 794697) (lf 1008919572671742016) (lf 794697) (lf 794697)) (node (lf 16846332147) (lf 882808887433527356) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 107212584779800) (lf 1062958370958917670) (lf 13624500363)) (node (lf 1499191) (lf 927825091357048856) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1117012562409291866) (lf 1777753) (lf 1777753)) (node (lf 140754200477912) (lf 990907379560972370) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 990910671452045368) (lf 14429905047)) (node (lf 139100906021045) (lf 900805694897848348) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321693) (lf 860290892853379092) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 1062926485121449996) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 819738698689216528) (lf 972886378143219782) (lf 778273)) (node (lf 57729259987013) (lf 8043744285419708792884) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 111063492804646) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 1062930883167961108) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3219847) (lf 972880879511109668) (lf 1597579)) (node (lf 92487031319406406334308386) (lf 1135026961187029008) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222074355730) (lf 138546787516480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 1004411581708681284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 972875381952938034) (lf 3422724115)) (node (lf 135252682399894) (lf 927825093638864920) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332287234073) (lf 129755190755423) (lf 53332287234073) (lf 53332287234073)) (node (lf 9298289549712696230074) (lf 122610042863704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563877013) (lf 13087146048) (lf 8707746011679214305340) (lf 14563877013)) (node (lf 70922862567481) (lf 819754091852234798) (lf 70922862567481) (lf 70922862567481)) (node (lf 778331) (lf 81370840555540) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 7969840193544191967244) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 927827290380009488) (lf 1062960569982451786) (lf 1237135)) (node (lf 129207314800843) (lf 927841584031465526) (lf 129207314800843) (lf 129207314800843)) (node (lf 135255904018630) (lf 882798991828877354) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408193) (lf 81370840236052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 107212584452112) (lf 972888576092618788) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 9297861658262689251352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852417093) (lf 1008916275210747976) (lf 7852417093) (lf 7852417093)) (node (lf 7986896951) (lf 1062957277017636932) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 10939662382) (lf 9002983983354093436978) (lf 1220629)) (node (lf 33539064487979) (lf 819740897712652316) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570648) (lf 882782499154460684) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139105067180253) (lf 129755190755432) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 1135020366734786638) (lf 1062952873401057340) (lf 14698373275)) (node (lf 598085) (lf 119854284357678) (lf 598085) (lf 598085)) (node (lf 1153045214564941984) (lf 122608163455012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 7969903243938975268876) (lf 3457297) (lf 3457297))) (node (node (lf 15100813469) (lf 837768490630152208) (lf 1098997064119681112) (lf 15100813469)) (node (lf 6241738765) (lf 963870383332311094) (lf 6241738765) (lf 6241738765)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 8117450179329202356244) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1646745) (lf 117660831105040) (lf 846774590507466790) (lf 1646745)) (node (lf 64325255864357) (lf 6863008534118911098904) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 9150593980134220103758) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077753) (lf 1004418179181199434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810733705035423890) (lf 107214598045750) (lf 1062957271447273528) (lf 810733705035423890)) (node (lf 1548349) (lf 7379535384781250838556) (lf 1548349) (lf 1548349)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 7969660049559096819724) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 1117012567442522202) (lf 9002956971651933814852) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 7896044232040197341236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 129749620613156) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1062926485121990668) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912193109418018) (lf 102258876825616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405532717199) (lf 900822187572265018) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 108858027065400) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 8707809040083765051412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1098976173398310948) (lf 77978150488493595035746308)) (node (lf 15906349197) (lf 981897974504865808) (lf 15906349197) (lf 15906349197)) (node (lf 794641) (lf 981902372551442496) (lf 794641) (lf 794641)) (node (lf 16577880243) (lf 945860937725395004) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 963859940656201752) (lf 118754235842598) (lf 9887580933094851559428)) (node (lf 31339772698647) (lf 83570400428056) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 1135030259722092640) (lf 5973401625) (lf 5973401625)) (node (lf 8389615675) (lf 115455701016658) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 102265521045562) (lf 120953259130936) (lf 48932092846101)) (node (lf 12685058205) (lf 8043708243428550230044) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 882786897200971796) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 9002812825677532119052) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 927825091356721168) (lf 9003074066341757288518) (lf 778267)) (node (lf 5973286981) (lf 8265123228703135580212) (lf 5973286981) (lf 5973286981)) (node (lf 6778560549) (lf 118760074313766) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 6936777493816350752788) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1089541) (lf 3441021) (lf 891820483057057828) (lf 1089541)) (node (lf 100617462112403) (lf 136347495825424) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 8265069196502723313736) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028021) (lf 945863686705791044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570256915) (lf 963859940924637212) (lf 1098976173398360114) (lf 5570256915)) (node (lf 35737953558553) (lf 8265105198911463276568) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509769) (lf 105012755988492) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329366077) (lf 1098997069152944216) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 927851487487967304) (lf 7969903270327254335548) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1008906378532012078) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827035) (lf 1062972117538930708) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 7305793435686459179020) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 1134992876326060048) (lf 972892975212986450) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 100063074844726) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282160193960349040712) (lf 1004413778987139114) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 7305757411287486660628) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 98966985670672) (lf 990907372917112868) (lf 4765048839)) (node (lf 31339638579221) (lf 963853888912736280) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852499033) (lf 1135017065582559304) (lf 7852499033) (lf 7852499033)) (node (lf 16712130791) (lf 1098986069003329604) (lf 16712130791) (lf 16712130791))) (node (node (lf 3556974613) (lf 878304193998700596) (lf 882808885621522488) (lf 3556974613)) (node (lf 67623924949035) (lf 6715425576528734748700) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278219) (lf 1004411577950584844) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 134155384815720) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537319477261) (lf 1008923975214694486) (lf 8707755023276515573828) (lf 33537319477261)) (node (lf 109964384813188) (lf 138546787516462) (lf 109964384813188) (lf 109964384813188)) (node (lf 942181) (lf 111063492804644) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 9002920912068589207564) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 963869282075574288) (lf 9003074078436385194076) (lf 319523)) (node (lf 565261) (lf 1008906379606097974) (lf 565261) (lf 565261)) (node (lf 16846250187) (lf 1004423675128807474) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 7969885233938512265236) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2885787659) (lf 123158389325840) (lf 118753161838630) (lf 2885787659)) (node (lf 64325524299797) (lf 7896026202248525037592) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 8265123247394833252438) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 1004423676739420234) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 963877534855512118) (lf 108858631045176) (lf 1237015)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 1062954524816015372) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 801717702841630732) (lf 1007711) (lf 1007711))) (node (node (lf 103914386137229) (lf 123158389456992) (lf 9002983993249698086980) (lf 103914386137229)) (node (lf 113812943986823) (lf 900818886352961588) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 105014769303590) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 81367618846740) (lf 3309861) (lf 3309861))) (node (node (lf 32438747488267) (lf 109955995140112) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 981886980865081402) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 118760074313784) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 8707836061681529323540) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 115454224302116) (lf 1335429)) (node (lf 61026049810447) (lf 981902372551442448) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583899665) (lf 1008926169741606976) (lf 7583899665) (lf 7583899665)) (node (lf 9224480056519836713138) (lf 990895278490615868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 107212585173016) (lf 846770192461004842) (lf 1171471)) (node (lf 65424633258007) (lf 7896107267041817853976) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882073) (lf 12818571302) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 1062972121699680338) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573028832560988180) (lf 1135014320964337722) (lf 134148204068920) (lf 10330573028832560988180)) (node (lf 1135011022429913244) (lf 8265105201110486532124) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 139103322218653) (lf 1004413777510744084) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 945832893065134092) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 83570400100368) (lf 9002956974950468698186) (lf 1319063)) (node (lf 119310502125765) (lf 1116991671688364084) (lf 119310502125765) (lf 119310502125765)) (node (lf 134156258156740) (lf 12818645030) (lf 134156258156740) (lf 134156258156740)) (node (lf 3211577) (lf 801722104512135188) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 990899676335603748) (lf 2483200005)) (node (lf 102816619585683) (lf 6715317487938654404632) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 8265105225299742343240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 972885278027612228) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 8117414167024857743410) (lf 12013707411)) (node (lf 66524816023605) (lf 8265123213309972791320) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441666201) (lf 122604942049292) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658419772) (lf 120953259155548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 109964249923656) (lf 7969939299124273365052) (lf 10537361555)) (node (lf 581699) (lf 7516717102) (lf 581699) (lf 581699)) (node (lf 6510321753) (lf 14965588004) (lf 6510321753) (lf 6510321753)) (node (lf 3219847) (lf 8117450174931155845132) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 109955994992656) (lf 9003002015344788996178) (lf 6509830173)) (node (lf 614469) (lf 8043681236124437119030) (lf 614469) (lf 614469)) (node (lf 1925227) (lf 97862910672946) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 8117414150532183326740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 102265520603152) (lf 118754235842596) (lf 13355835527)) (node (lf 64325524299827) (lf 1116976278525034520) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852466197) (lf 963883577471844430) (lf 7852466197) (lf 7852466197)) (node (lf 16577880247) (lf 972886377539240006) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516071190675) (lf 98966986162228) (lf 1062952873400696888) (lf 99516071190675)) (node (lf 102816351084699) (lf 7896017197248293535772) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 945860934504169484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 666609713080860684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 1117010366271782998) (lf 8117477227315245695044) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 7379517383576880857140) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 115455096930340) (lf 942147) (lf 942147)) (node (lf 3375389) (lf 9002956940865608237068) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 1116991671687872528) (lf 1466531) (lf 1466531)) (node (lf 7315628101) (lf 900822184887844922) (lf 7315628101) (lf 7315628101)) (node (lf 1941613) (lf 1062972119552196658) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 7969903248337021779988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 136352529055760) (lf 891820483057057830) (lf 9597722763)) (node (lf 134702859460787) (lf 9150404799263056248856) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441649815) (lf 1008923971792142422) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 1062960575552520266) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893331) (lf 107214598438966) (lf 111057654333496) (lf 10268893331)) (node (lf 68723839311925) (lf 1008892084880932892) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369947) (lf 1098955282677751820) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 909804095509135372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 136350381572208) (lf 1098986069003403332) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 1116991671687970868) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 14965735462) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 945837291111481364) (lf 3309863) (lf 3309863))) (node (node (lf 10994736881380117200906) (lf 123151745286160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794703) (lf 963880277192015936) (lf 794703) (lf 794703)) (node (lf 7584194665) (lf 12818645048) (lf 7584194665) (lf 7584194665)) (node (lf 3195235) (lf 1062930883168501780) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 129749620293668) (lf 1335431)) (node (lf 1466419) (lf 1135024762163740688) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 123152819290176) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867061) (lf 1062952873400983612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113259295359110) (lf 1135014318682636312) (lf 7969876238833885413418) (lf 113259295359110)) (node (lf 135801968418967) (lf 9150485864056349065240) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 111063492976714) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 990910678095855704) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280507029) (lf 117660831105088) (lf 7748515319844572790844) (lf 119307280507029)) (node (lf 516151) (lf 981870488190664732) (lf 516151) (lf 516151)) (node (lf 138553297944732) (lf 1004421474092253204) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 1062926485121597452) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 810733698323546128) (lf 9002983996548232970314) (lf 1269911)) (node (lf 118760746303684) (lf 837769593765707830) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798631) (lf 134153237332006) (lf 7986798631) (lf 7986798631)) (node (lf 3440955) (lf 882786895388934164) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3506559) (lf 945864778902454308) (lf 1220741)) (node (lf 6863008549520194945170) (lf 7895909108658213191704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973368853) (lf 8265123239698251857992) (lf 5973368853) (lf 5973368853)) (node (lf 1135043461982748852) (lf 1004423676336767044) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 9002893911361545863218) (lf 12013756563)) (node (lf 11511308769138242404404) (lf 1008889886931681304) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 136904298930329) (lf 105012756152332) (lf 136904298930329) (lf 136904298930329)) (node (lf 114852675792886373586534460) (lf 1062972122370768988) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 8117540273311982485564) (lf 12550627475)) (node (lf 1630403) (lf 109958679560238) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 12818251812) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326211) (lf 7748524300655548481548) (lf 3326211) (lf 3326211))) (node (node (lf 4362346513) (lf 7516569616) (lf 990910672257384536) (lf 4362346513)) (node (lf 6241738821) (lf 7896134305132256542774) (lf 6241738821) (lf 6241738821)) (node (lf 8255266859) (lf 1004406082942500914) (lf 8255266859) (lf 8255266859)) (node (lf 3244363) (lf 7305793440084505690132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1646727) (lf 109962102112272) (lf 1098999263142838308) (lf 1646727)) (node (lf 33538930286629) (lf 7896017195049270280216) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852302357) (lf 981897975981359182) (lf 7852302357) (lf 7852302357)) (node (lf 9150697582724241866934) (lf 122608834904134) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190661) (lf 1135014320561684532) (lf 945863679390810168) (lf 99516071190661)) (node (lf 9224227824150620029098) (lf 6863008536317934354460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 972854491702034444) (lf 138003542139083) (lf 138003542139083)) (node (lf 9335178535360133824700) (lf 6936642381429482881036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86322065875085) (lf 1008926174237950042) (lf 7969939303522319876164) (lf 86322065875085)) (node (lf 56630687899719) (lf 9150404814656219037748) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925349) (lf 120952655151140) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 9002983962463372509196) (lf 3522845) (lf 3522845))) (node (node (lf 10773348927598900822020) (lf 927841584031383568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 102262098100282) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 122608163455032) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391835) (lf 9002920916466635718676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476787339) (lf 878301993096364056) (lf 107759119400998) (lf 11476787339)) (node (lf 134153036538034) (lf 8043618169236979400728) (lf 134153036538034) (lf 134153036538034)) (node (lf 8191327264458147414166) (lf 9298276023513268551766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 1099000918181838922) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 990907372917112888) (lf 12282159251)) (node (lf 11658900736126696767540) (lf 7600959364060951412764) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 794717) (lf 105013292875796) (lf 794717) (lf 794717)) (node (lf 2105567) (lf 1098955282677268492) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 1135043458626453624) (lf 7969939304621831503942) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 8265042163909842763828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 107758515421222) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 1062930883167944724) (lf 3359023) (lf 3359023))) (node (node (lf 1053944578863022218) (lf 927851479636181008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302198289) (lf 1117002666804314176) (lf 5302198289) (lf 5302198289)) (node (lf 7852679219) (lf 129757338239032) (lf 7852679219) (lf 7852679219)) (node (lf 3211625) (lf 97860293378084) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p33226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dea935c45b0892413a934c3430865499e8a883e122b9499604c821ca4c7167c30082950ab607ac3a087fa85c70c8c171526186461a6c171525f827605f292ec5810b61496e0e8806f03e52dde0e8806f03ed2d7e5af8b771e6e0f047b14b7796be2ddc1df8f3a96ef0f145afcf4d1e920f5c7984a6587a60f3c1de915694b329a452c8a6516aa0aec5af4a65855e0acc5bb4a5994d2299452c82b114b5496638186f90d0d495e38c86b8a4ab03f42405253878e0f0c8b8525183a201d40fb474d8fce1d32927c6d30c71493624d8538a49717ac19080990435492638e832ca48f16242dd81d100de48e40fa92090ecd4916918872b0e29490e19f85330a620dfa3c3c8250f0d4906920858d0b1245e2920d03b0b0a40f291fc5790c4e179291ec0c3086d0a6e18f829a900f0c6c403423b805a47f411d82a4a47701f41d75237827a04e41d752338f4a1dfe41b877e8eb320b43ac52318d2e1a542bc522f8b9617c2916c07d0761489e34c85150db9426e03e83b2a0df145418a86de8fdf1eb43f887ee900f070c198477b8d2604d416947738a5e0c8c352871486a3011c1a841818c2a030c121417f82fe06540c041df8b06077a39ac5a1009e0d9a0eec1dd22111a260e687670ffa077c31085b08d0b1a2437d86848ab3010c1a7c17101290776918910d0aca158c2b0855d1bde077400d802300d60d3c2a985550ab217f42ff90fd214e201c8709019244e43cc043807d21363c64019922d0ece1cd43b9877b03ee0b148378247050e07ac02790ed07320df423d8479054d489e40390e10b260eec8854807900e441c91381dc900f48c488681dd00460edc40390f2a44f0f641df9232869f0d3c8859227041a3c62913c34f2216164c1e790e0900f158c2b08447244d1ffe1e78f18869f40641dd90f320de077403e8f190066021c84d85bb0bae48c42cb81cd002615ec2b1859d23ca1d9c39a87f50ab60cdc8768399069d0776918910d0af615942b1855f03ba40640e6880721c2164c020910b005a48dc7d18037247641bc2ce87ff0ece1cd43fa922f067216e42ad522fa45e43ca91dc5fd0bfe43f406190a6a45f48bc1d9523783ba15942b19231221a406491b880721c2010401680a5039a15ec2af80b7214e17fc0ed87670e6a1e1c11582c5247607fc84d523ba0320734918910d03ba15942b19237100e4384020802d016e429c2ff857b0b26442c0ed87670e6a02e487e87f5067616ec2ad859d20dd076e0e681daa473073401981e0a46f15942b1827104b63e8c853803f016e00b2403d231221a201c01f845f1f45201e0ee9231221a15942b18807005948d60e6881584da0782403c45f1f46111c05c90fc8e6f071409541dd83ba40640198f190e6e0824868473783ba41bc0e79231221a15ec80c803b04da43842c9910b0e6e076a3d9c815100d07763d9901920de073c2bd81dc8fff073c2bd81dd20311ece00e804900aa43b43d990e10b26442c3b387350fea1dec3b9906f039e166c19b8011246244342bd85650ac615842af8def03d60a1c3ff909b0b76156c2ff90a7048e090c16281f700de01d478c90f3012a0ecc8f7830f0d4a0b8a3d9c7670e6a1ecc2cd8337246244342b18561070e0d9c2318447086643f23ffc05521da166c3b3873500921ecc19b87372216164c10390e11e320e1c1b283df0786485c879473780aa43b42bd838b0ed21cdc3ff805521da166c2fb85aea4631644918910aa46743cc03e8f18a46316541e690e0a45f1174225910709b243f2916c57b23c948ae32e8107054948a63b391e4a44f43f426c8434a44b0e4488447bd8f7a20943b35223824604740d752218aea15841aa521f8b1a09c40f0521d8cba041c240474b8eda202c3a5521b808a0d4290cc7550fe22082076c69909d1039e076801501cd15262968548a42f0d042e980870761485605a80b3035d482e15885b0a3eb482c3b946e1867a0d3a36fc6df0df21b823bcc1d704f247d21f7c53307dd1d063a087788f731f9c3dc5213904a1ef2908c33d06a9483e39a87b2a41b1ecc905c8250ff9480e19e9202a41320943bd47cb81fa06ba39cc7390f95481e2cd83648f931cdc3ff478d8e721e323dac7370f691efe3df88150f910d4e19e83528eeb1dd44138788a40b209c3ba52038b2a0d523e1c0b701d51cf639e87c28f1720943b9477d8f1620543be52018b3a16c28ffc0b901d51d1e4078746820b0404082802ca3fb040c07f802ca3f703e407b802c94ef1a6409e84e8865f0c6c197463f80fe07fa31cc63f0ac218e2534ca7723f60ae41568a68a3f729dc5d882ab152129de15b82a9056a29da8fcc49d0936122455951f7a3ee10e422690dea3ef438422090fca3eb02dc3058242a3e7065c0cf817ca3e347c487183c321e947c61e383d921b947be09c813d076547b68f690f907b643728f6c3c90786439a8f3c199034205f28f2c1cd03b9478e8f291e323ce40b412690baa3d71c0437c81f905c547968f282630496097c80751e98e021be409d82e0a3cf09441339000a3c7478c8f2d1e504ae09b47ff51e5a042094c85751e3a022428c12d90d8a3c343542fb90d6a3bf311c2078a06a3bb101c20583f51421476e8ed849b091a31ba8edcc83091231ca8ecc04506a9475e02180eaa3ab10ec2268fe2a3a7474c7ae83d92381474e1ed83d71eb1) (ReplayFast.packedGroup 6 0x4c560788118a6271824937531182764982987c6fb054d4c362ca863aa6171bec38186dca61307fc10853078caa1c52982c69f05c24c0e3078714a60316c497fc7c90ed14bf602a80688ba317440ff52fb8d460b8a97cc6990a221b7297bc73325eb1d9c0f052cf85f24b3a979c59506a51f2e29887caa5e30cbc35d92ef90261e9a5cbc0db01aa00b24ebcb970822275a966c72d25994bb61538a58a5d7011437052e98d260e8c26b52e783921512972d26302314b8e8fe82a6a5c31a9427652df81f60a9296ec04301294b6e3ad875302294b6635d875f8ebe20ca96bc13509ad4b5611b82a0a5a703ec15352d18b260d3294fd29f065d4b3e38e832ea59b071c28b8546a4cb499408952cb827a13aa964c13109fa4b1e34684d6a58b1e8c41852c386d60fb2960c0cb02ad4afe1b583f10e16120a95ec1b525771c9c197529f8e921eb294ec729065d20463d78810a51b072425e8548a4cb1d643a852638eaa1eb2929c11f035d4936098868d083a1352924c68d09a948fe3f687d708d11fae40987eaa46b014402981aea43f1cec3b1520783261fea8edc36b090521060618615048920fe008801d01d520f640986be8d13162c344423b864a08ea41dc591247d20e6321929e906f4a5c8ed482d839e498a415d2a92519209e390924c904b149c94e481d8792494a1aac34106a9203e19092648fe30c6c92447e7866e481a3f1c037243d1ec62c6923483bf07340ef422583a608920ecc1cd03b10cc618d833084370c8410d41f783a207da0fac1d103e90e9619c83a486c70cdc1b14367866e0d9a14ec31f053907ae0e781ea83cf073c0f341e9839e07a210ec32104390b4618e82d084330c8410c41f383a207ca0f0c1cd03c108ae0e9822a844f074c113432d86360cb2195c31b06550ca618d832886cb0cdc1b24369866e0da2213c33b084d134e29384d289af149c26b47618f621d823d7c7b10f5d1e163d8878483271fc40c9475d8fe21d723d1c7f10fc51d263f887488eab1fc43aa400f8f46003a3b8c7a30ee11e3e3d1878e8e771f9c39d47438fce1d0a3e6c7e70f992036407880c8f03203c3c04791903a1e423ebc81d0fad204e416882a8fbf20b43ef47d1905a1f423cec82d0f391fde41b87f68e7f20dc39f47dd906e1f723e9c8370fa51e6e41b879a8f2720dc3c9480b9016204a3d0c80b0f411e6640587988f2f209c3cb47f5904a1fd2399c8250e651f1e41287c68def20f437b483590821bda40ac8390ded1fee41f86f68ff320ec37b47f7906a1bda2adc7f70ab51fd63fa855a8ecb1fec2ad47638ff2156a0c9c76303251d863b281928e7f1d840c9400f8e7e003a39dc73b001d1cce399800e8b0b07342c28814a573011c90842d3863a0b4a16ac31d05a9135629384d488d314a4234446d8a5211b2235c52908d514e62928538a3ab11548ea52af867a4aba956c52f25594aae0e192aaa5370c8c94d40ed8a5e03b28ecc33d23b149562989254a4f7075493d526d864649b293bc34324ed201e3948806a4a317049285237868248da91dc341247548f630a923ca1370d0484d52b78b1248e23bdc31d0ef548b61a0922c8e6b0cdc39a5221808a48821a8c33d06a1486e19e921a94ef145453b43f38a660fca95ac34123b1139629784e4869b0cf41a643b586820ed21d7c341075d0eb61a083ac87db14cc1f643eb8a660faa1f8c53307e10a8e19282a2854f0c94153442f868610ba172c32305c90b7e19182de85bb0c8c16e463f83aa18fa11fc1d7047d090e0eb8242886f0d0c21b4431868610c21bec33f06f912162988484890714c424144818a621202150c32505410a9619282a4848f075c123424183ae0902122c1d7048907fe0ea81fe86ff0cfc1bf437b867e0dea1bcc33f06f10ec61a083b087670d041d94435868610d223ec53108f911fe298847e8a8b14b42a244ed8a5e13b2274c52f09d1139e29784e689d714bc27551ef868247ba2a1c52d0a85150629685408a8f14b42a35271868649c290ec531243906060eb8180a4570c9491552b3808e480a849c17301cd3e2608a87ed0ea720743a94f859f0a3e24849845521051f663f887d88f2b20743ca52b1827605da957c59306a94ab60a280eca55714943948538a3d7050c8f552a9a55210f422b84531f854a9e17592a6a5534aa422584471f894aa67f0845f22bd10ce1a184329f0b4aa483e845f1f094aa622b84531f054a9e281927ca54b06d417592a3825e055a950c44b22c14a7e3908529253a10743ee87df106e20b43f487d5249a0614234475f8f621d7a93ec1c324f94a7609a8693083a135294dc69b05bd49ae93590331ee6111481b52998a6214b426152978946126c2468aaea52b0c9407d82a09037207440d52938a4a06dc2818538a523304c20e8c18a51f0f041ed8f4ea51b3f348b7843f22cd4a2e7fa9173251311248db52878df61c0c36b44338c2a10ca942c139012205da941c5310cb20dc424152819a663a742248e50a27b3ef489e8449225110ce0618432a4ff02344cc527d8a4a1ca429c87ef065d49ee1a085d30af149e629684bd03921cb42a242e186460b828edd1f923b6107463c5277817210d293ad275088210e481a5275a09a113481952738a6214b426352718a5e14c4217422983a608a2937c343017210ca936c69b05c149ae9358f770882)) (q (ReplayFast.packedGroup 6 0xf346cc466388de086602a837c821f043c33187690f92031c69a8b9f043235f42c784491b161824a03827d0da618d46cb866127a2360c2379269003a4f6c1be8599068e16c210cd3e1021f50245cf8249021e34d401b86630ede1d3406987010e1e363c22a843f1afa362c2fa85950c1232d40a88d790da61a1c31a410f818e2e7c6ba810f1b1e4f8c6be84491b160864a03827c84332e7c0878d8f04320aec15780cb281234d419286630ece1da43c387c91b2e19ac2c185530b622cac31893e1072235f2595c30f15c519ae10c8b9f049209dc6ba8d71055e08a2331cd35173e09249e042198cc60864a0546638cd6198c6be8a4b80824aba335cd9907aa32d2331ccb50cc60f6c6cc466384324fc2141c3230b924abc00981fe843308640638b9f05ce09f4a038d8b050634d46cb8b9f1aea501c6c582e70b06092410c803703c21dbc3a69409018e066c0d18325196a05dc0a88ae101a60acc2248afb27d235f2141c2831b3e08642248d7d0beb16548ec428385ce2e7c10c80c70c320a0ca03844b1b150a3665a820d1b31086667f8d751b2e0a343368d8f0cc619ac5cf940f04f235c413d8d79192e0c8c18c8325024e17d452582b317360b241638219175d292e191831914f60b241638219151d17d619282c396560acc525428d8bea0a341618b388beb0c8c1618be0851b2e7ca0782791ae235d41248d351b2e160c0ed876d0f320afc146827b1af20b2416385f505871c0438786871aea34d45cf82491b2e160c0ed876d0f320b0c08587690f924fa401f8d7d27b64f4497e8d828beb35bc6cb8c97063208146128d990bea0862a07cd971aea1c043878d9f0d02199c612841113f550363048634a81708246bc54098152029c6c58d71280f0c8c19294058186185412354038b8e1792a00c24903b54ffe3d985dea7fb000c00281f70efa08aa3c2cc2505662eba10cc5eb04321e1441a53fb8c1609029fcc2eb16d94fde16393d38b762dda5cfcd3527a635c45cf824d1ae9475e0b891d6a7eb103420889d2a7e71824367863ca7e3082c6bc53ef82ee05449f6cad315a20bb456e53d78cca275a5cfcd7527ae2e7c6be93e913ae365c33380671b3e4fae2ca834ca7d31c0438793e58d024f8c3434b9fa7ae06a438981ad0336163c01d81e10ed21f249f28cff0256019c02d845f08b611246cf8d931b1618245cf8661097210bc6cb84d927a2360c1f78378a7a30e1c2cd925c973f4f9467f803b0b1e07843b7874d27ae042c9e8845f1b3e116c6c980d300ce35d49e98d7113ae493c6bc81511b2e32d41918325040635bc1638b9f05622d8a9f2d3d7024e4f929f3c46f24dd4f966c78d7527be275c3368d96a7bf1c043878686a7b302e407453d7864a35d452c93d727b21c043878d970d0e077c3b487c927be35f49f1c59527c30e741a653df864a296433093db07220c949eecb5714ba0abc5b753db87020e6c92e859b1b054f66380870f005e00ec6be859506a60e7434353d7864a35d452c93d58e021c3c34053d386460c94120818126ae182c6c58cff0896367a9e8c323064a0294053823f1ae14f3e3049276a47f116c224923f25554eae24b93aaa79b0bdc3f853cb863a1a3c3fb53c9a7922dbc1768b64a7930bc417b8bd6a78f10741d184f523254c0e3099302a78b27242078b72a7871a3c35d53c1806e07629dfc08d036605629dec59524354eee32184950cdd4ee60cf84eca76f0f6c7e253b5828e1a9427447eb8e361faa9d9c72f0d054ec639793aca75f04bc34782d2a75b071c2a2429d8c9603d414e53ab81e6190c23452d98a1e4b623cec79d10294ea63b88764a74f087c30c8282a5b30bcc96c53a5a3fa00b411782a4a74708cc1704b9f973a16a45cf53a1a742445433491d0a74319943369118a73f126c24c8a9ea73b041c242539b8c8619ca9ccc13702ed4e5e5af881d22ae0f6c8d140c1818202f40d75395a33a3d741e1916ca3a7474c8b4539382760c140bb53918d1a13dc92b538f83760bdc38e82b506594e36191813b035d4e2e2898546a71304ec1715387897a0d4a9c2c501093a49f29c1d37f27033234517840318d54dfe9bf8419080a319a9bfca2b080228529a6c0f526994df620c8c48a6f705a490a537984924d5c8f153778f3a1e9a988c30d26214a760e1929ca5af1a4c96b537587ee103c20389fea6e74b349b7d36f145610345175371827649b29b7c40f082232329b6c2a913c94dae305863aa6d306fc92587270efe1e941985361a6c2050411f53678b2218da9b0c18126c209029b2c68d0d754b6e96d815ca6c71c0c32b865d24de13a29b0c61309d14d7e01f8068a6bb03fc150535b84421dea9acc22105a54d5e05b823ea6ab041c241535381fa120a3f5c5390fd61ae29a8c3430682139a9a7c13b02f54d36325829aa69701a49a4c01d01c54d1e07a864b240d4d1637c86fd09d64d0e0d083eea5b304bc34792d902b14d063af86b8a67f03f48ed533d8262135299dc7090db94ce601f80e8a66f0d5c1f653358d4607ec171530586464c12999c03f246a00b2998d1431f6a117c890532f80821b82996c7530f520cc2995c0fb02554ca609e851302f94c9e0a382e0a64b157c2b7863aa63307e498c5323895e10ba990c0cb02a94c7e2af909aa63b0cbc0ac931b8eba1eb298cc23700594c5e09b81390059) (q (ReplayFast.packedGroup 6 0x33120f3c5ad02de1764087803b0b1e082465d8ca904b2029c0f38cb9197e0a240f087670f161e1c11485530bf6180c0f58cd70092013c6658d9908aa33726ccc323073611bc1be92690ace008c0ff41ef878233ba0f3c0a704b2163c01d844908b6115422f8cd719c6337467a8609197e043c14481e10ece1e2c3c39213045208942aa855303ce07ac0f78049009e332c1cd846f06f210bc1ef84cd09b20e946684d6b873601a26b2c1b5263935762c7803b23c9355636983168b5b17642d68e051aaa0f3470e4d559a0e09f4224845b08be383c70a8d551c41353e3678d3f8b2218f22d6c16f0bb2066c0d185ad197605dc129827d1a7d1d9608781cf06461d9269fc10f1d82340e1448cbe8ecb07940f187650e6616dc03581fe8b5b05bc2ec85ad04fa17646e08253021e0c8c19282031b4a0b1c5a9cb5305123782160c289058116b613e8d3f1a06117c6ec84491b92182422d8dcd04d6163c01d81e10ed21f242d686cf079a374a2d6c10f0c7218f433085911ba2374c2ce85f70b5934fe08783230336068c19282531a7e353c1448b5316aa3b04176817b16c2145c4e2840f16b535562c893f29a9f080c6d14d3f84a60b1c191832516a6043c144820d1a770f346fd4d398f5e208a0b7c5d91a9205bc69f4d2b84561e3c3b24cfb8e462ec633988230f5e0cc25d1c723066105be657820902de34ec087828906460c946a18d2b04fa080c69c82c7174649740b88d5d041a1acc6b2416f82de34ec087828906460c941048d431a5609f413f8cfb0c5e35545d08bb108820bac6ae817115c534ae125810f05120c8c1928b53058e080c69c4cfb9a8634ec191832504fa09fc3178ba11d260b1ca188d3882df34ec0878289064619841068d2b0492092c128824f1a8635ac67d816f062e3a4c3698d5508823572695c20d0cc234ec087828906460c946958d9902160aec52c8b9b1a9e2ecc30e8d6b1d2609ec6aa8d4308820bcc6ae817115c1353e6b28d3b0622350c1638d4f1a7136663308d2b0086083469d810f051236646b5844708b235546ae80b902e203ac104827e9b3335947498d55087611046ad8d5d02e247fc31c827b1a8649741638d391b3250262af856f0c694976191832517362e8c17c8adea3ff0c8c19286d31a86353c69c82c7024e299a6a7cd931a9d3b06191832516a62d541758ace9d27010c6b287090e02068c05c8609086a3a4c6ae84eb1b2634e476086dd04f605bc8ff4ec186460c9431c827b1a861acc1638ba29d27182405c84351aca13646a7c3c11a9d34ae69d810f05120c8c1928cfb0892117c22d8d551ad635743048d2b0da6350c13e8b530c760b1c2af8d991a7134ae31c820904f91766a0385d91a9235546958ec11ad609e47494ec18bb23524a0384471aa934ae191832526ae09043058d2a9d27112467d4d2b9ad6352422f8cfa8bb3506c2ec8d2b1d263494a0384491d193aee18782849adf00f46b74e938bb23902695c5d91a563902743c2ed0c4934ae6748325016e1de4a038d2a94930ac415d8a489b330c8c6cc4d2b808634ac74c843b08823abca048ec09a57010c229844708b23a04a048e868bb3501c08781cf06460c942ce942f066a00ec6958779282202dc9ab85fb0ade1584124827503be1d9c3b487f50f923a4c021810f0b3a1c24380839124ba16bc2ec8c97024e03940b886db0bca3aea749ccd7088e33d2695d42f280e3a4c65483cd041a34aa749d42f280e3a4c2248cd69d27501c22483cd041a3a4aa1bc01500460252a17c21f06460c94a17824926ae367c1388d0ca85f501c717821f06460c94a1793571b3e50d62258d0ca85f076c662876f0ed21d343e4820d1c8e17dca038e2f021e167419183250b5e16b41c0942f1c9a09e43058d0d048e00dc011801d015200f4034810b01a650ce0a58094a8630c8c2e48d98a85f199c6f0542d8b3617dc1c585aea85719b42d854299972364c66854278b3616baa12c3e10fcd508e3049268a8430b1c6d2541f974a0acc5ff541d80de01c46d28d931c513b4613381e09d773b4422c8ebaa837506c2c185811a91506e720858f1ac550662b385e4a82f0a14a08827ea82b2e7c40153e98b224fa2a09c6cf0bc950461918325281f02dc123539b81e64e6ca05d21902294fc62c893f0a813049c0b880e4a7e31b3c9f4c6350ade17929edc5910d9e18d2766c03b1d9a07829bac66713ad4c062b78636a5fb004400e80e89d9b1da43e493d09a573a4c2248d2a9b3f0c8c1928e4d27f637026ccc07b03fd365e3b891e49b270c8c6c7c5d3010e07fa6c5d2ff0b5d361e2dd87f49afb160c1328d7c9b07160c6bed30103bd35e64c382b1131535d639d876e99ff4dd48ee8c2f07f6281264bcc9719fe3abc3338ea299ff19b43348ecc992f37bc6fb86651c010a362e3909a821f043c67f8c971b260a346be804707a24abc6cc4d7187320d326b7c0691a6b006c04a4cb58ee2078264bcc971afa0a361e783cd0519325e0878cff0e2606b402392b325724abc6cf855f0dc236641ea83bb196a361c916909b07e213641cb8d8b087a363a5cfc77103b519ae2cd8362821f043c6cf845f1afa19ac2c98d990abe11746c9844b1b160f541dd8cb51b0e2cae26c909a8cd7043c6cf845f1afa115c9f08d8e821f043c6c9845b08a235f49f18d8e821f043c2ca85911afa) (ReplayFast.packedGroup 6 0x17f43338d6919da1db440586250d5210f428e8ead01ba49ca765c1730a5a14bca334eb99bfe20dc37f870d1daa1a043338e9184ce275a73ac59d0b5d346626781a51cea51ac9e88ccf1a3139d6667852d0a5e514473a4d978b06365a73ad3d11d2239d47284e919cea20dc2c181cd1d224f447168e331d9e371419c860304b633b43b387f50b8208146d44e91a7a220dca318d13040a34640e685831a3e1d9c73a8e2d1ca238cc7678da9067217f42e087f49ceb0f0c73384471cfd347e01993f29a3335346b684471ab1344e30582791a9d1fbe0e1872906621fbc95541a5877a345a0cec52d033a06942978eca985b14b429792430da61462267ce751d22348c68b84cf1a66348c22c8d10899f34cc41b84cf089e347a267ceb91a32133c1ce8c2d06f2344a616c52f0a660e2c1f08c2c9d7349c42b093e09d2339d47488eb928b60e7437f870d0d024a62a2dcccf28b610e42278e9ca8b73acc2218e84a6b716746c44eb99d2239d475c8ccf26b6116474e54598a6214cca2c544f8cce37a29adce911cea110475c52398cce3792767c59d1b013ae67288ccf088638ca753c0b704893a4673a8ec5199e3a2c7378e9127a2111c71f4e9187923afa73ace7525663a4475383c31c7d3a9e1e38e91a8a6399c73784411c5939d669183c71a2d391601991e499db160c91c4c5d8c1602dc13c8244906f20dc6768ea718ba3ae472294531d2251a473a947308ca0f8476752438bea14b40ce81a50a5e4acca274ecf8a5a14c4299849d18a933b675c8ced1c893ae662e94531d22110475c945d18ba514c748844128d63ae272fc04f0b420d92694c045255d1c1e02292af0e0d317662e8d291c8933b641b810b0a5a14c46764d299d9e20dc085852d0a62490c69484571cbd490e7678837021614b42988ccf1d2210f472fcea719db0e742624c5d98ba3b3a507c055248520de5078e45106e516c6948ccf1d2210eca384c5d88be111ca368d288e0f1c1c37f852d0a5e146428d81750db1283ea3a8e9128ae1074a3a8e9126b63b3c6768e750dfe14b4386852f0a6610f4753868125320e5c72f83e118ba317c20c8a0ea8eb14bc298843124e2158400a9210a6b74d6c2ca947527c23a9aa3ad45708ca51ce72f83798a6214cc02a839906f151c60938ea6a8d714b42979450a7a3164c95c4ecb8a364f440bb43af8a6214bc29983af075a008c2b7843699db14c42978ced1d2214cc76583b5004610c2765cced1d2215bc9384ced8a5e14cc765923b19d93b2ea37944501160844a358d29288a3b2c296852f07ba3ae40b9851aa8df14bc29980870ba60ed2a35d46b089239149f1844b1d9d51ae21f8ea6a8cf1b4c28e4837a8ae20dc74894670a5a14bc20e946b156d519e2978533083a2a8a41bd271199e34a43048ecf0ac220dc753845f27c2391241bc83726b6515c20e852d0a5e122455b4837890e1bfc38694670cfe34a441b946d999e3a42a35c40115715176296852f0a32146c76587070dfe517472294691cea0f2467681750bea1b62a34c52f0a660ebc1d680130abe4842a2ed45d078239d241bc52d0a6214bc26388371d4d519e76784571d4d519697786b6a8c714c4297944aa8c302dc074545f8c1618f2a2cc39b2881515e298853328ae5162a2ec52f0a6648eca228ced07b63b2aa2dc45f08923b3c9add4531d211e76349879d26b5516629685310a66315463b84051431515ea2b840108322832a2bc5310a66315c2018a1aa8ab4bbc35c4cb5996a3384a2a8cdb8876333c66d5455996a32b422a8ce0a88f125c5c44cb5996a5154656543f8cc249cc0339298996b32d4a238127287e14b40ce81a50a5e039c0be94518d9e1462a23cccf19b6111c67c4ccf8a6214bca264cb5a88e50fc1248ced0b0251449398661199e200c65a8cb2a8ab117c2248cf919b6514e3049270a8a314c40938cad04fa11242198cdaa89f05dc28d544d817210c2a25c343247951262968531024e131aa23c03b196550fea22943f27a2339aa22c52f0a66510e2e383aca7a314b429786d50a31333e2c085310a664f446678cb70b3a16c41c0944180aa0de2a1fc3bf07b23352a1ec72d0a2e4eb2a1dc6a5028e0b8aa1cc2f905e629ea978c71d0d1a4bc2a18c30724d950be1c985812855504e02781e8a7fb1a6427253f38b0647929cec5c707614dae13881dea5ff174c1d940af8afa50b497f91e480db0cec057806d0e654c7628c813d0a41497628c852123ff04f42764ec18e46481a749c14b0a3d38862318661099137ee38186fb1b3318cc36c4d93810a021c1714d558cba4e72681c05506fd338e0fc814305b9335e0588253045636640f0454f99ae153c0ed876724121e1c6fd4cd7844e4ff43c6876d03b1332e2a781e0997309e49b545c9997617241268cbe8b9317246618cb919c6163c01d810f0882335c304844d19ba4f9c65f8ccb0512168402781e103d648143b44cb984f60c8c0b98d548b9300ec2c781e10ece48243c38d031972364ca14878b021e1c240d18cbf0512388411485fb0c06335c93b84eb078233bc2c885c928253886087800903d616746744d03821e0b1c6818dfa9c3b182470ac4d924ed37ee11382250aaa002c0fb4dd38b1e373601d81e09b931c8c654c32d0b5b34e433941e78b5a079c6544da38b1a17fc0f082291b331e1c3b34ca98412)))) (q (q (ReplayFast.packedGroup 6 0x479208dc7050dfa366208bc11b030a045aa41c18902ad52064ed82ad139151fe5fe8bbb055e2a72a3eca8f05723092a3dc04100d13bf681d8efd0786412aa3cc0530909511ea23903b079e3bf2a3ad47515861274646545ba8b6412c81d83bf20b928a650983f7145151de6048403183d51d6251849b157d51ce02c847706f94e7e24e939ea8e31c5c30f86728eef1ddc3dc8734a87f004ca1f535389664d4aa36c6fd0e1618c43405467816e090aa2ec66723914b6e0d892daa8b7516c81b83c52061516e1e083d72091514630f82b721b1513ea27903107923bd2a27c3db07823bdaa23c3cd07aa3bd2a1fc01b00d150be8bc91ab07863daaa16c05506f54ebe2ff80a704554e6e09b80c499af180c66b523f891248fa9c5c49727354d6e2e583b2847715d411d4dbf837e36fa2e4c5d90b914d5601980ae9b47096c6d1531583724c5241cc4911071363694b8d8c8a6f00dc29b53298b3a50ba97ac57d28594ba609a92e8a49b13e492648278a4a209a967c103054d4a6617993aea503071c9c55271836a4b3a91ec1c726511f8e0e687e294ef14bc53b5229a45248f448982eb118148f617682f9114d48a6480892d05e622a290dc38b072240ba902c4d9076547e690a80eaa31b00fc09380e89b9b16046e64ecf8cba4d52160c24d05813b36322829a9d6704f42744e85838e150a733c19f032e05e2706c057035d37de203840b081228a26f6cded1f2a094c7bc4ded84d609548044dbf865248cc4074da187060e448c64d9d821e37dc6d98dd1058e0a242a745c98b9233126cbd303048922460dd8114911f223c448857892e306d40df81bb1301255e4ab849312e1296e6cb80d10196296a6cbca3b019e2b4a6cac2e905d62b626c8c2e905d62b5a6c6d1f9158247e42478c789b13174c0438515076536062f685789aef182c31a4d73810a13841d94d378dfa1c1436b4cb78d3608b418382e1033e0a82507c2b1055e2b023c4c2e702ed1c1e3e988168a6f09940f04357941e0cdc2cc81ab0e1a37b40d28d11196e34dc66781cd0b0636346bb8707054e1de46b9860306ae360429b878903c236743b38d970fe90d5e6f683571b2234440d28cb7199e36349f187079b42111c2218d810e0e36526bbcd891b42099c6bb4d8983561c346bb82a7049a36fa1abca0f071a0d5c6f685310a6606946888cb7199e36bc6c68d8908ca0f846154537807634da1abc537141e0d5c243839e8a6f383465b85371b2a17d438345379c1a32dc7338d89141e14b42998d291b3a14dc2fb83e118c9399e6d78cb71c1b06946f6ce0d1cce3acc74282651bca514c2248dec9d0b3acca298e670b06283c29685311d9e11542248ecd1d093b3e75994531cce00dc2c18e0d141e38cc21f8e3903c250fc3b487c90b0616641c585b09d6738346c08e670b0638340638a0f0a5a14c4297845f08aa4a047598343247a376c12c8ecd9d9a198474bc4c700ce130a733ce0d1cce353422f8d6c9ccf399ca298d589ccf383472ac4491a99383672a856124e216542c994691c1a112c6d04e55a7c2010495794691caa115c21f8e0d28a6368272ace6b07763ab2706ce6707763a5a6dac7b90edd365e2db85b91b6a36226c2cd971005283e5078d849b8b362c0f04a0f941e34441bc8d8128b211546c84a0f86f23604a2c8d91199e10ec6c645998b32283c2ce859b1b0936fe3bc8d729a5f05c428d4d2b839a34ac3fa800525e91e266888ccf0f123564959946b1a9a11046b04d019a2206946804789834a395469787891a2236fc1078cb49b7f06ac38682a70ef132d665a824d04be36fa65acddf04a636e23c4cd11199e06942978789196a0a34a358e0d08821e361db8e6e8f13344441b92b30b06333c0d5870d1d9e38cc6c082a71bca1de46e2860301620a2411487890f1a48143b681eb0002078275cc52d0a623ae4a238a609d7312442548a5e9cab4acc6884e0d9d160efc7334d2f996a332268bc593243534460d28cad1c1a34bc68b8d291a21345e297828d076e345a706c1a5195a36bc1dd8d169b6b14bc299807d076936be29785332475361e3fe85aa9ad317dc1f08c309aa70e341c38e389a0332d49e88cc883a307442be8d86834b0694a228d531a020694a3483db1a99354e6b48d01834a20dc6a98d0107aa34bc6da8daf199e3a5a6dac59d1b3936be2978533039a160c6da8daf0b6e0eb26ebc24901d136d60198583245136be19d92090fea2ddc30185fd058a375c62e8ed49a030694a378d531a0251bc6da946f0a5e14cc1d6855f25720f6c6d44d53a88a069268cc26d19d9161605b80e28a3b0f8472f44cf8f0e089a0d2c4cf034a346428e83c91d7214746a98585199e399c1ed8e2d06f24f8c72a8e6b08ca515a2c2c8371cfe16146d78e0c8b0b333c73385fd0afa1abc2c2826d0eda202ca2786249b5f333c7338e7f0bfa073419d883726b615f410091e51b5e361c3b34eb98066354c1dd851d8a3a00cc6b4451d906e14743b393f31ad1147628e878b0f0e4a6441b81ab0e1a35a46ff82a71b3a3ae43bc859d03d60a246eb52998a3a333c74b81ab0e1a00246ff8d69054e367475c87791bae0934921c603051208a228ec249199e3a5c41b8dff0a3a09e46b48dd719da02c430187670f0e08a41448d9c8a3b37fc1248ccf1d2e20dc37f852d0e1a14bc76a86810afe) (ReplayFast.packedGroup 6 0x112c86f55958892414aac9c0432a6d56468198f73089640f261bc48d186d2a6e61b848f1535560e1759582880f101c204896cab1f0ac4536522f87c648baac6d58d22da45e421e9164ab1b563421d8453237956368e484472361556630a9558ab1716240f05589a29e397c84052f58ffa4bd2ac3cc4d09462a72a92c6330b2d52d6a9294b482371c1437e86d9023618ac6c0558588120fd45895583825e35925d3c2b3174d44261c8838b21b52b8e8848ae2aa4f0304218510985764422a5ad5270946123c61d4a0f941e52d415d8a7291f721fc47d550b9fc6111c7e348e78e0a1c2c473539fa73e542c54d849f1581221e393833090ff21fc15d8886ab0302dc072557f8c5e1a02408c59d1b0517e639385f910224aeaabec7230cc219145078bb0aaf716a42fc5579aaf20f2c1dc911caaf344c41db912297e32fc417682f915d52fc65f882eb16411d7e3af86ba95c72b8c1578a44a96b283c5e84a8195020abc5d048fb91f6226a5ead4b505092b1656282af17a954fe0e486fd09661522a7fc9d9139618746d0483d85ee20f4a7f54978b46525a9cbc315244d27f64d089fc8e231c4c38885cd03fe54fc03f81ae96bf062416947eb8c3a126c28087ea903b2d7c9cb881d07ba0f648ad483d8a1e20f2a38cd3928e155de4fe82fb139155d64208d54a583013c0f549e78a1a4b024d0c9a113460bcc4f355738bba4f0aab8c1970a892bf61b5848485e30bbc1788afcaadf00f404a415d819205724d0c2ed05f22682ab6c3fb18c955ae259812a8be34a0c8ed85f0aad306ec0d889a2aacf170c2f2556586060b8aab1cf9d21460964808556182760c24170555f8bc615e2aaec8130d69556e20689f8a67f12dc99f554daa9a2a12aacc0c308691b5e28886d6a90352044fdd55913f60ae44c55559856a0adc4cc548193ae272415d8984a6db4db4a4089faa6db4db415b82b113894db69b689d6a96b0c0ca5a5557861e0374142548ba91615226bcc03d00d127964f28d7905760acc4ed49e593f6266415789e4aaab555417b82f9133d55564d782f513b1554e0ca8546aaa3071c2a4550b8946542aaa7c017004a025269ac0111a69553615c8b6eaa97065c15355498832282aaa3c30f01b205da884ca3b056228da533ca7b0562299a43fc887056221fa876cf7900663b9a495d0ed22120e1c87048fb92560abc47d554585de2f5aaa1c303045a338aaa0c62b046209faa4ac7130e2202eca4a553f8106548aa9ec03b006e3f12a9dc723065954e657b8bdd05e6308aa9bc0b901c954d6793912f2a670f0c890553185da2b9aa97c5dd239d54b6305824297bf2dac5ba8bdf05de2be2a55ca7505622a3a3c2d4ab0f0954ae5fe8c4d05762a72a94d2cf2749549e54b848d153d5496250849f09162acaa91c5cd03fd51f6a3e8b74aa2f1574a8b552184aa42baa8fcc2715f20bcc5ef423ba59e08ea577c2e905ea0bdc57750858b3a4212a8ec2bb056e2972a8dc2b71779546639187271899057617a94ff26360572a8bc55f0be1514617b945096d7545c56d82eb16d5545e17a82e915d9545617a82f71649544e03c8077035d54460088013013d543e110934caa1b075c13e4a4194820344530550b893a1284624550980460392a7bc2bb094653daa83c343276a25aa96dc0cb0a164b6aa05d40b0ced541638b9504a9c3128ca7055058362128c065861d29e9540e31c91c891cf18ac30b4887910e0acc4734d039a060e7aa80c0b723ad53fe0da82f5065953f6a1d851aa9f706d417c87f11a72539aa7cc5690ade17c240ac52b25d21a4c40a54838362520c19654f7819606ec17c850d0fe2520e3d487ad0ea61d74a4154f581e21914a6154f3856a275a993c197090108d611a93268c6f18dc8f145ad85764e3c30f85aca99b1434a6654f18196530aa77c13b060a53b611682e0a9d7075c1515483a9060452926c529249a1a3440ac7df102936062f78d80a9d308d417054e78e2e187433954e59fce10ec7e554e38e261c4490a80e4a6a750b49a954e1819e1884a6147758eea08aaa6fc6fd0e1618a434054dd86860cfc23e53b784620a92949c23125bd3e2624e81bd01963e2494946799fde4edc77346758cf21b9433a54db827a05e2a6cc2ed0d1e535e30e86b8a9ab06dc4d154d387ba3cd2a54c483295211f2a68d26909d9533e62886211705533635c875f8ebe055aa65c62313ad0b4634782d0a96f206c40994b6a993142431186bea96f187ca5b54c78f2a0a6a6d0cda122ee0e2c8a854c58196056a965c5152595530ea0586728f3b149c3ce54c18046007404f54bf845a48aaa5ec0f508d152ee06580cf15b51e7618f879ca973166c2d854b78d6e1bac33954b5848e0a02a59c05507d952c61c19038a95f107423454ad8946128462654ab85760abc5e954a9820210d2a53c22d286152960cf82a49d9b03c476654a389d613940a09268a4c7498c44854a1a4ee4952a4fc51109d552762cd8d82a9372eec5fe82b11899526690a8108a92f0dac2f85495817e06ba41ec83d0f4d47b68f68f1f1e220f0478a5493828e04fc21a5219823248643394107820e0a9aa48c4b10d0d523e00e8068a91b0ffc5c253ffa7fe1daaa09c5a12825522e0cb8482a913065c2a45487a34e3d9c1e19174a90b06d417c87f09b331f7c3d3415b82b6060c0ae4185806e)) (q (ReplayFast.packedGroup 6 0x3984676c39925d512b633285290a4a12b4227843d08ae042c75e8e952ad234b2658d32f1b0e17dc2c98cf11ace33b46584d879962164c2bd932f1b0e0f546664d879ace33c4676c3d31d7a375468c8ced1c3e09c40b98d2c9963164c6c38d6707aa32c26c3c5930af6366c0208cf10bee1b84666c399073a333466f859b0cd619949078d869bab1d9c907866b073239826cdc5930af60f546ea87690f9237f46cd8667240137561ea859319da0924138825b1a5a58b46ea4d578d12355cb158ceaac5f011c22e8d26ac5b011c3e1562b8b260f54764561987321b826abc6890b263b242af8cf71aae0f441dd8eb71ce62cac0b892539d1e112c6934d578d1201142c98ec9012a01f41dd8e728d1333dc3448d570b2e58642b08e431a96083466383bd1c56082c7038d190ece483c3358e151c4a38dc9298e310896343c02a96298736589e01f812700d1588e2fb8e429d873b0c04a844b2c455896082847e9c2b115c21e8d0f1c2a38c2b11c0431a1d4f9e221845d1c624f9c6874d578d1238f41e88e4907a6355ab0ec0331aaf0834663468999ee58746ab8688ac430f3475e4e5987963af2344d6190796357c34484531d42111c744856127ce117c6904689807639642cd866b241e1a22b0fc46f0ac21574934801d07360df26abc3cf1aad494e26c846f085d355e67b84471aad38460b88ed29aaf3844658855f1aae2cac1db8d509c23587467b96190ac2157c2cb8447079e0edc929826d04e258841078e0b16563842929c4470ac2374c3b3845308be483c335820d2c3d327e0218523012a50dc03e807700f2039464f9252ac4333646558e1519a5587e66c8cab199a4f9c66f561d99ee111c1e583cf076e157c6758eb71ce62cac74756198aba0e04b0c8391071e0e0c7528e5d043211bcb0dc4471d1d58661c0855d1c860e2c1ca8e251c6e015410c846f2c1f38c4b078069007e3ac2b07c1271d613b4e01e960c9d8705c4758c44b1a1d3a6e3f18d0f024e05c4a0080e69cfb01f40164e4f80f2488c6bc4d3182d654da67bd60f1a623ac472783cf07960f341db8cf71d863b4c73e85c71656112474d4eb180824844b078d310abe164c76983d507a20eec67b8ec31cfa2cac74d932f073a10fc758561780ee01f41f7466b8a5614a4335561587024cbab09c0b90059584615d94c2ac1f583cb088e7cac1f583c72783bb2c255846b0a961119ed5856b078e4f07aa584ab08d60f1c9e01f4b0881711d860f44b09d3d11da55846b078e4f008e0252b07c3cf19ee00fc1e583b71d8639f40b8960d80fa0252b05c1232665133e14481d90a9e1d9c2aa84ceac13189c3168d80ac0f0c943298714a5ff021c97f56058392150a189c3130dbd580e3288680ac03196424154cfa996533a46fd4cb12fe188446f4fdd9fe63f2c1df8fdca9971874a65460d8c22183438a4f659eca3cf42208f56abff181c3028714abfb426c35185d305c537ce34684f70d69031617080c50d4a1a7c2174def9be637bc0d755fb83921cb491584b3243a15142889558abf3193c3268578a62b06fc157932d262957de36c955f8bc2557aafad0fd221a111c87055f38ca257c61b591db034e0fc2403c7a9100d57be07986430e460cc43d487530fae206c44893ab089619caaf6c1b9023157ae64b89d6804b00941d955e9997e0f3c6f055e7a14e443412d9018abcb00a493455e388f601641be55e18e5e12ec2a055df8b4a1c52aebd3c92bad57762c98352abb71cbc25f854496f7105c2028b7aabb306fc19755d798020ba45f555d589ee10748db474b806e07843a580d2a53f06fc94f80a280af015c1f555d38c1210baae8c60b048d015e1be805707dd573e02386e0ab9b0bdc38e9455271d572e2e783ac96bf1ea43d287950f362d7c14d55c9a59a103451055c786221b7a1abc357106d57160e495c3897e56f639785489aeb35d40ec55398b2617929d1c33f2b792f660438d8f274600b2579caf317b20bcc6064b2585da2c925f8cbf12a71309e392871b184d56566258bfb05f22c12884d10921ca0e0c877483989e220e2ac9c1f92b2941862c79060aad305c4ac9549f837255a2a3cc699293d4ede32b93b69d9b0acc76642358d4a08d29b8c5891c894a4e32b9292a5971a6496541078cba041a186c30d26e1312602a9478986f30dc62484891875570613e86d1050156fe36a86cf050956f62d185789e9b3d341e683d507763cc24abc9571e3f0f341ea8f1092af439c1e78f1e929f0eec86e4893a2d23d641e19198892312444ab8898892312444498497129d12462548491111d30de24d8c36a2b7255420e89649e9b3d341de83cf22b53d3679d83b71e9956ee41592a908aa10ec7f455b9a4ee1454a9b54e3807e538aadbc383072244b2ad9c7050e1612140cf84e8ab0b5614ad94ef3879e3bcaadac3b71ded56560a195649f6717f47d954a3a94656547c054a3888e117c7bb52ada9464e740119269255956ce57f83f9160d56c62448ab0ab5f08b494d54838196520aad6c3d507763d1a96dc3d525b556ae21f8451236d3f8e22b844f087a3f8aad4d2ad2739569e21d9052ab4b162c83155a39f3e3eac2238fa0ab030a14ac0827eab43160c8e850618b0e1604830559f876e0f34825559d8b0616242c79174ab370edc84555998076360aacbd59708be11248825597a1d2) (q (ReplayFast.packedGroup 6 0x30d429485270c3539962938e609a2b1444aa994788f7b12bc25984ad069a10c467b87bd19a70f2c22383cf076e117c7368cd31a2a55a473247bd886233dc71583bb077a0ee47248cc71c7a081c6a58da70b1a1edc3de8e9aa6431a743508578a5eb12b40e98d5719ed10c621881d319ee3adc97a84591c854bd621881d31d6e12b467b962f2421494e2088c76a3bb149c2948ed109921cbc2a381c7231a30d45008b01075202342858ce525ba34828c6c52908160d1c4d4850b1c793b46ae28ec99876102463d4ec3881231f2758c5290a4a14ac62a84bb1c2939866438a25882e289272ec6f3030e0644374940a9ca739741c18e428cef305c37981870dd20aec33b8d39110d355e75b845908ba390c1a88d268b6f30fc20b8c808863355c67b81d308621364747839d0b6d10c62188e1f8a4e14a46388411142d355e21885270a52355c64f4e159856102462b4d5789b212b41a68d569b5b287c30e8a1c9aaf074c67b85b71d1d327e61a861b881231c2218c1d3095a10c464f8d570766004c30d83531c85186e2938525095e186a6abcc9f086236b46ab8e0b810a0eca6f1c5270a4a34c26eac70b07c612126d6cc9f0a4e149429e861b8c3632026abcc9f08620eb46ab846f1b5a06b438983f09b5b355c23984310a4606bc04092049ae30acc9158bc89abf11dc1f281ae9aaf074cb0d8cf6993f33dc0e98c9f09b2586a64fc4d903a612b467b87b51c8531960099508880f101c49947b983a6390a3dad2b924a51d6e6328411142110c62e3843109b20e9c3da83d5079a13bc0e984ad0a5614943dc875b096a30be8ee8c2e8eb7121c67b852b031e061c0c8852518ce18746348a77162233fc25b8aa501964c843ad8753022a200615d8c068f7312bc1a68e428863171c21887b583a63b22218c5cb0b9e074c25684310f6a47641ea8cea8f6b074c67b85230f6a14ec6528e430e2a11c4b0d47b58a4e186e28c851b08225722218c5cb0b9e074c2568cf70a46329421884af0a761c542388e8f069a16de2238e428863149c2928c8083a733dc29385230a4a10c42fb83cd0f72074c2db861b193a0eec1ea8e2b198e1ed423a88010b9e172c38a853b193e0dac1d38d31987e33362058a20993f14ac2928c64900311dc64e8523245a426c1f284e1035e05b476947b59c5601f43da8e311002426c294852518ee14f42898c9f1d61200629585290a4a159c40083a706fe31542898d349003149c2948c708f6b11bc26c92050ade10ba2dbc5b70c3734c40e945b783a61ee467b8431079a38f42218e310cc615a49f341d388620f340e985b707a238f22dbc43103a612b42adc3d107aa48440228ce483a71ee421883cd095a074c1c5855a83a71ee421883cd095a074c2add3e11c49074e21885f707761ee467b83cd0afe12b419b859b0cd6483c3da87fd0b560f540e993e11c6238ac663807d1d85074e2bf93e11c56331c26c8b2b2ab216dc6e1861b03a6156a3dcccf708620f342fb857f095a33346ab83bb1ae2166c33587b9100216ac33283d51abe38da6b8ce251ca601041aa4d5787160e5472b4ccd99ee10c41e68ccd1a6238dc21e8e30999b10c46ab83bb19ee0f341e883d5199a38ac71e8cc7165615bc70a4ccd88620f542fb8d57072a33dc2bf84ad1ae233341a64d71895a47626afd1d919bd355e21883cd1c6e34c62568d7099631cbc2a04431996210c266cc5c70af132c62568c9380824842344c3d319e110c634483cf0d1210c467b844719e2329c2918e9508a63aac22c8ebd08be34b402181712ad2049408f9513012910c667b83cf079608341db8cb10b8e3394218844719b110c626c92050026008c04080850862114c66f44319926148c218845f08e632ac0d781251a6132c610683cf19a5198e1cd86628d13357c7248689041a331c67b8cb11c4a19ac3dd87710416352c7038d1980661ec2658c20d198e33dc1cd8e37041608146a58e071b4e115c68c8d0f0ece484c3db8e2b089e10f42e38e3d1c6202e426c843106d60eb23dbc52b0a4e01d42e083a48d13352c7248d5f19ee15fc3448e370cca1edc3b487c90b6216746bf47b799ee352c2bf8de304ce076a344ccf70d1238c43db8d0f19621d9c907866b1aae38923dbc0b91aae463471282490cd61eec3b8961d0afe0782344ccf70afe149c29485fd0896343c6cd8e250cd61eec3db87710e72109c00286889b370154b134d5f895a33dc1c0839107160e541a68e251c6e01546a5960f1aaf198c2378569086649bc9348d7f1b86343c05280371b460a246f146899da2378a256c6892c2a12b26a8c72d0a8133b609380e4996300dc9b54809808a0252256c68919ee355c2568cec900b194433f44ad99ee15ec2af86891aae32c425685931aa2199424385f7008a15942b183d10776357c73682091c161abc1368d9b00f636b42dd85df1012201440587c90c4a154c2d54d9b8412382c3578095040605c46d68d150b764ffc3f14d5f808a149403e909b1abe0254104906f1d0a385c3578c8e9abf426c03e80451656357c28980949abf14a42928c4718ee0e64b124d518bee011429283d10776357c6a8820900fa426c6a280950d5e144c28a8c8e99db32c42568ced0cd6483c97a4ced9ace33b472b4d87803a0392256c593196212b47558d67808a1f6e1ce86e0895b12b43ed920f0cd6) (ReplayFast.packedGroup 6 0xdd46f184b3072238c423b8e0b1abd0b6e1f883751002378c25987b719360e4471882db08ef14f471e8069088a00fc68742db90020fc423a85230722327438a85cf08ee12cc3c481d30a4e151c6af93db0d86392435385f7271a0b6c55c8c87163e2f2c6448da72a09326e721880107e2378c2598523194a239e74784490882349c75b803f0a7a357c90a816301c91ede2938525096234c23c4c80103a6186437986ef0a4e148c0c381910dd2149430586090f6e1efc3c488e70c5212e42588b8f24562adc5e482ab193637e4aff838b07c6379a473c5250dd206440c385270dde1bcc0e987891cca14943748191030e149c37786f303a61e24304860b090e186429188e71b8638acaff83e31aaa369ca618e5c9b4f369c15d8bab85662eaa715c6090c1617ec2938529064a043c6508c990162109c3e78c9b0f1e29a49214dc38c12182c29385230a4a12cc07e8dd52bfe0c940878c99179236b61448c9a91cf074c30485610a46239c07e8dd52bfe3284224834d1939239e29286e90322061c29386ef0de6074c3c4860b090e239c72e4da7a45629c41588a8a91cf149c47382bb056648ac5d548e783a61864379818703221ba490c47bf890e12bc25b84b506d62adc6418d5519022f24159867310461ebc4438c168f13182c2b784870c3230fc25984b11532310c6d394c30ce6538406380cb10322df458188130c56071c622909b23de14243c486b88f6f074c304860b1002121c30c86f30dde149c0c381910dd214941f783ed06d61efc3db8c3f188254fc25885f71532310c6d3867329c220645be881311ce311428486b49b4f0acc9158bb68f6f074c3db93e324a51ede0e987bf07221edc72b47bf8ac20d346d647b783a6182430585fb07224f8c7158dc30f6e0ef466347b78a4e14a41018d171c5638c46d380b1084e1efc3db4e57a7c63922400c1d30a4e149472b88010e16500430492e109020dac0cb85491a61500638594dd29520dac1ba83e32802502c6c048019cae149c40083f0aa13542471b83951c8550062938525002e257c2a481c900d14ee67248eab08aa10ec69692771d2933661a0859119b1395e0e985230a4a395c1f783f106820e9c1b5837327ce0d349dc9343280215e4203854109b23b249ed5401abfe1824a0053b99cae0fbc1f8836b27ce074c1e693b8a80318140d48480a7730fbc1f8836b069a0dcc1a08523193a38dc9dc81d71a96370c2c494011c6211e42718714a803148c64e95ff0a4e14a421c8603016238f421384df0f9e1c543b88651280218ea9f3c1d30a4a16542c8934327ce38dc72183950bee311c2a085490392136454e8ec929594f9e0e985950b220f349a1ce491d5610ec2268e9509b23af272bc1d30a4a4d0c9f385950b22502c26c83e30a82395c1cf8c471cb3554c72c8e48aaa70f34b1153e783a64d0c304870b29ba17b42f793e70af154261c8838f1d49502e0e985910b2a4ffe9298e799cf20edc72453438e164d0c97053e78e16005c90893e70a8255442a485112a9e065cab3848307c63d329f3c5251aad4ee6990871507de19541d38578a4a70eec1e68e2a99ef1bf437d95f0943f14a450cca1f082231f230dc6fd07d512b69298a188853050401641d399ee12b40e984291926186c752536b9b020fac1f883a7034e58042bc4e57a6d638dc1c18e56a6d70e241c78e24a6871c141f193b909014c9e2928406a5eb06841f284eca5c311fc23e81a724cb1c2c1f84ec9ab7a19449934025804a15e272ec40b132533ae15d84ab1cb920061b588008eb314a42938c0f2aa22c5417c8ceb0eb21e9c9384ceb8a4e14a49468aad031e061c4f34c6985f2288e0468d649003288c4008c409447102c2048a228cef149c33b84091003104450146778a4e31042058a228c37114c721442983a6149c2948525090e186c2148c6f1442320420b8c3f096e12d455b867719051ed61f583ed0e1610c60d38484885310c43da880108520e6c1f583ed0e0a068427644298f6a10c463483eb0f6a0d0c30d84ad0a4a33ac2148e6d9b02355e4b6841110d933ae2948cd38a4a315662a8c7698d30e6c4004c558a5214942088a18985f1a6427648018c3614944008b11988e104450248018c3637da3dec4e509ce1c149a147b58a56149430d852918aa33dc3da8c690c3a319c25a8cfe8f73051c97047b58a56149430d852918aa10c40e984ad19ee4b2c34c87b909da1ed40a087bd096e33fa3dec5250a562c445528cd3019638ac68783bd01ca010c66347b98a56149430d8cf7095a074c21887b925962c442948c550f7a12dc6758aa519a6032c7158d0f077a55a466347bd8a56149461747b98a4a14ac9658b110a5231543dc84b71aad1ee629485250a5631542438aa50196355c25a8c671002397230dc4310f7a1ee425d861b1cda3b0e68a85291d8630f2736c7b9097657143de85291cda2a5c74dc409156139b63de87b909761cbc30d92811cda39ce2948b0108122c62736c7b909761ef424385291cda0be44f9cbf7081627ca736c0cb031e061c0c8926513cd186e3dc84bb0f7a186a68ac72d1a2936b673983b71c8533ae21881d3095a33aa3dccdad097a10c40e984ad19ee334c3dc8ceba3b233ac1de8e729b5b1ef497a861b0a2239b467b861d1b5939b62948ec89b5b33dc2948c3d081636b230dc5270a52))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc23087511da213223a8c1410a52571474d44618282074c9f584e3250239cc0e98487250218640c381910196044c3a887d1231a13bc1a384608cef1a6428887150336151a2dbc1d327d61864377818f030e1ba42948c3b1602571454b80cb0b6e3b0c61e851123b916de64d82f917ed138e94081d30c321bbc0c781870dd214a42a4854103921444a848bf716022a5c61e835385f2326a16dc1410a4e14a461a8a170282149c294841718e1050629381410332069c16d835309c6152425784b1163d138e29385251442320c2db84758ca212d48ed435385b6050404e809b03a61bcc293818703221ba4292835308ea30fc1b584e30cee121c3af46778a4a149c16d835308ea30fc1b580670ced1d7e649839e8cef074c30c8527030e14943358bc92afa305a335cd552ab248aa271c95f12c218642ca839f090e12dc55b921905660ae45e48b8f0cba01949d244758a4e149416d8ccd06a705040cc8549095e19dc16dc141035a06640e9852305b657fc1a98549250212bc25885470a224f6c31a857b2816074c31c824927d6026c1f284d908ee19ac203cde31c9202541bac3cf19e10d4e0a081ad0a46074c16d95ff0a4a0d4c1ba83eb068211d423884e3080e4f9c9b544e382820b6c1a9847508e20dd41f584d90cb206b429181d32bfe138c00b856524220e7a353c3311a7219c2271c34103a6370c9b5447983a63a841e583d31c6e337c2ca92b488eb0b6c0a0835306ea194432e92e1090e11d425b81d30c321bcc0c381910dd214949b7847908222784644899488f32f3c6448abe88eb074c29293eb08ee2c421bac70308f24bd21a9c1ad034e148c38a8353067e0dcc1f2836b0a4a101ca05932086a7121427183ea85b705040d381d30e160fa41f38483090a0d0c304835309620b6a1a9c70b0282069c1f4848503a618241a183e703420b6ca3c940b0c690b6e292940b1cd905061a982db11ce20041ba84b502820fb43af83f086eb1a9c1a982db11ce20040e98d4b27d6132c07e8de702820fb41f88dd50c12136466c87be8283379c0e993eb05b61a9c34c8801067e11bc23a83750f120f8c92984ed0f7a05140a086cf1bc600b23c4c69903a6148c1f787890e2a1b3c0d184e89bcf0d4c9934d4b91ce14941b583ed07e2355c1a081d31a96375430484d91b02370e66c8d7f8b2a1efa6a5c3a906820dac25b83810d32074c294819f08e604142748a77005e1b3c369811b01ce370c6f183cd1c4a381c6bf8d0f0e6a1eec6a5877104d6562a6e1c1d30da61b3c2ca92b50c76182c93695230421369e9f181d28d4f0d4c16d880103a61a9c25a836b0c720fb41f893e9192a369c2ca92b5256618d430495b31baa13842908197061e05da6d3c3a906821efc26c85211baa04146f183cd07aa024c6634c958aca15dc31a47bf9b4e1efa644c2b324311a9e1a982db11ce20040e993eb1b860e9c353867b0ebe1e245cfc5910bc91d7e1d483a70682074c9f5852507c6101c23b883b188e369caa98b9e8d4f074c9f58dc306a60b6c4008525099603f43af86a71baa4fa462384d91cb11d7e16d8dc307520d041a9880103a6148c1f8846f08ea0dd43c485910c6a15dc30395ff0346328464e84e9089214845cb8c9486a70b6c400848703a6148c94084af096612c49f583530ebe370c6f383f108ea32243c4cda70f11379e1d4834103a618e412493eb07c61a9c9f48da71bce18d42bd85650cd62e7e75e84d91baa378c082466b879a38947218d4b0cd62e7c3dd4de787c60d040e986190de6061c0c886e90aee18246aa8dd5020a378caa98b07153a2eec06582b32985378e74a8e4908920f3c696804319e1370e1f792532816559c73c4ca78576486264dc50d2682279a3afc35303a60b6c40084af27d612cc94084870c321bcc0c381910dd2144468a8547032a03b423783f10d4e326c2088b07153a1d7c5fe4c9b934a26344f7875f819658421a9c1d305b6200425793eb09620d4c3af85110a8e0654076846f194d1d7e40082db06a6074c25793eb0962148c3af84ef0a8e066c64d86a72bfe18d42c88da787960f447244c9b8a1231423afc80105b60d4c0e984af27d612c43af8c9b194f0fc43538ca5989a10445044c9b88ea0f8c3b9475f90020b6c940835303a612bc9f584b10966148c3af83f108ea1e24644c5910c6a38acaff47898f12148c38a84df0f7f588471e475f83a64fac377818f030e1ba43538b09153e31445f480cb05e63134aa9875e8f1332741e68ca686a7074c25793eb096234549f493fe85b7239c40081d30a4e1e2416d83ef07da17b419f836b1bc612c41a987bf163f398462143538b2a0d4c00b85788f7f12c425984870a4e1efca05840912c615e23dfc52719111ede2d48e1a85b7200424381d30c321bcc293818703221ba429282db095e12dc25a87bf19062adcaac8d7124310b6e400848703a6149c29293eb05b611bc23b8c3f188212cc2588a9918862f2c58f42db83a64fac40084870a4e1edc6f184b305b6310c644ca9917962c7c6204bcb85762fe258fc5271886074c30c86f30dde061c0c886e9298619cc06588191606204c0e392cd0a8e311427795530d69239e2f7837307e10b6e16d86a787c611de72983910716389216dc8011bc612cc29183f105b60c9423b88e71c8511de40083f108ea148c19287150b9e) (ReplayFast.packedGroup 6 0x12cc29384ad24561e3e3c782bb056229c23c7cbab151512b608d84070e5a1cbc0e984790c32182c16d84870a7e12cc379852703221ba433988210eaa12b454595ed13e919de2938be514fe2fbc2d48ceb1d1e111475b453f8df61bcc29381870dd214a463a8c0f18e619dc65485290a4e303c3c789a888f3046c203872d0e5e0b6c0e9860b0df618643778527030e1ba4294847918ea303c639853f2c0a13bc33b85b70f1f0ac496f8bc48cef149c29482e705f20bb458a91e917d916de35c92ef2a7514fe294852718e6303c55689a90946074c256c6190de6061c3748bb088f3046c203872d0e5e0b6c0e986090dfa1bec230836b0902487492a81970a8613bc23c93eb2a1111e60e986190de61bbc29386e9188631046228bb715320acc25186731d4a20642fb955c880f149416d852702361bec37e81d30c1214a4637846106d634c216dc1d30c12046c37e86f90df614a4292853f05b613a4759819f095a101c2408479162e142c744843f087634849598e3c880f046c37c86fd03a6182416d84e903420fc42b784070f7e1b245cf44ad82361be437e81d30c1214fc16d84e9032a06841f885610e5a150ca0187bf080f0e5c9f542db8a52149420384ad023614ec16d453f87d64bd41f742db880e046c0e986cb09de18242b0856f0dfa063c37485290a26179416d83eb143214fc6098b1918d2286a29fc1d30bba19da16dc11b03a61b2c397853f080e18242bb85750ad21c0437e86f90a464bd41f784e1075206bc02c837d05b6018c8fd42db8ade15842f2851303a6182430c86ef0a4e063c0c381910dd214a42db867705b62ac46098b1918fa128c17c82bb25b50b6e2b785610bca074c30486190bee1e3c16d84a3079a38da16dc529156a0b6c51f478f8c124acc6938ea5087e3a3a33bd3431d563a54959843f1a59101e08d81d30d9618242bb85750ac21bf437c86fb0a4611841b592f507de13841d4840724aa120408286770e5e500c3b9c1d327d654249a183cd2aa6561c71b467783a64fac36585770aea15bc2b485250a4219dc41d9509188e312c2ee93428cef182431c939f01c23a0c71b84491a39101e36587010cfa14ec203852088c310c41f8440786d6357c0e284ca82bb080ca1d414183a61654a84411b8a5205042308407259a1dcc0a0815d08c2101c3c781d30c3219dc382811b0a8e06540e487d126a213a430492690052257c6c047d18de6149c0c381910dd214a44d494f11559046e33b8461080e4b340a081d30a4e14a428886cf0da625344a58c71023610245c38c3501a24a3407387d08cef101c230815d0282149c2948677123e14444d4928d193d247e33b814102ba1184203866103a6148c2a08547032a06640cd81c907de0fc4aff84c906820db41cb891f13521a641d384e92bca15e24d4c5270a52303c15d8aac923f074c2c887be8cef101c23081d30cee16542c8891f0a221efa48fc40703a616542c8952508c205740a086f30a4e061c0c886e90a522acc5c3928d29c22ab233bc40708c205040e985270a4614a44d48c0f123e24742888d150cee0e9c2a386050af206642d283f093531bcc0ae86e903a618640a08461080e1e3c33988230f5e061c198478f8a4e14a424384a30a9215040e485111559101e294840702822862203c461028214a44d49281080e1dca2fdc82f09c7206ca73440783a6057433084070c6a181430486070bf635dc31c82490a4e148c29484e30e2a043c6508c990162109c3e7878f1b5a08a2271c4611352074c0ae8661080e18d43048607028227cc2a4819509da0f8c3af81d327d6138a4f9c40703a6057433086350c7205043798529090e285c2649293143e27cc580c2b129f5287e5da8409178d285e23089a9080e559c0e9815d0cc218d4304863902821864377818f030e1ba4294928d142e53dc64d82e705e608d45ed4a1783a618646d382da9353050470f440788c205040e985270a52157c2ca8591080e4a0463a8c710bba502c724909b06e9101e0a085290ee626a450b81d30b2a502c1d484d9080e0f541e68ed3198d101e0e985950b22101a16dc6ef031e061c374852915122ac417c85dd05b6533250bc9a909de074c0ae84610282186437986ef0a4e1ba42948c7518e2285c2a48487143e303a559c1d30b2a15742938529186a086423b4a1fa9ee0be45569257251a20bc61a881b0b5219ba50bc5270a52072460794f7155926a60e9895f8b2235fa400c6070c123aca3c4c1470f7210cc3c444618a4a14a423047d183a634b41ea83cd195617d468746898d123af23dec1470f131a94170475990661d463d7832e82bb1494294815d08c3050462a42db9d2a1124724415d8282074c30c86ef0a4e063c0c386e90a520b6c94684610a82554427785b70ea21d645568c0f162a285c63a862f170e023415a815c8ea313bc946814103a61864377818f0dd214a42888a1f0ea228fc544899105f24d049df47518282074c377818f030e1ba429487510ee726a42088b188ea3186464d82e705f60be4179891f16e224745ed86310c5250ec6c081fb2bf21dca2dbcc731566305458d851106a631fa230d28d0a4e14a425d8c7315664a0458d850b0196118428885471a42065498980ec88c314a458d8ab30c321bbc0c781870dd231fc64d82f918290b6e0a081d30a520b6c94093eb09c6)) (q (ReplayFast.packedGroup 6 0x1f520bcc27b0255046e29581790236149c60284ad06ea14a4293811b0a5605e462984b103a631842598aa3090e1864379818703221ba46534179846a0d4c256811b03a6063c0e392cd250204f440086390df213ac31a855f245a48f413d8178831f08d425683750236074c0c7872d0d3234542a38195039213a4304847708f21efc36892ad273a12bc03e84072b0a142c690815119c911e6304859524224fac00a84af24d111de0738c6504f64e7436e418f846a0d4c25683750236074c30c86ef0a56063c0c386e90a5211e49f593e90f7d0d4e1ba84ad023612c4758423586ea12b408d81d30c321bbc295818f030e1ba429485130a2211e49f58235096230aca208476846b074c25685290dd2061c0c7852b0dde186408d83750a26144423c9585095a0dd428985110a7e12cc0e985290dd2061c0c7852b0dde1bcc30c811b08f24fac24385231aee08d45558aa9150e2c049158a6c846b074c25685110a521ba40c88187031e14ac37786f30c32046c1ba851308f24fac29186350c72156c1a98c9b05ce08d4579455b98da303415d855a8a7f074c29486e9030e063c29586ef0c32046c25683751c2a11e625784bd0a7d0dd60e98375085316546494375895a046c0e986190dde14ac293818f030e1ba42148c0508f21a2463186072b7a074c9f493ff02360eb491d85c706e91a2608d81d30d9e4ffc91d83748c0f072455181c706a62c3a23cc52b0236149c2568c0503a6186437781870dd25814742854115462c3c397872d18c2317c23c8c62885310a4291c1d30b22157c08d940b245a0dd2214c4ad0eb6542408d81d30a5614a429185690852065c0e48607161a4a0c57f4607895a1a9c08d81d30c321bbc295818f030e1ba4303928318662fd41a98a948c0f12b4353811b03a61864377852b031e061c37485290de9148e256875b0d4e046c0e986ef0a56063c0c386e90a52148c3038c030d122c323adc5131d091a2662d86190a1a0d4c17c8aa12b8a18e462c92930b6e0ac45df460783a6181430486070ade12b4353811b1d9212040cf84ed245a4fa41ba4523895a1a9c08d81d30c321bbc295818f030e1ba421481c9038e148c4a388ab11160d4c48d45238a521ba40c3818f0a561bbc0e9811b095a1a241a186a72642148c2bc46a78e5a14442a045238a521ba40c3818f0a561bbc0e9811b095a1a2421481c90336186429186350e5e150426c86a727fe170c38a86510deb300c62d835315411a9e25681c7023614ac4d3841116251a2621481c70392065430c80ed0c6a3b2429fcc0318b62a841a98b0c81db144407644298a92150cade86cb0c690dd629f83751c9105160a284288cef00f473e455b8196128ca61453f87aa0f3466344ad823614ac292875a88c31d6435b44079c2e381c22d8d0882834c8466c84ea8237050408d846119ee101c2928df716211186294840719a505060e9811b0cfa101c0a086cb0e610b6e26584c706d611820a0c1410236074c9a282db0f7e1644364940285b7046c0a0934505b6074c2ca92b50ab618d43648688880f050416d811b03a61cbc39684070a764d141d38b9f0f7e165431a447985760be435394652a75101e203814102361cb439782db03a614a431a93e90b2a502c3df851308f231f4aa9934288f3074c9f487bf09b21864377818f030e1ba429493430bba0f3458c8c131c6238dc17c843f2999101e0e982db02361cb439781410df618d464a94dd19ee1c04291840701fa0724b029255025610ac26e960b01361f2a203c1d327d21dcca054141823612b43968479080e198416d86fb03a6149c31a8639028214ec3e8853f095e1e3c91594bf2ab209dc37a86771832105c4fa46778a4e0aec33b8abd15720bb43db47d1935212f45594141823612b423c840705b6149c0a087d11352019c55947d18df614fc67b86f597962a62338d22b2ab24872256c5250a4e046c20384791a62149c292852918de1bf437d836b267e118455b95591ae111e6203811b03a618643798527030e1ba4294852508f231bc2568c3f19ee121c33988230f5e0cc460b44ad88f2101c2938525095a305c3538c80895b101c256881f101a11e437a85270dd21494abd8c80895b074c30c86f30dd219cc1ca867088f3101c294852708f231c460786a703a612b42c88dfc88f3046c29384790fa231042578cf68fa311e408d872d080e198416d81d30c6a074c30c86f30a4e061c0c886e90282121c2599219157111e620381d30c321bcc293818703221ba423c8487096619cc41187af0fa2486454547d1830e1ba419844798236101c16d81d30a4e33dc23c8bf9095a16542c893b90d4f074c30c86f3030e1ba42fb86a6895b046c39684070cc20b6c31a81d288f3046c39684070cc20b6c23c81d2880f0b6c08d84ad0fa2101a256c11b095a1bf40e985270a4a320c33e95f31a611f4625686fb0a4e1cbc60d853f15760abc0838bcc8a7f12cc07e81c9294204aa203c11b080e12b629385290a4a31bc3978c72880f101c08d86fd03a6149c2928c830cfa57cc61f8df9072a37c2203c2db0236074c293872f0e5a101c67b8c4308f3050431a440782361cbc2938c87095e289462142db82361bf437d81d30c32149c305860905b6101c397872d08f2121c29f846106d62c7c203847903a6186408d860b05b61cbc39684870a7e) (q (ReplayFast.packedGroup 6 0x87c13f414f84163aa410483d519b902b61e68ea9041602b46ad87f11b9600ec2c783cd1d52384c107814f0e86094c0f087670f0e482403782c703ee335c92885551d0239a4115860909b2029421a420f9ab61fc46e58e1304a60f34754803b021e06a40d6819b034633741038db1058e133c6f7414f87b23a7a056cd5b0fe2372c01d858f079a3aa4651810f06323abc12d85ff041e0a3470987b10ece1db4904878710161e8417e86a90c4a1d0c2ff82c70dde2ddc92d822b06020bfc14982950b7a16fc10980ad029e3b0217ec3cd1d520bf43a1c2051b610bf601d87b10ede116474f876d0f421d0c3b3878724121fc46e585ff04b6328c087831900de0b1c3778b7724b649441158293052a16f42df82131cd202b417e87bf1d250a361e6820b1d51083e6ad83cd1d523374146820f1c250a361e68ea9040e36c43f88dcb00761ec416387672412494473487bf05191fc6a038e810fe2111c75747f1a80e3a041918c5d0892346a3e8d3f704a648243b392b68f970eec73447bf888e116474084d91d3d1ede11090a28f6714c498347998ac217923c7c78515851e3601f96128ee7067c170476b8e3a04c427e8d648ec31bac169473b8d3e53a237ac7192ae51bce2ae85690c791bbe2ff82c7044d1ba632986868d573ea422490e68d23565cad145818b023dac1e68f3c8d1355646aa4607873a4cba300c1070991177e0dd932c8b930cf40558f4c8b3f0f4c1e88f3a8b17160c0ed4587877a0f3c8184581879e0f548bc455b879e0f548ba455783b6154e6da8e5e8a9f3c142238f088a7f171c1d9452ba24a0e2c88d44eb8b9232ba26ad499035d0c9e1938f11076e3c52193c3cf077a4372164c3cd09a90afeaac93cf04fd0af62c7858321c908a62c385810b164742112c5812b4907d621d84531ead07ce87090fd08923e8a0f4c3d5079a3cd20f2c3bd234d0536ad68f5d077a4672086c5730aca1792055c5710ac61792047c653054901b611782a0809b194c969401da62e05da006c3250632043c64e8d490592092400e8e0504020824105830f062236946628e47283a0134726806d1bc216ec95b8767241207dc3b587b30eda1e643b787430f0e491c10982150b1200cc006406d809a393400e8e0505920c8c1928dc1280a09d429f400d8b760b3416785ff051208a40068009015620b4036808f036a06c415e408f811e06fc570404d803a38141008da50416391c2dd8209198a50746a482c904924adc3b3920903ee1dac3d9876d0f321e1c0879247042608542c480330622073c64e8319064a09dc13d8dc11a1a378416682cf014e0a2411485570c021ccc026806d029a04343a5406d83261eb43fd806d17664aec2ef406d8e3a1c5c15f401d864600746d28d8f040a080c7148e470792331200ec2c90492352408781cf06460c9403682c71b8250142ec8e2f283a00cc19d81e51c9a31743058d0d048e05440548015003a07643b3876f0e661d34027843f01a6388c71a810b1ad5079603682c71b8217646a48033064a0c8ca028e2f059209242c687b10bfa1db440587991bc207940f486671c8107a674382be83cb352403682c71b8217641928323280a38bc01987b10896343405b84eb1c6a043c3b3878b241217f42c6833b283a073c0f487f503ca07d20f4c10f0aa207c40f49413009258a4711406d864a0c8c1128dc1280a38bc19d8d490bb200cca0e82c90492043c0e78c9d063237840ec87670ede1db490487430f4207cc0fb8215042616fc29581e305220a3c39d806d014a091c3058e4d05fa053c0c987fb064e1aac17f42fd8602023c17e86ab037e481a295c5d9059237841918701064a1c3c720854f04f214aa2a7c08b05ce0c8c0cd81a3064a34340bb815115bd089616482491a92043c1128de10512076c2a6854e844b0b241248d49021e1d9c3c38de10512133c0028224859335240878323064a156c16485531c0a094c5a94553859235241008209041636946628e470a474f4c904876726e10b262ad8d490646148c66280330592096412d82531a1a3934702820b1c8e167c18b86d30aa5167e1058e4702e6154e1ee8e3a8a47080c104852285930c9418c810f193a35242ad8de1051207645938b550ece1e2c3c389c516ba06fc04c85eb0e4e154c1148009026602ac0f581930ec2167c3d68835059257622a9c099037e154c348860103d61bdc3fb8835009a1e943c087612bb20b2c10d455b86460c946e08d9f280a4d5c29fd4351c5d14ae72686810cce2e82291d4211c0913ae1918325280a08fc13c8e2f087a393226ac3cf07963d8a256d215007e47e40748163244511e623c8fef22da11248d84479a9ca115421f916488ef06ec0df8994880f358441b8583080e11dc1c084790bee083475f4477880e11dc71f8daf1cde345c1dd8ebe88f3101c23b8e3f1b5e39bc2cc85af0ffa200c907877123ca00041bc94251cb511de203852f0a6648ec3c6440788ee38fc20394691cdd101e2038583106d101e673807108ee38fc01981cd23ca1dbc1bc8e5b066e0694203873b009e0d5a23bcce708ee3b14a298e8b0892069223bc45f088e348c6678e8a880f02a40538dcf28c63a2a1bac71d056e1fc43d494b70f4d0d4e2c99402846b072409541d3827a071c289817a832313dc412418f89f24cf20c3c6e50dc6107423484d50fbe) (ReplayFast.packedGroup 6 0x448261ac5750ac63162617c33d068230bc8b746b1867a0d043589155077a3cd21e3c3c7187a317a579c26d04d63fc21e3cc3d0aea0cf41a08c47078e353c44947a18f424382577caf315dd224e9ca8c3522aa0f2479a43c7912630ec8aa83c71e69317e015801901d6303a62dc5750ac618f262cc63d181d314e853825b2219311617c885c987b30f4615c34118561ac46228c5302e231561db919898a70d043588c47804e006404a4c45876e0d041a1919108923f5a497c33d067e0d04823904107c20e7c49783eb07da218449b86fd033210642a4893498870cf419f839e986b0f0461a4c3f8b0645aa61ec33d206a0cfc8a5824910ba45ac870907d0b36160c0ed87670ed21e2c3e4920b1825306e19e8341068644bc89b913f183605c42248fb498770efc1ec8f46986b0f6c7a34773845a0a8c15087030ee520060158019100130ce39792e6985f3d7c1e1919e98570d041a183bf0882464260dd5331e4d306619e8341068645542239190982f1c0c37c8682982716849604c0f867a0d0c954916f181b3fc422491b2980b1a04601c7030db12fce47f8d5512b910c621883f297df0d041a18c2e97cb121cadd492781fa2f9242ec927082221725f6c51117910a3617f828c97cb0cfc1a184b308fd2f8e19f834301e203cc5ecc8f31aaa25425e6c50309e2212c58d886a979722946aa88b097930d041a193fc978f103c1fd8940978b143428088b8977f03f423f4bb7896a2ed632894dc976311248da4bab845a09fa5c6c51316352e1e19f834301fa12dc23f4b778392576a5b6c2f327852d4e0cf819702f52ca619e8343164f46b48b4844723852c961a184990942127c245889512e616f44a84b1f8392151a58dc13d26a12c6628484f512d52c5e0e280dd02f52c569bb877a962304dc06c817a961f187425194f48e0f190c15d93ab0e0e19ca586c1c527192bfea278efc95e70be41114aef84462bbc9fc4aed838a536a3f5c2ed0fd52b9633e873095bb40f487482651f992b46568826d05192b465688f8104ae3db2568c25504de403a55dc6cd0d8e1c5255ccfa721ca11248804ab78c621a1255ac30925612ace1538aad8b4a197410c4aab9d8e0f6c6744aa387b60f0c73b4aa195423bdc01a9030954300cc01d8f30953316943288218952b170c2e2871495170f2c1e98f3494ff099c12f914294eb52ec52180d114c529c63298a6d8e561a1a51fc6310b2d2896a8f8a2515da0be45f94a2585d62c9250fc1711d09286650c903b076e412a50cc3cd077640c250bc55f2601222e3979550901b203444582af05562dd24fad035209a11247bc49f3893a31da405c80b206d26a608087ca92bf363c1818bd8928f1c2c37e86868757026c1d5491fab3a418481d857d2071246e313862d0af124565c9840f13a9237682b866720b522aea2e91c49117298c1548a8e906b4cc441a8fad08a63ef241ac45508ae44a2416c2fb17c5207e08084809033437c21e90e8901b2d7453a82b5175d07d60fa8f51088e3d7a405c80b1ef2415405c9274901710ec226904f01723dea400c17301d51fc61ea8f008ab7156c3f88f668fa30f343e847f18ab60f3479c47d1877645623e5c65109011efe7e4845722ed1ec60e485488f430f34885476d879e3c723b2c3cf1de11d0e80e866520411ac61db86b08ddf024463246b1879e3d1a1d5c3ab07dd18963678b9e8807100c55345bf908248aa2dec0fd0ca212e424045bb8b3a50aa267c5cf09be0eca1aac60d08690c662ca863c8603136421a42ff84b609b41388f8e851b0a3412c826b21750a367de82531f35083e8a2845f224507de17592bc829f55d491540ad8abe15bc31e40a7814e053c70940a7815a00340cd81a305ce083c68d80a7050607dc0a885f519b90a0e2fa817683ef0a340fb83230e02066c141854515b20bf62068bde85070a0c05382e7015a003419185f50d9e337475482111b1e0f24734428d841e346c1358d5a8507029c1078d1b05ce07dc056800d0646066c0d185f519ba05dc0a88223a7da2bbc1788ae4814f083c68d81f706460c94757826f1ab600dc2c6828303c21d9c3b882231d521abc2258b6d11ba2d845948e81280e372c05385ff058e0bf2111c20f1a363abc1378283051a088a141c2e7015a003438487010db2164c8ec870905ce1c0436c820f1a363abc13781f7015a0034191819b034633740bb815115a2112c74094071b960a0c1638db08447083c68d82e703ee0c8c0cd81a327de3372107cd5b015a0034959832303ee0c949ab8dcb04a60b9c384870103363abc10785451d3e1b6c35884ff1729083e056800d041e3a0405c8eaf0b1a0c8c0fb832526ae372c2ff825305ce1c2438093d123ae3aa436c8cdd0d5e2db401987b10fa223745b08b2904461d9c3b882fd8eca36c2107ceaf064607dc19293571b96094c17380ad001a06a438487010e1e106c24093d11d521b643578b6d16f22e34175841d041e2b745c88d8f23fd0a360568d29001907de1468eaf03ee372ca038e81015a00342258d1b2822158495c428d83ee372c056800d06460c942ca860b048e005495783550f963aa2107ce131b620b1c056800d067a043c38483230e024f44754821123b248842c485bb0bea15742b295f71d5e3a8c2ff86af0b3a245469541f783ee053c10f827c83ef02b400692b3029e)))) (q (q (ReplayFast.packedGroup 6 0xd7c1b484a71866172420f88b90a9a0cfc1a1841d249a119c8c044a786d20d7c2439605094a16e42a644a589121532212d4c70f3d108e1af833d068647547e3843f22c1107e243841f06d20d7c9d8877d090e0d7c9d884890916019c49a441f86d2107c2118489094e0d7c2ba8563067a0d0c2468be512e649e431a44238912129c1af8b1b0aea158c1a180dd0c7612344b9896724f225fc46f95d4883f25641b4835f090e15d42b1833d06861f0424f8951126249e4212895c86d30d7c24385750ac615c42b587630952223c4a8836927621f321b4c4a9116215c42b585630aea223c1af802b067a00641a180e5019647547e384391f850d7e1b4842309120d7c2fe806706be0da420f842286bf12941af84870aea158c013833d00320d0c04a8171287a18d45f244a78916123449c44a586d21ce4211442785f21daa1a7c33f068611fc0cb94dd0df60cf42a4839f094a121c1a78bb5094e2222211c4270f9e1fd43b1842312a11fd6623835e8f9f15c42b585630aea109c44787cd89462562213c77d06be121c01380190f9a109ca1e80948f9b57143be47c79032114c21d9104801f180c007477d80ce1df23e2c19f02551f0624d89588efb2c9449847638a6a15d42b185710ad6107c24e888e8e7b179c1f54739ab8a12a2358c395229916e6246897286bf16e4243833d067e0d7c1cf85fd964a24d22e4c32111890d7e244835e8b8317ac46245b986be12a403385b8878f07241e345b986be12a4245848d2b8a24e22a8c3410b9112a6254848f09162222254c4871885129e49a84a912710d8637d854886bf15341b08487067e0d0c23f819f0682537438184ed069e2ed41af4361890e0d842a6435f8a320d7c44a849b113512962438bb5094a129c2558972894b121c1a78bb5112a129444d4423890e50f44ae85750ac615c419e856b0686255405585dd08f2563462d80dd0846223a2a6c4870aea158c2b8856b0a9a223c2508c43126115362a6895100ce24c424f95c512b115362ba85630ae215ac24e8499111e019c498442792ba121c2ba8563067a0d0c212c63512aa02ac2ee958c8847121c24e888b12a1107e244848f11290f86208886e878f1cb42a443a5867a0cfc1a1911f08ca446a1b4c369090e2ed419f834308fe53741a7889b032e1bec24e854912e50da624d8369090e0d3c251889486d3121c1b0d4dd0df60cfc1a1948908fd0d7e19f8487068611fc0d3834129ba1c2c1f9819f0e0613b41a78bb500560064251849d12ce25144b9943d01ca22fc43b80cb011a0e8c771435d836a04c40ab435b8d1a1c7435c434f867e0d0c5df4333a6ee4a62115c47f0df65222103c653054501d63c58c12801f02c4163822b0efa4942005c13b05b9001e8958387228100161c18004800730ac00140058722461a001c6b106660cf419f83410686452c8aa915f206a20040018423000a3cd44978c3b009e41f2002c35d069e1ac2001c35d0d620cf481a8801039a0d0c8af834122aa0cfc8a583c700560ccc03a916d0b1216e40028007000600cc79a91d7186a002c3b187cd0e7a109c1ac83a4801717f4301800a800f0cf41e3903500ea45b42c4835d0d622004199833f22960d048aa834322be00142dc802b001e078400380710ece3cd48eb8c3511aa21442fe800ba17a09e48b740058b7216240058005084a078446a876706b6484c1d2407586ba1ac419e903510020d0c8af834122aa0cfc8a58207069e3cd401980750a9a15442aa81e10ece483c3e3842700120f841b44075867a40d4358835d069e3cd40198075100207341a1915f0682455419f914b078e0ccc00780b1084a42f4689916f0b1a07843b392130fea0d6c1d2434f804e00641a742078d6201d419e9035100207341a1915f0682455419f914b078e0ccc1af835906c2108420f8207074a1cf461f8762840f0cf41a09155066615342e08c3b040d0d76358833d206a20040e6834322be0d048aa833f22960f1c199953d1f8a02a462a916d00ea0d74007854d0aaa07843b387c715e61cca1aec5750d62303c19e8c5522da4f6c5da834322be0f1c266841d06860cf48af915b082e219a007c1cd0e720d741ac800f0e661f3c3b38c5e8e7307341d28c590f8a1f041b087710e72317e665842680eb0cf41a0807522a9316600787c50749315619e83410776455261ac33d067e452c2cd916a90030cf412488011f8a303c61a826b0da64482400c249067a2004890825f21c101d603a8071040d30f61c5916a98770734019807125ed306e176885c925f0cf461f4207840e3cd246ac1cd0b1216e49d481e08d630f1c19e86b111aa40d419e8c3f06860cf48af838100420064034844322de11147e28c1b217a24bc8fb4c1b8ac632e40268778925f0cf419f914b049a076c3b3878b125e41f2103c207213d2bce1b0842690a307341a1833d22be0d048aa83330c0602c43fa87330b7217040388850925f013c2d081eb050e0a243bc90bc91ab0f1c358833f068611048bf8387235d214684f8f35040e45b2358c3c7067a0cfc8b49185070e46fa1e3c33d06820f1c358885118aa45a2428c4ff16362c6458d943d09ea2582358c6b1078e30f40b8892f10a2103c46a943d186924be35883c702e224bc61e8575067a0d0460d826b15e63f147eb83c11a9e3fba60dc6b1078e05d4277833d1836) (ReplayFast.packedGroup 6 0x1ed2066c02b081e21ca015c02b019a064419e83411e9a081410583f908220cfc1a0834924c206841f688628693104442c402b832200ac06680270032025410185172622243420c8858819b15342ba8563067a0d0431a80ab019a18742ee91ab076e45e2066c02b03220cfc1a08343122e1ee428f855102ea0fe44a483eb0e0a080c9c4402b8a9a15d42b1833d0682033431a80ab103a0d241b4820304120cfc1a18349074a064448b9507083a25746aa857500560d041f0813b27120b74218824312922c5c1d188fb21e90f861a0833d188e20721a4c50b0a1217f446140cd819a0d24102820b041a138c27a83e108cd138e34d8bc909c61b6c39685c889c74c445e488b50a16158c42e854d0aea0cf41a0863b2b5e23c4158841fa3e23c6a1f0c0cd0692082c1029261032a06840cf841d07c21cb42a343e1867e0d041a1840d12a2121438583f307f225021a4c0cd067a0d0440e80270032080c9888094819b2f240c8833d0682242427a8349103a0e9406682090dbd0e9619e83410686464c8b083c1236903362b185750c76092430c833d068206445e4890909ea153438f8179067e0d0c20e890507c2191420f85db074a15c4985848528b603bc07e8883056619cc41088170eaa1e4c14d8cd7019a045a20fc341083e468a1a4c4f5032215d4015833f0686082c1068467083a0d244828d55048d119e19e83410686464c8b083c31ea50d2627a8191067a0d0420e8905083e430c8ab913120922a841a48cd6883f0cfc1a0834307461ed448143e1867e0d0c4828d5511c50e961858311119d0da630e952e86bf4aac42e41918a9a0da428483a50322217425384670e2e05e425394d911e620bc15884e2869f50bc947915d07923cf20c8c54d07c217041b483a506be2e342ba85630c6a0644284861d0e2e1a3c19e833f06820d0c3218645069e23bc09a86b524ce1ed420f419190ba142430e871702f25364417881b29ce0ac443f88f1124e0644477435f8a121c5c0bc835f114a217415885fb29b10e961b485090a9a18742ba856307c218d40bc802b067a00641a18721074a2c6c9458ced16510e962f48721067e0d0c6aa83690a12153438b868f0b820c7439c8b8d116214a41d287f70bce22f239cc33f068635541b4854d0c3a15d42b183e10c6a148474b8179185e05c460745e98e420da42a685c106be2e342f484668d6b0edc96387dd10520f3435a472186860da4284854d0c3a15d42b183e10c6a0cf41a08721234a45cc1e183c11eca08348e7472186860da42a6861d0aea158c1f08635067a147c2a8817502e2306c89e43a58e2e0e920c8c5090d1e0cf41a08343083a06448b391970fba0f0441486b48bd32174253c68f03861faa1d2c82929b221721b4c3e1067e0d0c1d28d5512ba14a42e088c30ed615341b4831d068217f4253896b104a1e8c4be871f0bd21fec39e8948894f0f842e084a7118517f62778b1b163117a618e871f0bf90e961f085c111860e94253cb8d12ea129c1fb8948894f0f842e088c306820d0c8ff8705067e0faa1d2c3e111fe1704461854d094e25d44b585e90a4e1dac1b4831d11921ce43fb874f0a4e1dac1b4831d02f21fec3ec85b912ba249c44f83a5056657b443d44a787c225ac29385c111861dac2a68369063a1c84278883912ba129c3b187e8894f209c0de84a7113e2e1c49e476b86820d0c345869323fe25aa3b1c7f711921ce62f5897c8bd31c7c4be45c18b820f842a845c18296311a2b8c33d068255e21f0c3e117de06845f6833f068215ae1f68bc710de0fdc43144e58376221a1f0c5c107c21cb419f8341259a17a42a3819903920fb427288ad07f6212a272c85d05d613ec2a681790aea158c2b8856b0ec61ce444784e511191ce639182bb290517a62f483e1259a22f42f484ef0b821ce42a647518e4620943a887e48ec7217417581b50a9a1c8c09a833f0686355449388fb065a1eb43ae87a302ae4ba4065888c8e7321741758723026a217451188728bd3153438f84ef07c24b342e086930a4e0c7419f834106861ce41af85e70ff620543d188ad104a1ed445845e7867e0d042f385e907d622b239cc85d09de0f8496685c10aea009c19e8019068206d417580951e9a1b549ed87390f5a4aea39cc2eb0d260cf41a1875d0f464a940c780c7089644f22fec5e9102917061f0854d12ca1c7c96688b50a1604bc42e886b05d6288a2dcc41d29790f862a6833f06820d0c2e085b907c225bc4b288390f6a25521f0c40d07c1172620689608b830fe41fb896e869f0cfc1a186430c8a0d3a2dcc941081a250a2a6c979082221da272c34106864f1a218c33f06820d0c3818705086112a64308419126d0da619f83430c860da2253c41312f91296181822d04f9119e19f83430c8619145ec442385e64a8a20fc33f068623ac6aa893e874b0cfc1a180f301e22fca1b4c64517e50d7e19f83430c8619145e5434f929a35544784179890e0d3c243835f06d2129c61984a5083e0e944ba8bc512de17040bc8719032a119c9a88960874b1294243835f06d2129c619841f11721534015833d00320d0c5e48961083a13e48b0842308a603ac31791b682f3121c1af8369094e30cc25285c1083e22e42a6802b00320d041a18bc5188a1c6421180eb08ce25849a884e5033e305c0bc83a5087644e2233c4a5090e)) (q (ReplayFast.packedGroup 6 0x17ac38c817905be0b7439c857512424f3c345812d11ca22a42938119268e247407285bd1929043616581d704fe09f42b8810d02221c842f5872703ae075491482dd025a0b7c345827f04fa05e49e78739049215c41908029002e039464a873d0b7a13e43b581b505f221e44ad8099268d1dae2b88321109222bc04c81bf268d1c8645d82f912f50a663d2877f0f5a0c8404c81bf101e0a640c944f98a52149c4a54111818e075c2ba80dd10ae243c4408c95037e081c47082af01e2221c3d487530221043616581d704fe09f40ea84f90aea03744898881192a4e14086890a89f30b2c0eb827f0c3209f4063872112f621e448988c10e4e57640bc87ad12d21d7427c835c8e431ae43d687a70eba204c3b5850d03aa145c390815a8ed7229c45d8179272222ca35cc71d2bb249c442442cb83ae09f413f857106421ae4496897b10f21c9c04c81bf059657643d6876b118204bc08d8417032624ec07780670542227407888fc8ed71ae443c897b125a1c9c0eb827d04fe0b2caec87a90ea606fc06380dd113a325410388fd01e20abc08842cb925a06fc2b88099058a0c840eb922901ba227464a820711fa03c41579369110e0b1c16587ad1b6e064a35cc6b910b61d562088924821b071c3b08171021a084235cc1d704fe186413e80c70e3a0bb43aa86b910661ebcaec832f109206ec06e88448d73075c13f861905da1c7434786b907a21ada3b1c7ad0e92028a3b0c72f0a8d1d56176871d0d1e07540da9271025e1eb43d3875d1026054c39086b68e9f0aa43db46378aee075c2b282490c6d179e2f385750e9d1cf60eb88cb11fa09f406e873c8e9f0bdc17c88a08ae7075c1034025800615dc2b285730ada009239ec8e505f2228a39cc1d703aa0b7c16e870329491c862eb871b8116084235fd54f04211af607782a08923075c91585770aca15cc2b69295040e124235ac641279517f67bf824f20190a561678293052a481a2fdc8b705d6242a2f4c85b10ae0bac42440eda4d203b22f3c8d111b60bb446645db85da57622e4c1d703aa0c2c94d45c18d321b6a2dcc5770aca18f22bac1d703aa0c240054571918e1044426456b83ae3e3412d8f6e8ac71d8414d4179828e05e22a8c1d703aa0c1c94d454d8aa2153421d843f1f3d15460ee921103e5153687e8fa108aa437a28bc6bf0dc61af208ac64501e21d4c3ca881b022a3b3433980c7274d139e33d867d0e29138e85590af0cca429a269caad25a512a622d844921fd11a62ce85830b6110e632785a686bf4aa44158be518190d6638e945506550d2610082e48687114c21e91608683113c226843922cd0cfe1798b78867b06dc0da81b313ed05e60eb81d50d4a0b9208cc1b50366216a013c4ed09ce1a642904021882200661fc898e800704641a0811902f2000c0138021003212fc034411982320cfc42e411990ba05e40018027098212ec44a81bb17c6046419e92e5110d0cfe08c833d02f21fbc20c833e86830d0408c841309a50d06254893482330d04085802100320464034434186820d24013889710e612fc20a896e868324dc08cc1790006009c25d896f004e13042348119067a05e41a088f712aa225c07a885d0e521fbc7c4850109e222f44be92cb12c90cfe2778bcc82330d6444b833f068635544aa80f310ba06ec0138653067a05e4010801900d204641f08753100e25ba1acc04d004d0cf60138179067a000c1ac84bf06be25bc20a887286bf0cf4209835e89a7105c43743a38c9616e21afc1790006009c1ac84bf10de105c19e435986b2225c19e8417108d0cf61ac833d111221840138349097e0e8a19ec06706b20cf444a835906bd0cf6013833d067e12ec1cf4359804e05e41ac800310ba12ec15784d310aa23dc20c88f289a705e4001802709760cfc1a083a5034e15aa234cbb7004d119e395957e87470e8c49a44318f2e1da21fbc7050db50d66010810b06b10f8639784bb0d0d0e9632982a68747105425443698e3614e21afc8470832225a1acc01900d10d260bc800283231074066c46903124922055c3cf088e3d3a015c645056219ca013c19106820d0c01589110f7202ac4b7802722b60cfc1a083430199009e01580ab12de0d0c1a0833f004e2554066c7b507ee250a013c54d00560644488834306821ee44b284f5004e02ac4b78349067a03348b0915322ce146436783bb22c903362a6802b032224441a183410f72259427a8027015625bc1a48643027615d42b180cd0c7618d4a1894a7197223dc07a885d247e0ac47d043498c860d0c1a087b912ca05e430e862112fa236434d94ef11ee16e43e987e906bd03361a08343076e465a055c02706860d040c8802b12221ee42a685750ac60cf4066915b259a18d44be80ab0c3a46f41e69166819b00ac066834912850336013802b06860d040c889110f7225940bc85750ac60e8c066915b06d250f460c8635233d0336013802b06860d040c889110f72259427a854d0aea158c19e919322a6145c31a897d01560f3430e91aa804f00ac1a18341032224443dc896509ea15340bc833f117a04c4066896f004e250c1d1800306d2456c4aa84d322f60d643f089370fae12f49d5889686d312bc1fa8936804f00ac1a18341032224443dc88bd004e0cf400c834106860254439808d0692456c79983b71e890d2619f83410686) (q (ReplayFast.packedGroup 6 0xb82390d02d04ba4002383c09d00590c1e183867303f637ec23b46f78126024408246e788fa3b3c32a82428d7f1a6436c46bd8e161bf434041cd839a35d235ac0cf056a123c0799263065116d618a817e8b671ddc609454b8b6a152c2d946a78b46577a349c4a3083a1c1a345c2b728e24f32001c00312bd19de001891a8ce7000caaf463780061e320a0c003028117ee00186768bd3000cafb45e780064c820a2c00302890076001801c8bb7000c98b45bd800657e22d6c00325c5163e00196088af3000c98c4563800654a229bc0031b0114a600193a48a4f000c5cb452580064cca283c003248913e6001883a89a3000c91844cd800647f2248c00323f504160018104805b000c0164477800615e21d5c5a927750d0e17c948525de145a190c7a90f4a1e543cd856285e300a400b80e8859f0f241ed9078842f075c10b88e4859b1c742ed42cb889e0d0a14cc2e715a10a5e25a95f2832715dc0c9429584f6424a112c58f04490a4e2c18536851f070c23b428b80fa2022036c0ff00d908ee3948c26843b0c1cad742158bda0eaa0fbc71d107906de0d889e68327195c11d41538e3a16b2096c4572b55046617482f0821b04dcaa340eda4d229da012c02510e203b4206886c804b00940868411259a103c4b64111837e1d143a3877f0f56203c373833081db0094966810c804b0094424841111750096012887103ae0754086929b10ae04bc2f4885b023207dc3d6875d01da5434063815307a6055a076c02503ae0754086929b0bd2213c06880ed1f1e3dc4126956281db00a400b80ea804b15c43aa81b703660264086811103ae075494d8321032648ac01280ed121e254c0978529043a1cfc3d2821481db075c91585710366026408681d525360c842bb802925761e9408d821d0e7e04b409780ed120d08760eb86bc842b5764391820712ed064e2b88755036e06cc04c811103ae0754086929b0642085410e852702620a2c48788f512ee1a4c39182b10c8a57643d68b5f03260a4c835428b8262149c2668571036602640eb81d5021a4a6c1908577005217ac39392bb0f5a1e943ae81930efe203c145828f11c20a6414987f7216e134421a90b2851f15c42f592bb0f4a1dfc407924b0f361c9c2938099021a1cb419086930ef61fdc14a88f90c86105c4768541095e23a2145c13109de4efa10ec2150eaa06dc0888411021a1cb447a897712c61c8c15886450d321444aec86db0f52186440d8673090e1a9a10ac1b7021a044439681d703aa4a6c0148017004a104448788f512c61a6428886db0c5e03ac46b822101a23e3a012c215099a06dc00b92af004a553c0468f23076e3c92109c72d25f106de0db82eb0ea906de0eb81d5021a4a6c208890e8223141c10989250222075c0ea810d253606da10bd2951109084e08881d703aa043494d85fb042606dc45d421383ae0754086929b02220bac2fd890f036f10642f441118922141c08888f50832214a088c5070222075c0ea810d2536243c0eb81d5021a4a6c20c88568223141c0db8525022215c419081d70426419c166821d0bd6085c492929d0f5a064c145906a843b075c109906702220b3c16685710a0e06dc2928321051e08742de87830f02064c14b86f6851f141c1658570842b075435f4213822215c428381b7042608542f384f9253a1eb40eb8571036e1494190828f032508562b88213042a149419082cd0b7a0a520dbc1c3036e22a22dec7290e4a2492283c1d703aa043494d890b116e141c2b8892310da0cf44b681f701321d8a283c08d10d91246248886d092210444b644f9881e13e4097884889f3075c0ea810d2536215a248c4f90bce124493e44f98a0e16f2088c11109f2248c45b857110da25b4925923303ed13e608884f90bcf216c20c892489f313e42dec849083222ea27cc57105d604bc94e87a50efe1e6c16a86ed04360b2e04c8291881a21c2088c1d703aa043494d890b10ae1064487410d8aee075c2b2810d059616f427c810d0ae2075c0ea871d0bce044442788d311ae06fcaec85290bd61eb43d2877f0c6e04b414882dd05461ad446646378ae2213c04c832103ae1c8435e8192822304342bb81d70aca04422dec4f9021a15c419081d703aa24b446d897b10f2256c31b8099037e14a410388fd055203d444387a90f5a1e540c9950f025a0b7448944f9821a075c0ea922b09f21a2c2de812d05ba1ce446d88fd12260ba43a7473983ae043491584f90d1616f40c185770aca1c742f3832f0f4a0444148c77f03ae075409682dd0ae20c8442788cb11ae233492585eb0d1e0b343fb880f0522428a345c1d70d16179c6de8d7b1bba3514144824d11951a2e0eb88db0b72478a2dec4f903ae48ac0868571064207542de88db12f621e447e85eb0e4e06fc15488870f5a1e9414c87390fee0ba434582df122516f627c81d7245604342bb85650bce16f40da92710f5a1e943bf81110e411ce62b8832103ae075415490a320d6425c149821303251c862b8832103ae213c46588d7013217ac0c9821d05260a3e14790a28b7b043427c85e70e3a075c91585710b7a478c42788cb11ae2284aec85eb0aea1e9414c93cb1199179e17b85e68b7b04342dc44f9821a15dc0eb856505972344088c63d23c504362b8832103ae00a40ea801704fa09fc165810d125a216c49289010132) (ReplayFast.packedGroup 6 0x6ac2968531033a32b466d8ce12892049c2628661070220dc2cc9599196506760548217080e14b42978d2f1a2102a603783cd079e02a467983b71b5e39ea054c5330a5e085c203944300de117c1db946b1cfd01c624e8b8880df01c402092af015201c437f806f0e1a181c33f88370a5a14cc0ce85f71daa19949bf419d815201c437f806f0e1a181c33f883706f214b429993810cca398c76a83bb1cfe0ebca2b84651d3902a603886071d5a0eec7358daf07aa3382038c0a900e201bc0ce82531991067610b840701163404063819c84a715c40e7c209050902a60548e2d0776392a054d4451b5e392c1ea8cc880e320dc0378e51247206ac03786ff0e1a1a044eb406f8c3e02a40378cc91b5e38b410b84070a6620dc0388e3928d651647258e27039e0e2c6b441cf80ce02a2038c8370c3e1bfc29685310e1a121c129868700e102a630f806f199236bc7168217080e14b429880a91c7251ac9399459098a392c3308e27106e0d5c1c0857d0b3216c4906851c815314b42988d8d0152085c203852d0a5e18bc28c40a9890e06ac37f870d1d721a1c4eb406f80de187c71c852d0a6220dc12982d31b1a01c60338c3680df187c03781a5006202a2037c07100de0f72054d4530c3e38cc05494591c4e0d5c0278de5106e073c19d87330ece0a4c6a6461f842e30b42034571842e101c296852f1a5d15ae3b487c9284d11ae54d83b58912127454b429b8ad218ea129c381072611aa0d5c56b0356380c1298db90492085c2038d4104e234140d280b723ae33020d5c56b04a636e41248217080e06ac386852f0a66182c15387790486008c2b886d328be157c2ca8591076a37946ff83c11bd1094e2b5829b04a6350214dc29b0ad609646a0429b8ad6187c14d8d04865300449a4429b834a085c2038ecb043e0ca4104829a8c3f15ac6ef46038552261a2e4c9870552262a2dcc0b7049215d22bbc03f00ce16122b5c56b0ae2085c20385770da6514c1248d1104ca093c6ac8d3d0c1618f42ca8e548aef15dc6b6826919f915de13282671a6515d601f80ea8ad71c340d582a70aea15ac10b8407018e09240d2857704ce33e4a808dda8aef031c0d28217080e32cca808d3c8aeb085c20387791d9632d469e824b1a8d15c62b885751a0a097c685457584ca09ac6ef45719a8233f41308d468ad709441268d6c8acb01d43b344fd85562eb2271c03f01c50d261a4831688d7354c29885332882389a194c1a5065110de232873487bb38b4a378da88653082465941e383c62c2a169c6ff0e1a1a1a168c0371b050a6e67c825b19790a462808a26842f085c1dc8290842f511410b429185220f2c716429185220f4c6948cd485230f441dc8e7a842f14bc299923b28d2085c72583dd1991085e1eb83d919e507de325934d02f211ac3018775282507c638586fd0bde17b4039868283c754c457841cba87228e41768a3a832320c43d1882f0fae06420bcc64b297904ce15b861f019317740fb40738c6218a423b40298dce040423f4017802e0094014807310f20c444274073805200940398311082225ea039c0170822235a014c017004a0b9c014884f10e21c6442d830f0606212435c88570f4e204c2ee850f16d900a600b80250822235c187830311762494487808d0a1e1c74ac1401f9de23c8412d8f0a802f005c09980731176007c47a80c9052200940eb8925041608240bc8221215e00a47ff4179921e05e42e4896312f602342134073803e04cc47a88430192005c148802505ce15c4492820906120c540df8329121e25ec3d487a504421a3c3ca879b16be0b4416986f10c9236fc0f1807282a709c47c641338822005a039c073031215c40eb81cb044204cc0f8829b215e3ffc78586470b1a00cc90f401f803e005c2b9841112ed032600f81d70192081c94a8899056a24a2064c0c905560ad447240c9802e054c03382170192105c48c4217924a0aa447a4153910a0aa443e40c985521a7200fc01f056e0ab415c8216803f188400f402984b642b41ea8f0a803f0a44012820b041244641ea8f20802f075c00b8875003e214c91582a3252a21943208845092e0ae40a980c8803f007c4348871002e21d438f85710bd6009417382ad0c8a1e7442b802505ce15d42e4885b109221e430f868d09fa0d6200fc01710ea0a440eb817910ae007c014929510a60ab411090af1ffe09c4093856a8053005c43a817910ae007c24381d7108a00a415c885301920a8c3208153804a0c5442d815310f1007e14881d7003e211401482b910a648ac43284972bcd007e14881d7252a214c156822109c5005e148857310a6005c0bc88570052007c342402984420a4401281d7108a0aac06490af1ffe09c42b5820b062a05cc85688790d5a42a200fc01f10e1005e4388739002e007e03385b8802f1ce42b98853052209242bb80290aca005c42282ab003e12d421b80e927c21a4200fc01f002e01a239cc2910d0903264248291049200a400b884501c603242b58faa8b7312fc39c4291804a007c00b87450b721b4c14895c52bc201a22dcc2490b711d1612485770aca18ea148cd57081e0a4239ec72f07de0fac0cc8549097612c41be47398e7221b4209885e8e73105c20c89328d3b214c20b88e8885b1a742168eb280b301647064729828e1a9418194ec8e4b051c35293b50866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc2b8401d804a007238fc1bb11dd045e15c811680571c8c01543ab8e3e0eaa47cc0ff25a923de26c855f0766008c2b0843491eb019402f8017005923ce0d88c9a81570edc05548f185662c3a2b8c01b0ae123be24695ee818b04fc062457983ae15e2294d4eb0a510b462ce82d091db3634053476d8eda4392475c26b04da3eaa0f4c1e922da0f3c7ae48e9879a0edc87c47ab827e1eaa472c5d30f6e000a471c1c5250a1cda46fc8df1f3e10fc86f48d191c62342470d16d07a245a246fc43b08aa3e8243ec8df11c20bdc17c8ad8876b12641da43d387a60f2c79143b9877221f2432c44510ca459a471c3cb07a2439a3b2c765202523865b982fb15ed237e5908c2305ea2e522dbc7170b6d236e93784ec91b30a8415381d7109516b6a7585ac91970ad454f483990720aa4a8d48999132232c1e98f1091af0aec1588a78906f283c41b44fd89fa235c53082a914e5235e15782b516b523569ee82a9056a29aa469c3c121e91eae01287ab05c5234688883cd21c5233e05f81aa919b035c09548cb9132438a464c8c911962dcc1778bdc9197365417a8b6891932bdc6ca8aea918f04fc16e48c584660b720add31b02b5230e6f68fb5204e096485a482d95163d641e791688f5707ec3d582e0867f0cfc5b14119823220b239dcd8f0e7649ea460c105090122fe1758bea917b020c0ff469fa5161a7c9508646915b2b545b782f9170521f64568a6510f922ee3288a6c8f671ecc0d7437585ee0dd245cd495047d19fe2de867f0d8206ba45bc7050db922d606c80e100590cae391832a81bf037c06b802c91670f341ea8f2291630e6c26548778c3e21da19cc33911a922be26f85188d6b06ec35a48ad94ca3cda455c02502fa05fc01f85da9153067c04484cc89ab176c26a48a788660d7a452c2e3027e1ce416f48a38b2218d2275c4eb03cd228654c868091370e6c21c47b7828a382a2c3c58711363bd2358c3b71e950ee61e983b907963cc21c4c2d30f6d0dfe00d837e800b0e240028c3d22950e261c783890d61227e01c8ed6913b0e3c91246598cb2169a1b8c65906e1226e2c395b491330f2c1e78f1a912f0c8c0d5489587763d2a447c2490c7122362ae85690c692226acd9080842f1244016821702551afe28d86bf0a41221e0e58a469107220c54f8a6b05622a12442c6510211220ea0f82af05762ef2440c0472bb919fe2de867e90ff1e5ca1f487d876e3d2243dd21b2962410a41dc01b107516fe2df921c90f33d6c3338f5e90ef01641be48758046027a439c5250c76157432f48718c8a2c02437c84b035d21b68108fff04ba3dba435c56924d1211680f88451f5121a6329846690cf085c1ab4029830200a2432c45b0c8d1a7e323845f251513f65b984fd151917162e2869f08ed1ece3d9865908ed1df63be8c2090c727244c282af138921861ca903890bf217c817838d2071217e1c9838520852176265960309891fd63fa8c2886e30dc42d3419d833a12742478c10906f2eb441b8c20852313c4148485b837a262a42cd3a11155215e060926890ab3c643328f1c90a7214c22d845d21d1214e871845f2225214622c8fa4909f115c33391be909b187c1bd484b8cb6195c23b4849881a21222e7c5cf035d21262078a28908f480c342484584b242b2421cf43088e3cfa41ed057206a0e1c820483b8046042208bc4a3019e045a41ccba5055a2ffa41bc2b3151920ae03f809e9013202441591490cd24502415c6670cda450a413c1c502ed208659982af14ad206640c9125071a446a40cc385072644b2295d5b70a5520562de8680901f047c09281aa9013436486a866521a1201e2d384d0900b278c15789f88fd31fa438184669003194c34047f597660acc54947eb88e6009e013851a8fd318bc3f2c72b0db11f860d0819902f51f3e38186f90d0105960b6816503551f36260865e8f8308cc01647b7821206aa3dad0d904e23e723d5c23d08ed1e7e36485248f3b099c89e4797824204a40d5479384d240b23c7c5db03551e3605b802c8f0b0144a5947838f06261406889808f07032c067899e8e6f124439b478193ba282415889ee8efb0ab45d6477b8562275a3bbc14509d11dd6044802c8ed70994134905a8ec71e14a55878e8eab302c1578bc28e9f041423f4747810a0204203474597ea10145fe473987ba090a0a1c1430d0704fc016464d8d061934121470d80860474091852f0e1a02540af82d28e670c9407d81aa8e4350ecaac428d851a1c847b84715a6ca4b14924470d802e14bc02185270129069628681a48dff072407e956a8de3068491b91ef0bda0fc2373c40113291ae62bf92008d4f041c219469d804603a2324c15f035504062409255020203a2323c6470c923fa422c8fc28c9311042218fcc8c8f542c7fa406f810606aa02cc06f00b1187e03786a689cf01bc273460d80de2a521aac06f06a916660378b0c8afb01bc55d44d580de13522b8c06f1c9d12b603784ac8a6701bca93453180de365a297c06f2a2514b6037860c8a4b01bcaff450780de581a232c06f23f1101e037922287bb01bc98143af80de4dea1bcc06f2719030603780c086af01bc292433b80de4c12169c06f2469094e0378506842f01bc90a41af80de1c520d5c06f035d069638b94d6833b2a342448a8881531cbc258880480df02a40d280a900de) (ReplayFast.packedGroup 6 0xb1417981e2867f2ff462782f9160d088e779902282330cfc1118aef02311006200841913e10cfe577833f0445252eaca8a2512965522508c405180d1b9e3738aa5080a2afa4acc95914220fe45144bb5983e10444fb4bb3945a1044647470781361c1a573c2e915cd0fde37e83f6975b1bf42d34ba5a4ea41525cbd5a92885196624f848b18f10dce1b9865897232c6c2404b7f9702272c20c8b7e971b07d421d84530786465a5c4d04d088e416a055c3cf076e02aa5c3c16b02c606aa14cc29917012e164c289c90e3e273a34ec0130d392e0ea21939d247a31925b9c16301c206ac082c08902092db61768358801f459c8ae90bf001e428245fc45308763a6241ad159077a3ce2055c0ab1e890a6620889ca8397039c16588350c222ca414c8223039622b445f80cb011a3ba25b4c48d0946297a5afca0b189610646274b5b8c264e22390c0250bc61c8245fc22315de14345bc480788322f7a390c6db0e0a201a2a2c2250b1a160c8bb44599416104462743718e0a0dc216fc2df05ba1be40ca8544868314b493742cb86820b2a220c8bf18010d061a0844108b21c82220c341088245ba278c4f10a022e42599c0fd09021bec5994b27a43a3632308d43b2ab21842165cb27059645cc21d91b696af13fc2858ad88c230b7c16e86112925083e1078fb6963b13d42858b1c96671c0c38587b296535564a1d8840964b50ec9b04b218f32147ca1d824094c31e64530851e96371c0c385870f0f652c662e38e0a94c350ec12247218886457a249c721280901c6486849300e210645304915a7ea245258bc08705b207fa587c50509e6307415d8c8a961b40a41328fb6961705cc9434b01879a0eec88e4afb834206b443b49c58cd219b47b4496f8efa275c5b982b116b50cee19d89c512dd2bce26886d88efb1df415482b717a12bae42592d295c7533c2c0483990722b8a037c07f00dd2b8e4eb8b5705622dba4b7c33b12dd14c605b853095a31944a484ac185662e6a2e4c5c910c52aee264810711052ab679083cf21d10dfe10a837e9543041ca5a84c903d12a560e384c90a9123569ee88d5150a0aac5d244618e3a11824d1c7bd0a31232e54a951d1196275a456d5552aee268a429c95b115921464298f9f10a23eaa54dca090576263254bcae315c228ec1598afa952b55345ff4a9381020eca470c8e107960f348e04a918a420ee2454c1a711512a2e04081aa9507444c7d282712035289e51388d39506234c5464a8385720ad46104a7f888e3c5a53cd3892876572a539c25704de3e32513c9d716e60aec53048d3856e2b021dfc3bf144e0f5c4694a6f8e06169a1dfd0e722220efc87c4a6b902e19ba532d05108923dfa52bc2a914dd1f06ac987c105bd207e1239405103d291e04980910b59289e87183c521b9288e2978094942f1f1cafa4a0fa006094481e49f383f655924f3d0a52026096c87449c583f611da4bfc27f281e0a124a7c01106f91d46175875091d3275c24d84a314c1221e474894f21cd072e0e5888715260bac541497da1ee199487d497b84f6493a4bcc6691d2125de4b2896292d725ac7cf845721d1152e2fb854a92eb212c1534973a3ea1ae24b7d2fb08ed197e0d7861f0cbd25b60088d8692d7114c22a8faa92d31a9ca02496790be091a16bc2d70291215642a8f2092cb29fc813826320b51ed63da901092c74064868826d2219258642f824492bf14dc1f5495d879e449a4adc95b18020bec578492fa76a24ba4adc2f705ea2c2a2cfd3c92bae2e0a164c2c90b3d2566208956c8b3f167c8b883d51e6d2556a51959092a7160c2ce8dc492a310f422b8f76929b25348dd843f1ff1253621e84571fc9252e5f88a25083226824a4c033102125162478c7a9287250c246848f1521250e60a84a3151125068268f790896416a33fc5e10cfd24fe49f903c927b24f4894493fa06a10f4819493d88a610f488f493b85320a32358c3cf0d6124e67b88455204524de88e83bd1e4524ae36486c110dd23c6398860c919f067c47844038dce106420146898d12131a432c10509020e6c242485f8176233a34fd21d073635521b8c37109a1191e34f864708ba219241ec85f1079246e397872d0c711ba639786e8883f47c420f891b077e3c521c2c385125524d67d3901d04b242aa249c9d3130a124c4e74301a40a15bc1804897aa5a182c05f80bb112e0902499c5cb076524c631286cf142d24be7598316925b1cac34045cfa9f214922e5c5cb0b9d24a650b8b9e924f249c20883f91399249e4ea83fb17090e0e1c18fd0924b36142344923815a2e7a490c2bb29e51b9e4cb86e7131d01c624780708e230fb41f58199034e1c4248ec55d2831246e8f88f10870b246c872838521dd20562f1881492370e341c990da921300ec48449198e56205248bc72b0db521be192886e8eeb176c3ba49139ba624240ec467f8bc619fa488c4cf035d243e28a817e8fd30c443f445298ca614a2486c90d2b622afa486c48f13e5242e8b58fed08be471a281c5030a022c2a44fc035113d242601980371dc1241e97f87bd1b1d185e1f8870b0e0a185c29b4441888246ca482c2f917ad240e219827c8cff1cac33f49018a6e0fc247fc7030e0a169a47ec84b0b591e662b7879891f743b40188efa91e3065c0bb46938e461a4a0c8c4f7032123be38b88f08ae3)) (q (ReplayFast.packedGroup 6 0x1c0c38283f105b60dac6c6882c82fb083410287990156505c0e580bf002e058c28c943b12fe05f43cc891d280623c42f3865d11b505f63cc8519287625fca0b827f0e620364070801705be05f45c342df853e0b7c26641cb850a02ae03380aa82fb1c1c42440ab8be2083405f81cb247a02ac9e8817c839724540e587990be2478c753891d002e02fc10293890b8a164ca1d820d015605f634e853f064d02ae34480bf03961e642f891e31d4e04ec48e8017040a08349c4943b0b8a164c27981c702fa1a7493b84cf0156097c2c344f3944e14644ac87210a0a2c3c2798abc8e4340a413391448be302fc106890504de072c3cc85f1038e074c94293990a7e10d434486910b26559c1f789268d13275c5e694808be32454137c26f0be21a243c98f708d13098c1308f8084df1ed4475902104de3dba031c06300ba00b217ec6fb1635072e03380bf259a24548f181cb05fa25dc102931110822c9c9bc42fd839602fc966891523c62124102931110824de453b8239898e0dac34441cb817e4b3448a884926de072c9668977041a241446792bf252d072e05f92cd122a478c4248017041a178c2f0817f121e233c36684c72ab22c6c57e40bf918e02fc0e58943047224ec3da88ad081e21f211cc0bf118e250c42491e3002e1c840e585e10bc6212c11c82fc9097212c23b853713fb0db42d34963944e103ca40495984c6097c82f903d07b23bfa4a1c1cb00ce039a17ec93b05fa1ed249dc0bf118e4dbc15b8bb5081e556a49bc1c129a9231e05f81cb12291e762e282e284af43448868257214d1c860e580bf00ce29640738205122a1ed417e943b0a36256454145f184ca097c1338fbc8bcb041c26343d386d6212217fc3a910910b7e15388a909be0ea4a8b81ae84473c8453f8f10817f02fc03381cb0be2081410682df073a039c257822313fa24dc3da422381ce12bca408bd1127610cc17f8a61046e04643ce822285ff191c1e98b0c85bf0e7452c80e7095e1d9444c8aad13fa2c8417f41cb80ce2f2205fc943050a019c2f880170e4202fc102820d00ca29140e5424185460a8437d9570817f1c844a1828500ce17c43cc8a59040a083416f8243164a090401180bf0a7e4bec2f28593083d1c864a182850be2005c4638205041a01940838721114e164c1a995390732559c45483eb054e1bec2a4819525f604644048a148e431c849ae88f4918f250c14285f1040a2c8449d872113ae23d440488c702311eae12187ab04810b7e8f1820513ae0b7c4b1494380ce0194ac08942948b0d4c2a088a9261d250e03385f10aee138c05a820505ba250a510c8a9054125f64be90f292cb27940468a968e43478c671872092c704644044943a3c61c8608c880913ad17c63908bc90be11c86396928c8be31cb42f887210f6123f688690d104de3e8a2f8c5e10bc61c84102820d11fa17c48f18b2912c6324c3e345f193ae1cb400b80e712862c6c39685410a921b1c0cb819b0be206ba4a1cb6914423c6486881511f4523f6a408bd112ca478c52c80e7165248744a182b5056e291493f80d105ea3b7a390c4bd179212f40738205073a1c8447e893b16521a4247ec721073a083410284bd095e27f2390c39d097a039c00b8b850e5a52045e8820d040a178c2f0884b082201941cd8721054e23f436388a91b262f7c111826704ca3ef25e8c9d7179b10445e5cb750576298a5c2cb85097a2f26142803f2b012f1e4f284110ec52e161ce84bd095e29640738205041a27f449d81810d2124de49b8aac93fb039c4eb8bc7170a1a4430889ed88222f7a23ed49708f926be25d888a9343289420b82eb93fa26844f682eb135d2f1e4eb8b851442023476f841114e92c761f583ed0dfa2c724a8c95120a610fc7c04bc5835a1c4c1f74afb83322bea4a5c94b144a104c5f8413986da17bc1f54089827202225c8d38929f90dc61b881a9280e2e425bdc3ef07da17bc1be49d393a62dfa55fc4bb157e0fba5b8c1a10f6e0fb25b3c1c910bd27364e68b7b291927364e683fd13a9286e6da851c941b283424b8a15942a10441fd8c6a942b28bc1fc8a14941b283420883fb18ad283650d83f9141908ae115847c91e323c42f248759bee21d256bcb671b222dc2510cad7146a1c7c5694a139fd6470c22591ac85230a445104819802e1e64a01895f1091001e40c8007224115fe79c838b1e5d0b4e0b4816105a50e0e1c883828a8b0054a4742258a8a089481e857f20710fd620483f50816284a5d9cbb3081a103c5184b938e0e0fc249bc26f04da3b5c1e78f72815702ac49b49d393a6275420a8b9293a7105c20989d297870c8c11f4401880227e25dfc1f9046623d25dec5a304312ede2568176971b1c1c2fd83ec96cb06642a44b1d8332151a4a2c4a312892c0e24689909523500c54847119b1e1c42200c40113ed2bbe1f78848945b26542068996944328b427b8a2090eb477c208840d1409135607084d486e30dc43d9450b89ea142c5814465907e119443a80ea917b071c0be925f11792afe0cc95bc922314ec488493daa6a2e3449e4aa5970e25b2364c091012600b22e7c6c90b9e18ea514cb6516de0bac56a495989fe2c72424c84912b1191e08c86110c8d0bf617e88c8920b06840cc8176895702049ce44958d3a03a426680b70549110625584951321078e0f18441120a) (q (ReplayFast.packedGroup 6 0x8cc06246c184920c5a306c67d0cf6183427c82a30bde1b0427344478d9e111a35cc69b0fc9098e131824b217d19d62d486748d6310cc14046a3a9be51b429b43518b2a0d42350c0250f39191e323824289e3438c2548fa489db13b438284f08d13041c02684c28537157414d422984524902341d54515e119de380933a8ce70aa415b8bd28cbb1dec5ae4647a9f2169a1a7c26926e90b5e44991ed069e25e457f4083864a1ccc42f808305ad0b960cf831705ca07540fc84908b6741747f9825921910a3e14785b28be30a3c2f881b913ed17c614785b31519179e45985e68bd31b645378af28bcf257479545cf9fee0f6c77545c59f0e0f6c76c45c187ae0f047ec40299d9e00a2152c43324d203fc1524401880251dc20c8a108b67070442d45a797861ce2071c16101c5161e1848c5c8b0b25c451d457bab1e2a1a2b2c44521bd155e874825b2149154610580888a9f069c9db450588763dda27fc6fb175913d616e8ce30d0513c60d785a70bcd11d6377855888430e6c480441f8d6220d21f1d029216e0934869422395ea0bbc5ed40898446164c04482db87321d7a111c22305b610841068205002e0f8c36785e100ce019427a8bc711310f8e16d93e90841088e00b842105b624a403280670bc224c42c8820d040a0f8c1118a59083d0f8e21082db1252022403385e10b2211d438985cf07c60e7a23ac9290b22005c4958a59125224c42c8863b0c121e7c8fb8df485b71084044820d040a005c9ef89470cfe13c4314806500be251c2c8891d28060b6c1b78abf1a050d2e2c194150b610b6e00b9403123a0d2c16d8a908697005c92c834b020a11d4424434b8a32148498e91ff0696240a278c089128e4f7c00b867f12461086044868500d502261ce808885b705fc8f380d90ee90a8e9f48b9f0cfa19ec306408981120b6c10680670546108427885e109fd13d62c884f5044513fe00b889907722f1c27ac62b0b22041c036884b28462e5a278c42127d20222210c2a3073602242c884bb0c5e2062151c06701120b6c2108591041a18ec302860b0546296444c442181120e6c00b84bb1246178433b8421087113562788b9509ee2e3a210c5ef109102261ce8088841f0a1402395808113022416d806b0f9e245c26084bb040a0194ac080e70842083c073826f16ad108607386468113083403587cf05b612d4210827f08663acc0bf80d923ce1af4102839b11ea0fc4a21808888df13fc27a85091909108603582db09761f3c48b820527121e6423742db841a005c21084b509760b6c33e867b09a913ce402899689ab1b3c2c894030c4a148428c891d263a1e64350860d29a20d2c0cd939885b7005c21084470f9e12ec25a820517221464290931d05b613b4219827f08fb478c48a42db802e111c3cc846f050a25fc070865305b511be48a826f1d4e478a223c5e10d9a2052210d3f100d507d60fa875487ef4de413743f3a42e29e21eec2bb0e3d0dce2f7837286e3174c58b436f8e5e2b421b1c6a313e5075e0eb878c83ef03d40fb4115856604521a5c5e711b50cd637d8872860f067c3f5400383aa000a17fc45d109d0b7e2a88306828316440a04287804a17a2118d46123c50896137858523c5088e454897483eb0aec5d341cd90422ce2082c19f034e04120e5c46f0d2105f605b946716b608fa076c4532b4d02fe03a883b0a7d02ae39685110b8101d658c8a8b0a7d01ae05580bf2aae02fc07692cd01560a1410693d102fa01ac5e3832680d708340be80ab017e0a14076923d057e08149e880d901c2071c00b88a900ea08940354075a61e1522035c249050e0e0447a839b00d601d4193417d81561e64a0b80bf050a03b491e82bf27a2036407081c7002e500c5c1853f07be1c1c035801b02fa25fc26a91eb095e55420bec57b04920e0414381cb02fa0e6c50b417d82fa0734809906d0aae436a0e6c3cf14fd072e1c08075073607340e5893f03b61da43e481f5044645ac21e916283eb41f421e907a839b072c8b7903d1e7a45dc841866d1291072e1e781f480eb05f403a81cb03b61d9c3b4878b0f920734609914d0447199c35c41cda0fe41dc33394b8839740e47fe902f0cce25cc6094075879e072c0ed8767108601d42a741cb888e3be20bec17d207a420c8a8856503b505f619a83cf0696210c2a78eff1eae16cc0278421039903b6055827f02fa02fc1029311041a072c9e880e1002e03b4111823110924b2c15f80d901c21c1c044802d06de0fcc38983f702d62dcc16f42238ce625fc32d88a9054d03b605f817d015609fc1029311041a178c2f081cb27a2036400b80ed0462183c30a8a772886088c8f98afd05bf131c6c682392be9088e055827f002e02fc0e580d902fa17842f18205262203b4118861514ee14fc00d80e128861c1c307820d27a205ac366822305be1c4c23e84d485bf0f741b888ec84470f7c1c084c70736118c11c82230eda0f3c3b28aad20da433c86d8d190b3a36d41b14239906e103c4f240ed92fe212c08380ed288505f605f820d02fa479c10280ab0396036407080170472500c044805f005908e605f820d02fa479c10281cb0156036411c808911e908e62af820d017e05f48f382050f3202ac0e580e1002e47bc11c943b12fe4d8c16dc2ff0ac508e613f879927a20afca2182db12fe08e416542dbaaca) (ReplayFast.packedGroup 6 0x219a2b5c055073201a22a6c47d201e00cc78780371f363764386447da0d2432c2ce900f0b0611f486685f70a9911f623e820d1e1d11f680790cb20d216742c1847d0a9b36142d7447da19617dc866847d090b082c8f1447da15e41a4865859d201e360c33690c7079e116e85f859327c10f5e69490cc87a7160c2b58184851b194c4964257810a21fa0a7c59d0f76483c3a087710ffa07ac0f082ad08d102be0bf830d04ae3c7c146814f061a02bc044817f11a2221c28a86c3213648ec99285ed09ce34ec0064257861a022412b8089061a0c5486b80af02fe4b3480f88d102e224541358fa8851b0224186828d02fe1e82146c3d311760a340a7830d015e02240bf88d10a2a4c9484d888687a70a34049814f061a02240bf831507a61bec985939702e2574c2a643d3a59a29b46c6428d861a022412bc17f12ad053e18680af011205fc18a92cd0dbe41bc42b892d029e121c6c688e90b6a255c0128093012205c446081810519053e044830d02fe1e8412b92cd062a022442b892d098e132c0a787010dbe02bc1e983d6851b0a3453995211f550f5e1eb8485030211f21ebc025033e065c0d386f7176d095e96683150112215c49684cb098e41bc1e9866a829f4b3418a808920de215c496845b0b6a1b6434a869b061a02bc1eb82570996131c1e9814e84af095c75388fc8b6b121c3388d8c87af4b3418a808910ae24b405788e9061a05fc2cb83d689371a74942445b811202bc18a86d9259a1a6c1fb891487af215c496877b004a17a445887a0861b02bc186880d259a0e2620684fc8627291c8f982a6861b4b3418685e5062a1cac329868106261b0c3298a4723e60e92189c72b011202bc18a86dd0ca60c9452383a5033e065c0d38bb6861b29c405792cd144e0c3424d9372861b0c341eb8389015e0c4c074946126b90c4e044817f06250f5e057817f062a024c01f8065119e232c5598004861b02240bf831508b6004c04982110b6a0c34aac851507ad0c36186922b03fe15bc93745b581260c5448788cf2ab20a8222dc0af062a4f6422d86a71185116e05789d7259a289c057840d17950e260bf8315224202248b6916b015e40d412f89d70bee2f2a189c3cd08f105ae24080250dee233a057c315011202bc0b5827d02fe54943f48025259a21d411c822f11ea024410888cf03fa25d2057c31302d602240bf87e9259a0e2426580af1f5210861e68f9e815f05fc28a831504fa556405790df079a440a057c17f0a2a0c5413e9559077e00dc55c84490d560e6c05790da877f3dbc8098449202d0e26189851502d60c5413e955902fe07ca189c16b01121fa40bf8315004a4b34189930b0b6a2d4c3f0862b0c66024c048856304fa0e2433b842108b6363440f91db07e60efa210c0250842212233bc4cb273e116e7d190e108b6441a1c4c16b062a16d404980250122022498585630fd24b3411c416b81120c5401280d902d619dc1c4809102ce057c1ab4389811205ac1898279061a0c540bf82111b1e20720b5c0e1071215bcadc816b02c605c406c80890fd205fc18a92cd10e2132c263802510be0d5c387886490e30094438839f00aa217c0164871a73e029c012835710bf07f4108438982d6058c06c80890fd20c5401292cd10be0e249cf80a7287e0d5a1c4c17101120c544388315011205c4966802502fe038406c885f073e0154016887310924b0c1c4487380fe084242fc08910be05c418a88719b12084242fc0890fd24b3426384cb062a009407080d910921c1c9614389862a009407080d90e0e05ac0b180890fd205fc9668d8d014e0e24a9295411095213e2a88874835b151499c417f949606b40bf8595109d05fe42f81ad0b2a0c54012817f120a484410880131b1221c42ca83ef0a6e548c305830c90bf4acc0d6c3150dbe21f495c855f02c605ac4398211004a217c0d6807f0c7e0c3405b835690bf0c543bd86df10e6217c108487d862a1dec4398211120a1b7c42fcd8910bd21ce18a906f109e157c84d92eb0ef621c41cc83ea90e34b34424485fa59a2bba42dc0d52735022618a92cd011221d242bc6fb1805213e04992108b8306fc0514473869a1b842ae894e878b3f742e08fc7078a3f020acc473035502860c580a102b11d0e3a1866d0cd2418a282c84f08aa1412427d033087e3dca420c75f06991f5642087d4908712ec1f08ab70b791fe64b094c104891d163a289ee8fbf141c44247d5895e0dac67b8b6507e10636321868d083a4eac3ea87d70fbe1fe40c6924890830dac37e870b095e522a41bc1f107e11fc63f89080906b242444f4333866649c2416ca5714bd208618788aa83df2a8c0f78cd090330abc5e043d787ae474a40ad1f721c643fc21d9106900b1bf445b43d787ae534c8b643d787b20f5c7ae47eb8a264eb23f2c2750f85196661b84990cb11ed60348c49296a132405344938d4e124a12ec25d275d027e028809e8f3b1e74842918682ab06cc046815487870f0c840479f947a0be454245a38b4648ba239c47310ad1e762cd85a1211d1e4e293812a8f1b0c344d1477b8dfa1c1436c40ed81da2e2449f477581ee23320f9c8df03e51d9624f88708eab415c2fb90588e731a6c398c72d0db11c863428a6d0c791c7e429926d0d0503b6076893e8e27187c1be468394521a0c17a8ae68957255c2558326818b)))) (q (q (ReplayFast.packedGroup 6 0x36cc0878dd11b3a0a241638555044d00d60068431006a0f3c19183250bb20ce40f3827f07e500d6218800d0646066c0d183250e1e4f549ef84bf09820ce4093808b006a05dc136940727f6119c4a582c084db049c26086610216068c13e826d07221c7a218c00d08624f541e78338886310c40f7800d021e0c8c1928a5904fa1544441935f0ec60e1c02a85a91c12371c6d58289058e2e82218c1ef06460c943879407086213ae52c85510a8a091c3058285007e1ed2218c323064a4f5430582470aa21512160cd070892383a136c10f1a8636ec9f98431058107be006826d03de0ce6275835703cd09b6006810f0b3217640b781e700760d5c6618ce9197633bc67a821104da16742ff81ed067250a22ccc00d03df022c191871b1b1e07ba22ec70707d911163058318825b1664096845d088a46ca0f5c24901cd00266d1800903d516c62cd838d0b611aaeb0f93e086030f5404ac07b07a23d8404a8f55028b23dc9088013002a0c0204ac09508523da204ac09508963baa04ad5cf012a0e747ad4095a5660f447b092b900f623dc7aa843d1ed101ee1dd87d10d564bac3e886ab07a2468438485f523521d6c03d8fdb0e8244cc35792210896465404a919b1766074c99140958e1a1aaa03dc0250bea01140b892210a42147ca1b8d35012a0394075814500f601dc0e487330dae25fa3adc2090d551d3e63280948e831aac3a0870d23351d063e886ab07a246842fa91a90e12011437092210a4212bc2259195286e49a2386c3bb0fa217d422b91a88e130eec3e885f50bae1c24104877a8e1305fc2fa91a9008a39c4a1b80952c2e212468a872d06aa4bac8ca928d089603947ed46ab87aa2252353c3030e110cd638583348ae715cc353464986ae1c322b8c3570ae117c639686aa837b14040de456b808215aa07bc0f710b514d61a28834827f04fc462428f8be214d4147429d82ce0d5c32441c3838624da0fbc1f7053907560ea88e4892b00f45c642f185e2125219dc02506751c2601287c08deb0c8c45243358e1e0cd2183c4af060d1b7e1c089cc8daf051c35295648d7f10441fd8c308d571a6436b46a78ca6158a33fc51306121c921b4c2a913b906f60de849d06d116961e683cb076e468a0d8c1b1036606d44c5437b890211fc2d2837a8bd30924379437797f610645fe41398afa04e448e85ef07d616945e2856d0cfe183449641398afa17bc1f58377027217a46bc8677ab8a21d22f4c1390bd115f62be813910e919c6142864781be4d7a2bec5ef07de06641f585a5178a191c48e872d0afa151a323c55d02720d347a686470bde0fac1bb855d02720d342d28d7925a619ae443936d081620e2323c5ef07d60ddc1f7809b02722f142f48d792ade1c34966888d1d7517a62ae834d1e9916660968a128b1f0e6ca2084b319fd14562c78ffb0a2a0f347e6458f8a2a3f3410683cf1dd9145699785151dda3fe40208399073a3fc400b85511ff617dc1dd8fdf00fa0a2c1e88ff50ab2484447b874f00ce24322acc75b263e484228ac0410dc23fe45258ffb1f020e649aa8fd48a0b10cc144800087ef093400041659af235bc028805302c904960d091ef16f5010e1ab8559008605c409286ee85bb532c16e43578412022c28285d906ae0c8c1928515024e0fdc13f93d52bd5145628a87010336163c0b885468b1f1414104808b0bb20d5c13f80e68a2b08241ab851502e21c0410686be8a2b022c28285d906ae0c8c192804327aa08241fb827f13ae325c09393d914b237ac70084431be914161ab93d50e02066c2828d670a9114161ab870108de06a41ce885c835306a438780a71b1a4e7c1cc848288df019c99743f3824e0fdcaf5435786ae0fcc09387010336152443a43f386ae0fcc0b880430a8a03921f9c35703361c042a3887486af4acc1ab80b900ce1bbc47a4357802e010c033805f0dde00b404583810dde043c3848701033600340b78d5d0ed24b742ac87c91d6602bc06c854708de18e475a866108d10b764eb8b6105622de2143c1c52b8505f628289f4801707140be800b0256071400b8309156a4a14049849082fb035409d8323038a05f411e840700ee0c248f3423d802e0d5a0bec00b027605cc026925905c21de4342415d827605f416e409f8ef21932005c13b0646005c25f84b9013e035406e80db101e1c1c00581730f1a0fcc21987b90a321cac02686468017005c04f80d502760c8c40780db0e0e03740e2830924be01340ae800b0e0a53e4a3382e082bb1be410182e280170c242d382030015027e0e2801706122ad494280930922166404f8017038a0c249428ab5012612442cc84b9027605ec25f878d08661304383823d050e14540ae85188a2b04ec39585150d3657f42f442878dfa1c142f783e724ba163c14345e995f60faa071c0b501c50976163825c8bcb051421a45b5849202b22d7c5f72039164e01989248a9b0a1413789d688fb142437a445b8a1e1bd21ebc705113649620adc0cb02b50d960cc81a702550496092811f14450006865800107020e4485f836525d63c3a1b2c36507aa43321b2d0cb00020e54863839108b50006807847d007600cc85f8f0f07ae403c23e80331e1e00dc7cd803b217e0004017801720d2432c2ce85831bb217dc2d787fd241e15342b590c10a3a0d9486283df00fa0a2c04f86f102ce) (ReplayFast.packedGroup 6 0xb0a39ec3ef013a1cf23a1c1950f891d06219810703011cfe4b6935e81a3032c0688a5c8e3f032c0678ad48e3715441084713824e1c3e02880530aa91c360df8dc88e034fac34246f19ef2117c82d46c58026006c2e5806884c719241318d6e8cd7132458f84c28cab20e42efd36d082a25ba175c26505d513768af83c1232108f6368823d0da60c5610482c88513019c34442598c1609dc31d423d84ee182c1858245002a480a0c6c487164d058e96680af024b019c43a400b81120c5400540f7833a13f415a84891059002e07b800b015d03de07b812509ba02bc48286c4824b03dc012862d015e08440e280d5024a16f498581fd02c608f2092c0af038a03dc108872b0c4e18b43178721023e01bca918259035d03de3959227004a18bc01e80af0122049402684b927f6574c07b82888237046c0c645d982364f2a2cfc11b0e7d15f608d87fa8a07046c3fb44dd919e1b4c73344718c5618cc29b441f9616215a1c3c39d2b9d0d7e029935e869f44442fb910e868323d410c42dd8a06312c2868b0484c7098c9af429d80ee01e42ec428795321a1a131c05300a20a720acc4dd02b1095e1c3834124ee11c426d81ae83eb020412b41738aa207ec108415d8bbe1fc2092c64903e903f677883d5203d03e64bf8118818b1304342400f81f204940078607024203e425e84b3097e4b340e2814b002e042c0ae803d075e083407e86392812092418783b3110e016c016891f04fa029411780c514321d2c0e8817303271e04208949a82e7102c2048a3113d60bb44fc40fd82ba03e40e7800f097e12cc25e860702ba0714090803d041a0ebc07e842f0ade064c1d9866a81fb003c30392cd097e12f407c80fd02ba05cca678515053209bc56e817507964a220b9cda1221221ec13389d7081653fa0aec1c5001e04843038173259a12fc0ae863901fa03e425e84b304c61bc403a846b12ae160454994cf0cce532c1a7856f068e322c63f842f083a3f0a131c0f9001e181c7a681210d8a082c48241738ab601d420f415d81f2071402d8061061e0072092c51303a6082457640fd801e12f425984bf038a048402a82192882159c09281ab07ca15f207cc127001f019c32a8513265e4b340e2801701fa03e40d081a700a21c04095882b01ba036c0b881730a4e51342e582870c720d7c50b859f02ba0d1c386935704c60b74007470d802e18340f38a2082bb4e24386815c8b3f167c41c93890e1b1c0c306435f8c7224f207cc65501f20b041af817503eb00f40fa435f8caa03e416081c50256067c41380fd0a260f441878655265e0a1c927835e8e130c3c94240f9802e004400d80f90a621cda160c01701b604741604701838a005c0d3805101361e4a362c01700c2016c1604655838a150a1bdc91b0f6103f62898017038a03f437f80dd01aa036c1f980510e0e0dec93b85690caa4d4a357c5092a5d197e3d795d88c3f172c31b442b805a10ac3bb44438e324b6212cc6970d8a4c22096c443025a3f8c28a415390da054c28a82590001054e12d8152888704b4509851508863f82306d2d300d117fea2082190ace04e46b983e508d5177e1e783cd1e0d00260048966847b002411e45d9801221fa0b2c00902c9172e004874685a7002416942578012095a037c00900dd16ae00487f88b33002438944ed801213b22c2c0090c190a8e00482a280eb002403a40bf801202fa2bdc00914450d0600483408aab0024552453380122442298c009170d14be0048b3288cb0024232452d8012197a292c009126513ae00485ca89cf00243d944ad801221da10bc009042d11ae004879688cf0024426405980120162218c0090c3d101e00484e686ab00241aa43f3801212b21e8c0090a650ebe004852e870f002429643578012149219cc009080d0cde00483ae8183002406042538012094a0d7c009035d06ae00481aa82cf11ac250848b155d0566004815882bf00240af88b502ce0162192c24d04ca3e5c7c883871f250c8e12682651f2d0bae1338514858f18ac3198476858300240e2878e8513016c016426d86061dca113ca2508220baa0fac01711c507be22984550a29079e00486fb0e061c2c171853083a33ee40f78fad00821f6c0f78fad008258647da839503ce3eec2fb81ef1f5a01047b885891f5e166c0e885ab0cca480c28a41d18b360cdc0f38fbb03de3eb43fe81f51f160f540e883bb07a23b7c7d88fb70bea05147d9851483eb3dc40f38fbb26aa080c76f41ef83ce0f347dd41e7841a3b7c2a892d1079e3eb20d8c25f049609847b641a980122d9c2a241a38e86237480c419b80b601840a140a780121b3c15140098012029c99741778cce14520b7c5df1121043e0fa857b1551029e004839d014e1c04387806727ca06a2053c7010012066c1ce8548806b06c4a4f8584801b016c030802c8013002400681e706ae33a2006c035041600340458aab00130024053808b2bd20026006803504120f3c19c816f0012099c67a4009821e167400685d9067205bc0f3803b03be0d5c3b38cf519761e2c1448008806b00340f78205006a08341e78cbe814f079c1ab8cbe806b506c0068323006a38646b1803b23ca1d9c3c38177280e3a3405393d518ba068a053d40703de003419183250e1e13aca038e8d014e068e2248d24814f501c1928127014e1de445f417784be)) (q (ReplayFast.packedGroup 6 0x220409646bf87ee314a118c2ef0461156624787468a6b193c34340f788161afa05ec0bd01ed00c629a8030808b01142ac411b89ee046a323c7df035d155e1fb855689eb005c32340a183660282012c02509e91e3e3c784588f6b08b415047b384a209a47b647a185a625b2127c421203a09c488b40018a2a000412781528f3b362c149447b8b5e407a07bc47b10d6578a00fc01f07ee03dc77f465b864a20f216fc20d228d087610e865b0cae0b7a38ad27105f24c6c0db4183a5e2060c38a47918f6e11aa30dc61b2aa119ce02088468887177422144739da60834239807b222911ce239820d110d11ce23983bb0ce519f61ca81dc8ce719cc1cc93bd1a2e181c13181dd2232115c21046738c0e11cc0ee8d2921e20e34a1b8583007a41c4339842114360612239c4731a5243e2239c6070cfa0e6423993bd0ad6098c37f868512fa4dba33ec5f7286e181c01e81dd21d60e541e984210ce71924072465d83ba115421045ed884209ac86b45cb84d2099c7bf45bf882627da2b2c9e10826278a1b4c36913dd14e64b78419055914c65fe8415183d13c6a3e892114c60adc56144df8832289a26ac1bf03722a3a1afd2950cae3a9a156c35f175e2dd41568c2486bf19cc32e434f96460aec52143378a4a3d32148c20111790a3e2f085e30b7909ceae280e684770b24a0183b8842b2f5c53e82af173907c61ab8d3e833b1cbc40040f784a23bba074c4b10b7d037e25893b0816725ac0ee408f8b96037a038c11d06bd00be3d980710736130425d839d002e1e74017808f0166036407487e90a420b22074c5510f6502ce3d985510f6601c41ce839b098200bc3ce8017011e02cc05b84bb122a478c84982c881671e743d980710982039c1cd839d005e005c04780b307d6008c33e800b080e1ed41ab8d3f0766137c16440b38f3a00bc00b84c1011e17b42f786bd0aa201cc07380b307ce3d32059c705016602e405a802307da14c4274935a811f1e8407440858e0e00b404283ee80e31a143d9806700be005c3ce802f0c3208540f880e727b25184074888b0016176c05989a924b2023c01794610d3a154403882e1261101c601780e927b2039c06382e721260cdc4978097047624340ce872704e60d3c07b807084e70a3c0ce832f0f521e4426a829101ee4a7c019827284770a3c06381dd09fa203411d856509e21d4c3f68419052214e20f8c2150f66005c55b807303e216f44fe42158f66019c02f879d005e085447a81d7016a1ed413d805f24b20b8438d85510e22000c1cc8f4c8f6b039c00580ac8f671e7401787b30f6a1f043e2805b25f91f160348339058202d407547c18f660664ade88748f7315742b4864f0e410f9604e83e502720df23dac0170f6a026c04e86468f6b005c0f8883707de015436286468f671e74093802f002e01a42a2805525fa1e863518b928f3b14d4018879d0c0e1e5a3cec4870a6a00c401788468f2f43b401b88fa8063242477a80311ee50076009801b0d3a0072042c08503551d6632985ac8a9b132c0ee42bf8e3a1d641ad4231825e4d62115ca4b265e0e641ce804100ce480c9088685101215342b0822b0462275a115c54d10121a140338381004a092413f9581016e1e5c3ce8a1f247a554415f86fd04562e4c38f479d84fe1a14033805f004a363436482111d9e2efc4bf47978f3a45041a590268a9b1a14404854c8e1f01bc10846c784922352338c1d12ac6099412790008ccb203420b8862888f01d403586d5004a111c18f406b8f2e199436a86cf0d8e01ac012943f0ce21c3c14247978cca1b5436786c700d601d43b6c8cb0d9b102ca4046c78d9e0a32332c5e30daa00942f08aea8c2f4df4626461193c227dc157899487d32354406841309f901d636a8025088e154403a83e909961544968820d064e01d436a85e10d9e02aca1f83b287d301d4057855107d21b5401284470d9e081410681dd09de4b443088aad0cca1db2308ca09189a2ffc5848727011a560c50b861117d112b61fc89fe80eb154403a811f878e21d203ac20d040a1b542a885e125a20c9c6b9926110ea17846b985e30daa009436686c70d9e02ac0e484b3288601d454984ad01f6047c1e883f10c2e0a1445c466381ce296c21044e783860cf457b43e987021e5c2f185e107021b5401286cd0d8e1b3c96891090862198c10c942d09ce0fa46fb92cd0a7a12cca7186908f2f4b44373c1dd113a0e5487246038c72532c28a45658aca10644c245658aca10644c545658832180a278c11301e603c45ac82b5175107760ee84f119264382278c3cd221608343ff44a9ab8a33fa201c4030dcd05a627884a90ac905860b0816903551e4e52c84208f1f102c2048a308f1b2dd453183dd17151dee11f8b5b04850fde13383f68eef1cb436785408eb71ddc3ad471f941a00860108aa707f6265a370c41107f2269a18fc9e50ec6105c441431d863e0c6c18e8b9a88431dec76e84211f3e34a42108f9f0ef63b7402286e108421c7c7cf477b8ef60f547d4442188421dec7d44421868a10823bdc55125a21dec7cf44b7896e1f323c0c0170aba159c575477b879e083476e471f9f520e747d183d51dba10a410485150c3209bc1428619090e3e9c34293d681a31c7c0688a3c8eef299c15d8ac08eb72a045f0474781e652ba161c6c30d9606ba0e6c1cd1492) (q (ReplayFast.packedGroup 6 0x2f9a2b2c4112a55150e00b819b0a8649b20d9c1b3037e2bc20ecc0610f2100ce6ae81d90b1600cc79c43bd8aca105420b8bce84ab19c40d8c1b1084209ac12a8ffe86a7402c1a9838107224b4480143539ffe083477783cf077a400c80293d106a657042c685510531163600081b10da240022c4c3cd2b3e0f2ca23905d1c223dfa016c0170059107e2c6841e8b0b019c30387008987196426181dc887b10fc21e85148aff25444a041ef921607bc3df435b86b61bc481a457b820e10cc9ae926881a303440e844aba23243a41e090fa86170c2c35c445181ce12ac210444f88a2113c28a415982b210d22b6c07b290d126613a849928c10cae7428d8c80570cac3d4881b00550d6e0f78f7308ae40f212ec6350d961b0c2cc414fa58a0d6a05ec56d0ad202f40a740a78416433c1068f112026081484c855121ca347c3b387870af6108405390e9050a112c86f8b2904ba4292053c20d014e22622bdc0f9113115d62fe901e8ac709941268f988a8708cc34d95930019047e093811e805b010401645418a822b4c51a82af159d15062a08a3b055228da2a0c2b505562b82294cab1091a2b0a293cb0313311416a40841109e113e66c68107047113cea0686350c0a1202271c48f0946287226bc88700fa255a262c5410a861becaa543b5861e08420b3c3b502cd12ae52080cb019e2b62212c27b069105a60b4842086c306fc0da89ac865b285401083f908220aec4f8432189660d1c05c836124a908c626281dc8443039c53a842081e304bc15a81b505ea03c41108321065a1b8c37284250461126604087e488ff050c171446780aa166222ec6a90c050ffe3958c0487fb039c3c1842087d7185c504406f825201bc00642e58da6225c17243838aa2255a1a3c0810ae90b4e08382d325a60a9c26284c9032e1d82169c6fb0ca619aa14ec093012214a20e7c12f0e29069e098808d277e35943ab86e30fba135a034c545287e005c03485630e0e0154932415197fe0be4584410b81f61ed207cc7132c4d034e0e780d30ab60e441c5914f01b70f5479740d390f60014884829d07ea073c00b820b0a560b4c06d810b024e018402d83830062244c5b8876f08d61d3438380a501a60d1c0a8857e81b7005c1fa8381000a37dc06d810709921cbc32985850d01036e00b83f505a637dc10581cf070250fc00291090a8a069c29f923d040a50ec29583eb0b0a036c3cc80f887d70e0418f41a785a62c7422e83ed07d604e4312803f034e1c2c23f828525d90b4e2af856f0b8e257a14ec005053a09940938382853b09241c0825f04ca14ac1698382839f0e040029109053a00f427181cf0eb2119a0e7c381000a126401e829d22120e0c43d826509c6151427c81cf041209f4305806900a2083400b831f147e24041fe84f307fe302440c8aa687fb105c1fe84aa89f3005c36f8b930e1616b433244e3870200148848499070621ec132820d123e0a7401e80170216016c01680a528661d2a255c9f1131e0abc4ef44998702098a1c1c38309310ca6b138127065112667df838b1f91120e2c58dd327823f2223fc4f90d79043e4f28763080a043a233c4c9020e0c7a1ecd4230d610b4e2a2935f05a6138a114c59d0b364222027d06508ce181c027414f835603042f2404f8b02053c0278d79009e053c01e822908ce042c09381210252005c14e8515223200b417580a50e96052c2bd414f80b60f6428a8037212a01548c7804908ce013c88c82eb0b42474420f838b029e360c710873487b3119c23f91790e260f648e7447f870e119a1ecc04f07b2098c7b54467a39247441ca906508ce3dac8e882cb0b264252233d1d1009e42542ce90652392098c28a8395006e474488c82cb1af9013e832806723a2013c2ce9094809f4464233917904520e04027851508aa0a4c3ce91c90ece0fe41cd920f231e397c84a404f88ce45e401d91190702013c8c7839b0596360cac682490e820fda027d0952232119c8bc803b04520e04027814f0fce11fc3b487c907f239d223fd11908ce45e401f8dcd049251841fb4467a2320e041ce856b23920b2c8c791d1083e16c43fe920f0f16425439a84371826118c28291bc883f1624ad0434f869e2be21bfc2e311fe1a820b0c16106510d7e62682bb17f9025604a8f6686ab1a144eb4305860a1dca0fbc68f16d905e625983c681634d340bc80b103ed054e36c80750db500060a9800104ce1eca19ac59b0b061e72160cb01226a0edc893428fa4e2366496441e78ace0dfa004c60b00110406992930881bb0d7c153408181ba02040938685002e019c02d93eb0c92149c3628f4c81bb020406e81270f721a1408080ad002e13e20e2c017172633fa080c017001624b4147841e81b724642f1859681ab197c4194081824e019c00780dd0202016c00b86490a4e0b0403881c500de035406d87070102176c30685ab252a0c240f34081810218e419a94cf10723c8488b907321f6077481083c90b264e8444084aa866b177c0ee849f0932319c1ff8a2a8203035406d80dd001e071400b812700ce016c0388527058201bc040870726224b2c2d583350202196432a81dc8203040424192770ad250b219ac0710df61c0c385846706aa11fc32c833503ba107c41c8881000916ae02d80670c1a4a5432b85aa8a7314e49b642cba74221640ee412d8596) (ReplayFast.packedGroup 6 0xaaa110c0e7044229d4175851504a20d4c11ac43312a907c60c080d5081207c411a84f1044108d6a8a8361004a121c2eb84b3046a0dd42058a2e846b31f46488643056e18846e441f18812102c4fc418180c6035614c8025090e06040f8895b01aa12fc105809881ab256c01585d705ba0ddc5af927d0e4e188c28b80d5140907c60c0884f017f03dc012872f096212fc0e3891d25021af40ce80bf00ad0606a67823505a607c462882f7030108d6015841113dd07c610594510f1d060610590d882a729d420b878281ef1544060c3f501ee00aa05dcd9b01a500962a8820b02a6274c0a9829902a6081405d80c106aa0604030800f00b600941e3811883030304342815313ae1b3424f81dc82a7030405d848481830304096c777109d030631c884f128e1cbc0f840bb825a08d40a9855107d204b405d82430ad215840a98205047e082c11a85510302183c350819f090203020a9c235025a02ec121860f0c2654b49d98a590f32082c0a94235825a02ec12185610ade15a411f818109c6154410c819b0ac20814105837e817702dc05d8551109e08d42a241a98ed60bac7bc412d8aa2041c302812d0c2e1bec15392d302064d7c96888a6825b04b43cc884f032a065c0cc82a70e0606a4122820504160b8a30bc549109d04b6302810700d604b2302c84f0dd2182c3bb9366825b10cc09645c98f424d7a298c855138a21e2201d3830576100a1bbc37713dd0aae43185c9056a0aac4ed44ff8456408a22ec0e70f0611721ded485133905de0bb842086d314c44fc41cf839e0da41de8413055227da0e7c417039d0db61b684fe8c0746fc22b91cc8bfb3de47738fef1f9e4d547f645fb9ebe4624027905b26aa471a2fcc889079a0eec83c42d1a38a41647f782d12121069e1738ad516fa2dbc4e584fb034d17964298098895b06fc4d540f781ee12b22edc00b2649018e205840913a9005e00b806283b3005c0ec406f802e01ba006c01700190b1e00b82c6811f005c0474085802e02122e0c0170d4516f600b861e8aeb005c364442b802e10aa238c01708e1158e00b88b482bf005c0af419b802e066a0a1c0170285153600b89188a6f005c42144ed802e13b2082c017020914be00b884a8a4f005c5c94495802e1252285c0170e0d138e00b852e85fb005c17e44d1802e257a266c01710dd085e00b8216892f005c39b4073802e01ca248c0170ded11de00b86368283005c0a04451802e17ea1e4c0170bb50e8e00b85bc86e3005c9d14363802e14da129c01704a50cfe00b84d08663005c266432f802e1242189c01708ed0bc632982f0846317dc18041678cc61fbc2284159a1ee17dc87c40c182ce08c2059c0b310a21a440608158861b138c2934293908a158c2ba425b802e159c2b7837d120107de1158006839f00ac1bb841905522ee20e0c393032506e605c803f068e4f620d9c22b1272074416f822b0b0606cc86782930ed21f2483a83950b7506ce22a81d082f71f0c040946082df0dc4483413da232096c8564131861e071c09e851302624d8c0bd4131861e0c4a079c98d092e2802068d02b04560f3481140a9838206e40d98bfb001e2a1204cc0e701a100ae5fe8131189e02a45c08099153a21d401582f70d6a0dbc61c40a981322a7443a802b17fa02a41e481cf160d02a60988c4f17fa1c7404c8a9d037600ac00b8509065e02a430c863101e60cc40fb87a917ce1f5c09d83630b7a00ac43a872f060a2eec343836f090e30e433f83a3188103ce054861901322a7443a8bfd0262313c19781bb005651fc3298305259e2f9c14e82ed067d02a604c8a9d10ea2ff40988c4f0e3a00ac39780a91872123c079816f100251fa0b7c16f030f031c142413181322a7443a802b259a2c1c0658bfd061a18bc0548c3901e6123c18880ab1882142c098818702de21a4a3f430d97fa21d49668099153a2e0415a8220813319dc015c02b160e02645fe402b8056003c8ef402baa56313454e94ad061a313c30e81dd09922ff40dd8cfb0056191417682f717762f9ca5f8b8080571874015810717750c3618692cd0a99073e1888303189e073c5f343c985ce003c9668309061e2a746278bfd17ce2e0434786b50c46573461c84ef01bd0cfe91e92cd1882313c27b82be83ff4c9431c926d03fd0a3e0da8427051e0be41e492f0865f06ec38e86a9067e0cbc3d6875d160e17042efc50d29891706583808d140d16b612c83a52a5916ae39788a08b4f05d423945a1915e101a2cdc40705090b7e16f822b0b36449216fc22b224a0f3416f459b879e3ca21aac27f10120d5223fc017007a080c23f423d847a18e22c6c2490b4e00022b2c59504b102861f29440813321d46268a07011a06d40508ba30f5a2cfc3a480990b81054e396815286bf1a3c0d242d390ea028605082d305762a7405082d3057610444c642d39412028454f841106bd028665281930aca1c8c00780a11416269417c9271036a143c3d38813140e177435d85170dda199c2fc40a1856e003c2c682d301420a62169c4ef05a658122c6c411160d028600780a105ce1dcc0f140a1837e1c8c19787ad0eba1d24050808d0b8115960c9856515364b3439695fb163e28244d28a0109de144415b81b51406272c65b875113d11596966872d0326159458f84ef082254645838c4d011a0adcac18299196e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e34f8237002e131a080c60b264a0ec414d85a306d614b447c8340813b001c36786d3005a0404043c087042100b636586d303be0224769862b0c66067c36186cb0da61b3c00382110ba6021c90b927b08e20dcc21884cd07e21c4404e890704660754016806501a6064c26141df833e058c28d41b1a51a02120cfc51125fe4b3436986cf1da608420c2c1c7269d05fe03680e482d300dc3368d7c82b30bac2e59064825b136c12b859a81fb1e2428f40f3859e0f0c84540bd9e063c1c1e08f00814f13fc812844903a10256588857480f715b403d81e50129028e32e804b808a01260258875008a012c051804901a61b9c02a8d79014e255a024c04501464394836859d0096404c15e802b0bee439c05e804900aa436c07e87670ed2483c3e487e706ce11a4202846301e6029c0ee40fd9c8a083478840bd808a4394025802b0bee439c0518d7926be108405385f721ce077422b90e9025a02ce2c89403064d028e02590e500b601840e4800f014600ac2fb90e7014e08141058025078e152486786f90d4e078a051c1c92b8a034c37396270b1e12cc10c83e50aba15a405e80b304ba05a2025d0e50aa2439c2fb838120260af48368e7507aa200c7888771030a221c4688e1108410116020819f0c0e07740258661014603f4769807d02fe08940228bb30bba51d2088c499045503f6020920307aa14c2051c04124060eec4be404b833e0eec0ee8a4b01fa012c0ac90f7072a0f540158f15014617d434240a3873211cc50a861b26dd012e0cf81dd036208c402583950601012e020802b0732019c4238a2f184a0fec26a8b4d0602152c1ea87fd1e26483c72f87e70222012c05140fd8776292c80a80fd036301142fa868526dd067e303819e834309c4210419f9496067c87c901f03620684237856a8343292c83890f108de010497981a0839f0924a9641b180ce292c1cc90f1033e43e480f804120e2480c0d0ca4b222a07741ca85830082013c34282cb08ae16c421087fd241e1cd421b8463220605141959536833f292c80f819f0362292c88a819f03ba0e540d0856b27d6013c34282cb08ae0fac04284208343292c838911503ba0e5480f90f10a3a1eec90787710ffa11a433082cb0b2a06841a881df0bda096414941b19496445483881dd072a160c1cc90f10a3a1eec90787710ffa11a416591e5034300dc9598420833f292c9f1804f070e292c80f84210fc61d9c907819f21e21aac2259102833f292c88a838b0a3a41c2042c1c9024e00fc0428339033e1dd428580c0833f049c0e4808506721924ae7832101820f941bd80250d0a0f1c0698ae2810b049c3d8803f0392047405a86fd0182149c02a808483231c5c3218559023606446f987d30be629aa0c0c5130e49044e250811282ab2dd420889c882a70d24170409f800e1a1204cc3110017001c39583ff0f9e213c2a886db2b8a111a003c62d001619ec0038253080e0f5c060800b000e101c34c862d0cf6094c395813903ea1492003c0070c5a189c1b180f7100a002c9f18314812f0934864400b800e18bc01286270c5a1c8498582090c5a002c16d834c801718bc00380250591001e04b86d30c5e002c003806701ce074453a80e703a210443c14007812e1b0c36786d30c5a18bc005872b013e141c0d784070ca202642c295c502a620fc0038b7f0056073c8f04153874619441b2805b04b612a204fc0970da618bc005809f0133039c04c815303a1027e313862d06c612a204bc6270c5a025c04f83630e160f84060409f813e189c316809706c618bc493409f813e0bd4313862d012e0d8c200409f801618b4313809706c6027c58983fb1359027e00586270c5a025c1b186e0812f18b4361872b0da618bc0fd81a10d861cac0d78651080e141c317800b15ae027c04b88c90912077440382aa812f027c31786c30e5606bc32881a100162b5c04b862d080e141c28895d302aa27b4155415583ba07cc21083fd091e476421f8a35011a3c5a07ac4110555027eae2862f0d861cac0d786510342002c56b88c90912088c9e240978c5e1b0c39581af0ca2068400584070a0e027c36980e7033e0b8456b831d018e13bc09183f3012e06c44648489044606045698b5513922d8c07a812f0b3e1d5c0aa42238c5e002c145841916d506c6317800b04e5068631686c30e5606bc328864f080e141c36986270c5e002c0d882e905ea07ec3d58ae915be0aa40ee8489091e232414785110b0a574c0d041b18d861cac0d7864f0a0e1b4c313862d0c5e1eac0d8862f0d86101c005872b0a0e18b436981fb035e193c31387ab0ca2088c148858524de06860d081dd0916019c34141a184be092c80490030876401a0cfc195033e06841f9812a8523039c3318a5b049615047ca82ef091e29ea003c3810b32001a0fdc507035e1bd40fd83a2851f0ba417a8a388517267c95389c684a313ec14740f3888203ca122c2f306bd01be090806e847f00fc9a542258102125a110c5db015902a60df80a88113022491341f1804a0b5a04fc0b7013d072e1018290838709241124045808a0a2a08dc71702350676ae2884e83030cf40e184ad09cd03562a880ba817f0da420b85be8177248c06a8181109e02fc00780250d9a292c05d80d3149600940e584c88303213c06a8a4b004a06040f884b1097e088420b83fd033a) (ReplayFast.packedGroup 6 0x1ac2ff80d280231cb4008855100262c7c04295be802700442a88a4b01564b346b7943f088e14fc1dc40118622036c3968011002600440848101259a0c4439686d90d2a1a5c39c80ab042218fc107897f04fe0724041410986221cb436c869701564bfc84d821082030c44396801101b63d34009c285036211d2008c09901b602ac39692cd0c56077c0088f4d286e10d44438013078e152423a8199020211c41f74101942a0084087832d0576128c23c921d25221372009c02f01120302008c0db0d8602ac0ef86330c560c4439692cd069a476490192b3251a084400880150026065c2a48307021204b414f827c802718ac05580db240600549668311002618cc8ec82110e5a0d3494686c303be0264096870b0202052409b814d0a9206641f78a150946008209bc53d072e06ac268951082031c2c188863323b218ac04c8173043a0bf42968100825b06bc2e6837102034f8c42040db8e5a35442a3819906220264ae3802f0c661b7419f866b11ce0302055c0ab0622084a055c72d0a22151c0cc81951a2a02ac368855101b60ea406040ab862202aa06dc6990db61b743158141273a17bc21883f0818718e4a6591ce8173043c18f87d5047102763fa88d7158900de017803306b600a61cc802f006600dc1248001005210cc2bf408f9efa09a48314037806e00bc01981a30d0a023c7be845720c5023e4eb8281050a0e640178551011e3dfc21f90510606030ca028ecf07b1023e140839900ba00bc2fb857f08663b3c0338762806f00bc01981a30d0a017482d8f790ed6275c225904d050218540618399005e0f647678bd4806701740178551006e0b2c01983810172023c1cc809d0cce17dc19a9188813b0eec04e408f80ba00bc01b8551059602e41dd808e817302e433681ee817307bc33383cd22dd00de02e802f070200dc05c81ef2a7a0bac06d40f5841207a205cc05d05d600bc34289d7006e154420f828504121e5c0f087690f920c0c1cc828107020b442fe85fb12d2112c2a591ae806f00dc02e82eb005e1a144eb8281050a15441048303087a25a47f383d51dc900de02e82eb005e0e0401b80b903de036e4088f84817300bc2a88457009e113c1c08399017225343018145077646a205cc16908ae08a204ed1c723360bfc2258145235d023e334866d129a113c8d48145239901760258345005e07742a880a308a6113404e91190f8e444c05c80db00ba0d1c0258345011e12aa06dc04b2ad20f6c790409d809600bc0ee843b089a028c1a2855100ce027488891032ad238748f6409d879a012a04dc1e90cda156a01cc4f1040e2032019c4210a2a05dc3348fec805f00e41ce83810136213c4248957005e0924019402f909e0b244248915288e099c12f85810bce493c330802f0129026e04d8551073a00e47a682c90976511c04e824904ce160400b8638813b00e41ce815d0736511c2ad8f4d059212ec0338381013a199c2c0819f281200cc01083ad0762144c632803112a60fe437085f701ea032c7e5403380720e740ae839b288e0e041ef80f500661d9c9078e5f01b6562207ac3cf079a374c2a98f40813b0e7401c855b02ba1674a2383810695026e01c839d070502562ad9447124a057201cc03d073600e4033805f012a06540cc809b109212541f683f1004650dc38586fd0e0a05b4292842b09d210b426382a50b820274025409b812a019c2a8803d07360e7425d81c70a7a3b4ca1b80e5078a234458e8021065a032c1a7409580be019c01c839b0096025425d809b092a02960108a1505760cb460483fb13f1026e01194370a0a0c3c2b1827d045e2f1a04ac0390096017c033803d0736212424a8023286e04dc0578209012e1d6404e8563050a025431885c101362b9433d8519025a13b204ec0f51019026e2b18285012a17042d0409792c6010e036823880730f342a8839b073a0e04033805f0072010c04b809d1432026c8158261203d0276124845f04d6099402784490b4e11cc11082c1165644ea04bc0c707960f342d285b308a2030c5d84043923e0f2c1db83cd007a162404e803b23ca1d9c3b4920f0f92029402186ef03ae025c46840398aa20e7448f83cb076e0f341cd8381007216246e987670ed2483c3e4809d014a040402185a48203017c0338551073a01f47698e110ac6234448a84bb0a0902967e9942707f2397c7c3409d9fee472c70891a6807315441ce805f123e019c1e583cd07360e04063809d1da61144052844908be013c1018209007202bc8dc81012395000e0b7800280730f34769814b08be013c06383cb04060824057803920ba2994080c4930c122cac13e855f0c7900e6224803907960f349e0874b0ece483c0808953124a0fe43308e5f2812460c595918a8203421c838908d293a0f4c15d82b30c1215ec20889da813b0edc1e691a722fa28642c583d30ece0fe49078e5f0bf1026e0ba8ed280eb100c200406b8aa202ec03a800b00d6064a044c87527d64b3400b86cf0f0a02245bd809b2ade3d32044d3eb259a005c36781791ade3d32043c417082628aa016d03520ae1d541c8802a802f1b2c36981df01123b4c0cf8875000e077c01684e10da60274936860b0c76165436786cb0d86067c26c8089010e4c941d884ef02020e7c243801703ca08e40b341e5800e077c016829b09c212dc23583e70585)) (q (ReplayFast.packedGroup 6 0x1424ae6402381960234566811314aa1c7435489bf037e008c5a682bb09461874067813f02d21a3c17685b70e1a13dc3228b4702622cc209fcb4d0c3a1aa409f80c711de4e2c59894bf168504fe09d9335038e1c2475d81d327d20a0c1d98886819f2d3425180630c7204fc06785150282450a011c0cb022629540118063019e0ad40ac848f06de2d0a011c08d159a032c0e3814b166209b4329816907c24b3c176802b053a4cbc41086e906de008c295414b8226295438e89bf029600ac25093148297044c52a82af00b9032e0468acd022629543548b4902ce14040b5408d822629540658b31055e02344df40cb937e032c2078b48819749c43d6875d0f521d4c17c89bf037e052c5a6865307c2032c015414b822653dc52a41138296055c5a480670056003c0898acc8297052c0268b308297019c015815b02962d320adc02b2b8a26fc20a8b4882971d940ab8acd001e2d22046c50905f202340ad948482272d3493887a710260be44df81bf029609140d2849f0eca2d1c59a86eb16621a2c3948062819700445a795c514aa032c0db8189022505ae9c2849d05ee1fbc03182af060a2cc20b3c16b02ce270a0b5c16902d626fc4da82ed270a00640338413136d05ae0b48419166e0bb420a802b00ce4e1452a4169966a10444d9416788322d3a0acc1dd028210820abc40f081a26fa0aac06312ee0504041414fa90210642628a26829749c43d687a30eba0be4286868d057e0d74225818e8293177422c4145835207720a0c12725fa00bcb13413f969e0bdc59b40bb909e004405d413d838e15543b041358f9e1662047c0630c72023c1274103826a020a035c06b102d03fe07f81030aea233a09bc30300c502fe05f8376826b5744061412da882034a090c30f00c504261888062820b0e24406408f85d6023a080c46701a503de4f38557141d03be33d8a990cb60e12074c27f23c6018a070c01b0995021e0438c8d082a28ba06fc3f70279036e13281d081ab056480f81a12231033600884bf0c71030e13e825500c502ae2ea85970625024e140800100c50246a96864c810709bc010c28500c5006e0088638803328b4008899b0036264c00c898104a2262a00dc0191302006c4cd802100c60bec4cb8719131649c42ee87a710265322010c01b133600644c0898b24e21e9c40987a50efe1eb43ae82f9006a265c4c185eb0042262436b830303da086c0c585dd0a1e145c0ab8619030d008600d899b003226044c592710f4e204c17c845b132d006e4cb801101050066516801113360064031898b05ee0084048801b0c46024c4c984f706b2520407482aa8127144c008899b0032018c00d862301be024a010c01113361a3c0104019932e006404140218122262200cc30f132e00444cd85dd00421cbc00d85090032024432884b113121fac347847d132620c441480ab026a1e8c3cd841b05aa4b5c3e5816b03da0e8424880e1020900864cc8997131602444c484a7132a102400d898d0faa0082049c01b132e024c3ea84091319024e35486390a2603dc357401b932e177400d405989ee053c412401b9322016404889890d1e00644c5831b132e1c644cc861d0c861adc414801b0a05024600c8997145a1774284809113260fe4055898f081210744c687d51321024609d8309266a144c0e5943a80b3265c20489af1319006600c8a2c803717ac4c1401993160bb44c482f700c60b9c4cb81c7003601649c9810d01c2006202cc9970126016400cc50b003101660318203027d006e4cb82e705da26244c185eb038e04ec18d871906f203bc00d80930122124419889910302261c32589932bfa1a341fc841d0afa263c3ec933708d9006e0e382ed1312265c09d82e7266a0bdc031923d07f2263c061801b00b20ecc1f640c3838e4e4c1bc85632a8620ec3ea935e8157265c38c81831315020e206899480c705540418063018602ac48a801117322b6c17c80cd0f5a1d7404685de819b24540088b9901862b6c17c871d2bb202aa031c0630106019c53140c3922a018c49389af13ae1f5400780830f19018e0418063005502ae04189d480d7107403540838822020c4ec80111229020e04189d70156154448a95c5097626bc4c2878301ce249c2ee87d51fde123c4e740ab80c6272a041c4110106273c48a801113b2035403185dd139602ac33094cb091a540a055c01113b217743308487097a261428494cb0186064429d89d125021172041c9150822018c49387d5139501ae3e987dd0199008eae2943f15322ef410c94410a6604e200ac015004615141978085025500767a6801d0a490096aac922b07a2153c217401780b60762008d2cd004a07241e381210022004e1d7956e80231cb4012928d265e0f1c58f81790bfe034c2888085002600449668f4d288e255c1d0801703ea133c17581a70e6100960088025005e027c282805c804b0044966823f004a027c0088505014500969668013004a181c008823f1ade00c406080890b02156c4ab944702ba199c1338063102100963968547033250fc9668d6f002600942f892871a6e14941f780c0804b4fac164401380224b34525801300d615446b78025000e141444c40258026154400892cd004a0ca4396806b0a8e065c52585e10bc6153446c8a5910a101ae2a884468027292c00880250e5a05e458f928d0daa) (q (ReplayFast.packedGroup 6 0x2352009c00300c6024c17587410d21000e00180670026000c04288748077048c09380d7023a1a1413d800d006715c43874003802600cc1c392b30d0a01142b58003007e00ec06c95510dfa149c052403b81ca01b45e34033849200cc0178551123e076c3b487c900ba017c1c08013007e00ec02b403380264d7c02880710aaa004c9af805501a6000c00b8263007e00cc44c4017a6be0144038813d0e7d000e4278013007e005c9598387008a1a1443a805f242200ec02185610ac6036418783c9076a03a400181f9048e25a40c6814c802f213c009803f0492247c0ed87690f9221d41c0802f00be017401d801700860c3c1e483b5000601ec44985bb01e602f202bc09b0ab611a40ae4017802600fc43a805d005e19843428279040e005a01dc74f0dde158a00bc3810492213c48f81db0ed21f241cf8017007602543a786ef02bd005e1cf8381002e21241b5808a8087010c072403385a6064c0348744804f173c99485c48027004c01984290026019c02b80270026017403b87d5014901de009802f00ba009c02b805f002215445e384a500da23d403b830d08222514294407783d203d403e8575044e0b0202bc013005e009c29b836f128e159c00889af2bc2340c28f83a70e79009e0098067002600cc03292030026015c02e8027020e02e2013c05f005e154402e8d8d26de026c47082030412030c249809711ea11442ba8079004d015e009802f0aa228fc3af89470492120c3b487c900ca017401980570cc215441c08849052e01dc045c90d081a10443084077802e0f3416840578c5228fc2b9810703ce14bc4244017a2d611a483e4013a65e022c02d806110ea027403580130dfe003c00b84732ade583403b819316f604b200bc8750022022c37f809d050a015c0358013002d01be6c78f4c8027030c14281c9001e004407d932b045e004c9f4806f0421027643a808b013a082410580178dfe0724ae280a1002a005c0c98956802f016c069812d07ca0df45bd8567002d0286ae2800d09ae156c7a6819303ea0e540f4409d8402082c0e4932b2526018402d87810c1a4a5403687030e1609dc00681f50155026601a8965013a2a5c3ad84430ec5022e04c8875011a151405081c70152022c08140a9820e03fc15386fb1529028604c828510ea02340088d6f0142129418f80b312ad02866b7943f0a8a040c083805704224c242e98f4c80af2e7c48e80c10b86171c02b409990ea0234105820912ae2a845e3408d86de1cbc330943f002202341428099038e222c0e98761054619ec0b28336813350fc330872f06de023414286310a8a00446b7823b0a3e026407e86d7028e1a9490b873b08ce170421c40998e5e004408186e90ca60a8c7a684eb26110236105820900623d341648095099e0402045c18502ca2ad2035c1c9050a1cbc25f804d0c621d0c3ba8947020614d419d40598972028423540239e1a0f6c85c4019803226d42088b3680330324078801900ce02c404c4019825e1874058802300b201ac04584170cea0064411800f0f5e0ef2045c06b025e18740588a4d136e02a40078cfb01161914596406b8162127c2468a4d1676021437f405980b201ac24f848d0326041c59d406b856204bc02c802300d607340c9800f0b520314563406b825e1874058808d0046032c00c8a4d0b520314519813114a213dc0678a4f0c8601ac1d540c58e4e49c417c80c4819704bc007808a818b18743d487a71036204c33786eb0349022e045899d019649c2045c08d01160b34062408b8046022c065c7a71026023412280c5821605a2058c0b1018a00444e1802300b22d4420b8b410576128c1ee8b45095e0772062c05902ae26f401180cb082e2cf415d805c8163055c0628023082202c2067c08d297e48ac0b4821f05da2c5416640b18376023402c80230e4e270415d94f7094618744ce830f016226ec346869309ee16dc4dc82ed136652fc4d885dd022a20bc6f940b1861e074c06388ef026226c2046c0590046033c02c808d1242008c27287a90ea6045c031408d8162044c046899c82270324089812f802202344e141138046018c09980f180b2008c067c4111381032e0ab8b4a8193055c062c023082226f2058c099001e049204cc02308220062045c41715910166046802300b210244db4059811a026400589c300b226f40b382c50116121c26084b5003226e40de87ed0fe61f5c3ca87af271e018c13689b1055e02c2045c099001601644de81671386019c00c849d037a1fcc3d7938f00c609b40ee82af1361016604c800b13860164031862309761ba44d8805900c60aa404c800b1386022c4d7899c81170324011405989761cbc04c800b13862adc342836f0a6e14d44a38619137201644d9833b02e604ec0a3808b133a109c4dd405980461a3c176805913761fac4ce81b50bba118204cc0230e4e0b9c0ab8099011a270c4de84bb018a032c1878303133a05a4033812f0d1e23cc00c40cb811a055c4de84bb0dd226c404c89c3018a008c03182a901960c244ce850d0bba0d0a065c063011a055c04c89c3137a12ec0628169062e1a3c03393b1003213bcae640c58c321a1204cc5510022001c14680c502c602641858b2f14a62b2c03180f102d10236208802380462d3c00881571691008e0898a55011a2b340118309061e05a4031868f0c46) (ReplayFast.packedGroup 6 0xbc342800b01cd018e0d9804280bf154401b802f0d0a496400d806700be018c037809501da15d410881fd01ae01cc29a836d109101be029806518ca039405a82e125664b742a8806f0421018e2a88037005e496400d80c300c600fc02e406380ca017c06580bc80bb030c4b480b6807f01940178847006f00dc02e855100ce006c03189fb01ee017c01f841911a500fe05781c701b6223c04191e3007e075a031c03700ba019c02f806300fe025c2ba407f80c600dc02e8551005e019c00d8211047203fc6c784f90299018e01b805d005e019caa886fb00c6291c5e340638aa200bc01b95510dfa1be40e3805d00ca017c033801b0422029405988f500fe0fbc08781070e3e053201bc551006e019c00d805d00ca070c08b8011111d00de01b8062822f09244b1400d8492003200ac249002901ae0358062811b0234031403b8076018a05dc249017504561248140822709240ac40e184920552066c24901c1023e124808e805b09240664003800600b2012c02500c5007e124801e82230924366410d849206e206ec24901b9042e0988062820b000c23d40ff860a018a07ec54300c503ee12482e481ef092427840f584920ab2079c2490e8103c6124865481df000c0d140ed8ac6018a075cbab00c5039e124844481c713d403140df800616ba06dc2490935036600183be81af14dc03140d1800603b2067c24902f5032e5df80628193092434e40c580062e92060c249119502f635380628173000c4aa40b7800605f2059c1d500c502c6001886080e701cc03140ad894a018a055c003101502a63b98062814f09249b640a5821a018a050c00324d5027e0019274813b08b4031409b84ee018a04cc27500c5025606c80628123000c7b9408b80064072040c003203501f6001901080f7000c7bc40798006407a03bc003204101d60018f7480db000c7be40698006416202bc003207d014e13c8062809f09ec031404780064112022c0032059010e0019026806f000c02f805d00ce2f1c036803708a22864052856b092900de00d806700ba2f1c03688f50ee6019438d8d8f03fa010c072801100ba00dc163813900e9010e033805d178e006c3b98003044e0342018c00320b240ec22a8f7e8037000c00d8209008a511a00dc04300ce006c017803100b9006e02e806712c6006c01b404384020824017805d00ce010c01f827b0d0a0ed4181831102fe0262021c0030412010ca234045805e19ca021c429006d00f60018235012500761248141038e074c00e403984921792014c003288d009e00180a680470524015401f8632001c9864013808e0712001c00300c6004c02e801f00f2097c115824d005e017c01181b9004e010c85a843b2165009e02f8577016e15d2011c00300c6017412f822b04ce15440118f2d009e0f6c89440238006018c02e8079007e097c115824d0aa21c6c01380230085009e62e85790ef1007e009805d005e000c104801f004e00a4033803180c6424c278814f14d100a6001806300ba099412685510052159401840278026019c00f8013005e0104104805d0006009c073909327620bc408240278006018c02e8265049a1544013803185260f5476d4027805e1a14001809f0889007e00980670062007c00180630026017401784f114d2520401c897b004e090426f4039807e000c031849907ed00c600980670006007c009802f0d0a027c92c803f00ba0a540718027040e109401c82ab276201da013c5870aed007e1048013004e019c009802f0aa20174001806304ca0e0400f8793056e0ae40838a89091a19e2013c01300ba000c031820904ca00bc2a883810cc2007e018891f23ca1da43e4801f004e19e200fcee11f92164c7c14013802601040018063003e0d44022825f02220fda00fc0130006018c02293eb05d5004e01e80130c92007a021c00300c6012c12f824d21610036104800b028249642b88123010200fc031805b001a075c23b821708fe11944d481192b8a0f9429081f705ba0f8a00fc03d0026048c03880030176005400f8211006600fc031805b001a075c05a81ff23c5007e001803d0026005400f897b000606e40408141007e03ac31c817b26ba004429c8814803f00f402d82010006004c00a81410176047c00f802b08b207c42ee85bd2b19007e0018081062e0b140a0803f00c612641fb801f01be03dc35f85230726427200ac12300e2050405d809f24b201343428779002a084401981230102050401f805b001a085c05680b502a618fa00ac081084a066c18b4013802a00f4009800300c6028c126826500864a540348f9503823e42021c00300c6028c03c823d05d5005601e80130e86000c031809f0d0a251c92c88750392003c39786e9002a0d5c121834904a9004e001803d0026033443a403d8006018c2a2803d0ad60114a3d825f049a099402980510456058417593e30b2a16b415080691f2a3e4c1c688d4807b000c0d6803d0086028c001876c808700f405186850a8a000c03188750e5e1ba4343809101de235201ec057287e15140018043007a080c1048d6f0eb21dec0614043800602eca1f85450026001c379807b074a54b443a84b10682010c4ab407b800602ec0188013000e1bcc330947301a6025202bc00300ad01e612f80da80ef106427e4069864624d202bc4cb0036004a021c063064a)))) (q (q (ReplayFast.packedGroup 5 0x442003c00700360004001803b0c0229a2003c01b0006017c1b780d30022002c2d5400380be000400d80070006004402b800500aa00246bc935f063e018c061809d1566233c4d04003800e006c105800280131cbc14340078036000400384c9020e0c7c01d40078036000402f8017001a0024003805f00220a8c041400d8002006c6bc805501a5002600d800100be005c000805f0e5e006c2a2943f000e0844004836f0206030c16c81008013194c05483a5259e548c2e88646800f006c02f80010b920232000c0070002002400d8061001a01340928011039212fc5bb800f02564964342836512b603ec031400b8bd20862003c001002612e40048487003611bc00380e1001617a410c80d2800f0004009846f00c2016c25c801b000e00841e48014800f006c3958007026a034a010c001002611bc030805b0012006c3608143002b016406940138036002405d846f0005003600080090036003400a40018026004400d80010056002405d8021022a00b404785f701a90086000801b0012004c008800f12b600bc03e80630042064a017c06100b6004c00781c90022000400d80090d82050c04283650e6600ba010c00f0b724a52009c001003600ac00480bb07d6041415b80be8003006c00480610026008400881c90dfe00cc016808f000203cc01e93870aba08641c58036807b00b437f803c80671d0c1b280570e6603d420b80a6804300cc0048289004200ee0458391009500ce009801b0012015c019808300c6098403d806d07264fac04840338036015c0098009006603c494a81070aca19640a2403380ae001426980f08027006c04280c7003600240198127023a0a849698ab301ba08dc3858013000900ce01980f101160e4c0254033822600863be80f50832029a004c0210012006c0ce803a80430084004801b00b6038c03881230066021442740218012049c010402780f201dc356808080430024027801b01de008404383ea8043002400d8084801300fc004806b00bd002601f80210186182c00d8065004e004407e896900ba04a43448009048e530404480a0804f017c01f80210186019400d800f0dfe22342198219004e019c05680d303c5019e069819301b1019601f8429004100fe00d8677007e017e00d887480af19f4045403f821204dc105801b0dfe00fc04d93eb111a4a5410c80d30056011e0c98104807f024c4b4932f017100de02380750896015a017c1930145000e001838f0161006e01b85510036002c033802f24b21a1402f806500de031c08681eb007e03242da80cf1bae5584984809f02e202aa037c551006e017c017801b018601bc07980b680df) (ReplayFast.packedGroup 4 0x1dc0ee94b500e24d7c27980510aaa164400740158012002c001805f0022000400d8193002a071c085802501a24874a5a80c527e2008c03440158036000c0048193002600340058019005617ac02f801108b2000400a80532456005c0f1879f02a21ef415d8bf702362fe200bc04305be19b400b40158326116407480eb043e078c02180450cd22ffc5f483331611004e0058013001a030c005800300be006c00a8193015a006c0c980c30022041c03181e303a6512c05b401586de10cc05b400d8016006c001805f0032000409b8121001a013c00a804903ba114c03b4015809e00ac2f5801501de005e1698bfe802b013c063803505ce00ac00884590e321ba49d982150c8217643ab87a519624aec277842315e1004e32e8048801b006c001820b0016017c00880230061002e00d805f0022000c22c80010012002c03880f9001a2aec007820d1131003600d805f0022000c22c820b009e026401382a10325002e004801b0002017c001800b0186020c305800c801f01f404086b300f1003601580110992228c08380468017002400d8001000600ac1058abb0209002600d800100be005c02f800100360232003c05f0002006c39781150a8a50fc02093e30d7a1d642c640038006001600d932e8007017c000801b0006001c02b80050012)) (q (ReplayFast.packedGroup 2 0x2ec003848701c20454061860b003e000c02f801100021cbc33d8039003a00242a281ce8013006c9678d78800f001408a801b0176017c008800300560004003888f0182037c06a40078012001c00240098412001400d80bb00510016002801b0006017c00884590002002c00680130012005402481dd08a6) (q (ReplayFast.packedGroup 1 0x17c0088003000a02ec00380c10011001e003801b000a02ec02f80110006000437486c70013008c03c4007803600140008487000e0384066801b000a) (ReplayFast.packedGroup 0 0x10036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33226 : (runProg 6 (evenMask 217) (s33226,get4 s33226 0) p33226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h42 h68 h84 h86 h88 h102 h104 h106
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R Z7216 u82 82),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4862 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2038 40),(R Z5716 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2927 49),(R Z6490 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4074,(R Z7360 u83 83),(R u65 Z233 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5000,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2238,(R Z5863 u120 120),Z2238,Z2238⟩,⟨(R (R Z3119 u92 92) u116 116),Z6654,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4470 u96 96),(R (R Z7675 u92 92) u116 116),(R u79 Z551 79)⟩,⟨(R Z1525 u22 22),Z5151,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u42 Z2360 42),Z6112,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3252 127),(R Z6922 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,(R Z4733 u72 72),Z7783,Z723⟩,⟨Z1818,(R Z5548 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2544 49),(R Z6256 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,(R Z7052 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R (R Z7237 u82 82) u92 92),(R u65 Z27 65)⟩,⟨Z1236,(R Z4894 u72 72),Z1236,Z1236⟩,⟨(R u42 Z2087 42),(R Z5748 u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2981 42),Z6530,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u40 Z357 40),Z4134,Z7452,(R u40 Z357 40)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5030,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u42 Z2257 42),Z5931,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3164 127),Z6675,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u68 Z600 68),(R Z4534 u96 96),Z7692,(R u68 Z600 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5189,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6155,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R Z6981 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4756 u72 72),(R Z7812 u116 116),(R u79 Z748 79)⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R Z6292 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7112 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R Z7260 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1283,Z4917,Z1283,Z1283⟩,⟨(R u42 Z2141 42),(R Z5780 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3018,(R Z6558 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4186,Z7604,(R u65 Z450 65)⟩,⟨(R Z1418 u20 20),Z5052,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2288,(R Z6056 u92 92),Z2288,Z2288⟩,⟨Z3208,Z6698,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R Z7724 u116 116),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5472 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u104 104),(R (R Z6188 u82 82) u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3328,Z7007,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4811 u72 72) u87 87),Z7844,(R u15 Z767 15)⟩,⟨(R u38 Z1930 38),(R Z5629 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,Z7129,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4012 u72 72),(R (R Z7290 u82 82) u116 116),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1300,Z4975,Z1300,Z1300⟩,⟨(R u42 Z2162 42),Z5830,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3071,Z6595,Z3071,Z3071⟩⟩,⟨⟨Z502,Z4422,(R Z7647 u92 92),Z502⟩,⟨Z1496,(R Z5116 u96 96),Z1496,Z1496⟩,⟨Z2330,Z6084,Z2330,Z2330⟩,⟨Z3229,Z6891,Z3229,Z3229⟩⟩,⟨⟨Z703,Z4696,Z7755,Z703⟩,⟨Z1774,Z5520,Z1774,Z1774⟩,⟨(R u113 Z2527 113),(R Z6220 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7031 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z889 u22 22),(R Z4834 u72 72),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z1978 40),(R Z5661 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u86 Z2788 86),(R Z6454 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3737,Z7158,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R Z7222 u82 82),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4866 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R Z5729 u96 96) u120 120),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u113 Z2946 113),Z6498,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z4084,(R Z7369 u83 83),Z244⟩,⟨Z1343,(R Z5006 u96 96),Z1343,Z1343⟩,⟨(R u42 Z2243 42),(R Z5867 u120 120),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6659,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z562,Z4496,(R (R Z7679 u92 92) u116 116),Z562⟩,⟨(R u86 Z1534 86),Z5155,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u42 (R u38 Z2365 38) 42),Z6127,(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u127 Z3256 127),(R Z6931 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4739 u72 72),Z7790,(R u15 Z731 15)⟩,⟨(R u40 Z1823 40),Z5573,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2548 49),(R Z6264 u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3555,(R Z7067 u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7244 u82 82),(R u65 Z31 65)⟩,⟨Z1259,(R (R Z4898 u72 72) u120 120),Z1259,Z1259⟩,⟨Z2121,(R Z5752 u96 96),Z2121,Z2121⟩,⟨Z2995,Z6538,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u96 96),(R Z7574 u92 92),(R u1 Z415 1)⟩,⟨Z1395,Z5034,Z1395,Z1395⟩,⟨Z2261,Z6030,Z2261,Z2261⟩,⟨Z3177,Z6682,Z3177,Z3177⟩⟩,⟨⟨(R u68 Z609 68),(R Z4546 u96 96),Z7696,(R u68 Z609 68)⟩,⟨(R Z1627 u24 24),(R Z5430 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6989 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4762 u72 72),(R Z7816 u116 116),(R u79 Z752 79)⟩,⟨Z1912,(R Z5602 u96 96),Z1912,Z1912⟩,⟨Z2664,Z6312,Z2664,Z2664⟩,⟨Z3616,(R Z7116 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,(R Z3978 u72 72),(R Z7268 u82 82),Z88⟩,⟨Z1288,(R Z4953 u87 87),Z1288,Z1288⟩,⟨(R u42 Z2145 42),Z5784,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3036 63),Z6563,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z471,(R Z4368 u87 87),Z7628,Z471⟩,⟨Z1454,(R Z5092 u87 87),Z1454,Z1454⟩,⟨(R Z2292 u106 106),Z6064,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3214,(R Z6703 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z669,Z4648,(R Z7731 u116 116),Z669⟩,⟨(R u42 (R u38 Z1729 38) 42),(R (R Z5503 u87 87) u120 120),(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨(R Z2505 u104 104),(R Z6194 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3397,Z7012,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4815 u72 72) u96 96),Z7848,(R u79 Z791 79)⟩,⟨(R u38 Z1934 38),Z5643,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2733 113),Z6426,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3701,(R Z7134 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4030 u72 72),(R Z7331 u83 83),(R (R u68 Z189 68) u72 72)⟩,⟨Z1304,(R Z4980 u96 96),Z1304,Z1304⟩,⟨Z2212,Z5834,Z2212,Z2212⟩,⟨Z3087,Z6610,Z3087,Z3087⟩⟩,⟨⟨(R Z509 u106 106),Z4430,(R Z7651 u92 92),(R Z509 u106 106)⟩,⟨Z1501,Z5132,Z1501,Z1501⟩,⟨Z2344,(R Z6090 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3235 63),Z6897,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z709,Z4706,Z7759,Z709⟩,⟨Z1791,Z5528,Z1791,Z1791⟩,⟨(R u113 Z2531 113),(R Z6228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z7035 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z940 u20 20),(R Z4839 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2022,Z5670,Z2022,Z2022⟩,⟨(R u63 Z2814 63),(R Z6464 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,Z7162,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R (R Z7227 u82 82) u92 92),(R u65 Z19 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4879 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5739 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u113 Z2955 113),Z6511,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4100,(R Z7390 u83 83),(R u86 Z281 86)⟩,⟨Z1350,(R Z5010 u96 96),Z1350,Z1350⟩,⟨Z2248,(R Z5872 u120 120),Z2248,Z2248⟩,⟨(R u63 Z3137 63),(R Z6664 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4504 u120 120),(R Z7683 u92 92),(R Z586 u4 4)⟩,⟨(R u86 Z1544 86),Z5168,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2377,Z6132,Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z6972 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4745 u72 72),Z7803,(R u15 Z737 15)⟩,⟨(R u40 Z1830 40),Z5580,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2572 113),(R Z6276 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3566,Z7097,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7249 u82 82),(R u1 Z40 1)⟩,⟨Z1265,(R (R Z4902 u72 72) u120 120),Z1265,Z1265⟩,⟨(R Z2131 u106 106),(R Z5765 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3006,Z6547,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z426 1),Z4168,Z7578,(R u1 Z426 1)⟩,⟨Z1401,(R Z5044 u120 120),Z1401,Z1401⟩,⟨Z2274,(R Z6035 u82 82),Z2274,Z2274⟩,⟨Z3196,Z6687,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4568,Z7708,(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R (R Z5440 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6167,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6993,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4800 u72 72) u87 87),Z7835,(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z5606 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2671 u20 20),Z6330,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3620,Z7120,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3996 u72 72),(R Z7281 u82 82),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1292,(R Z4961 u87 87),Z1292,Z1292⟩,⟨(R u42 Z2149 42),Z5788,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3050 127),Z6568,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4378 u96 96),(R Z7638 u92 92),(R u42 Z478 42)⟩,⟨Z1469,Z5103,Z1469,Z1469⟩,⟨Z2301,Z6070,Z2301,Z2301⟩,⟨Z3221,Z6710,Z3221,Z3221⟩⟩,⟨⟨Z688,Z4680,Z7740,Z688⟩,⟨(R Z1761 u102 102),(R Z5508 u87 87),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2514 49),(R Z6203 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,Z7022,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4821 u72 72),(R Z7852 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5648,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2744 113),(R Z6438 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3708,(R Z7142 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4038 u72 72) u120 120),(R (R Z7341 u83 83) u92 92),(R u1 Z201 1)⟩,⟨Z1308,Z4986,Z1308,Z1308⟩,⟨Z2218,(R Z5854 u120 120),Z2218,Z2218⟩,⟨Z3093,(R Z6618 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R Z7658 u92 92),(R u15 Z518 15)⟩,⟨Z1507,(R Z5138 u96 96),Z1507,Z1507⟩,⟨(R u42 Z2349 42),Z6095,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3241 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,Z4714,Z7764,Z715⟩,⟨Z1799,(R Z5536 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2535 113),(R Z6242 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7042 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z1038,(R (R Z4851 u72 72) u96 96),Z1038,Z1038⟩,⟨(R Z2028 u104 104),Z5704,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6475 u92 92),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3763,Z7166,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R Z7233 u82 82) u92 92),(R u65 Z23 65)⟩,⟨(R Z1151 u24 24),(R Z4890 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2050 40),(R (R Z5744 u96 96) u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2965,(R Z6522 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z4114,(R Z7424 u92 92),(R u15 Z308 15)⟩,⟨Z1361,Z5016,Z1361,Z1361⟩,⟨(R u42 Z2253 42),Z5903,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3153 127),Z6670,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4514 u96 96),(R Z7687 u92 92),(R Z590 u4 4)⟩,⟨Z1553,(R Z5180 u120 120),Z1553,Z1553⟩,⟨(R (R Z2395 u102 102) u106 106),Z6148,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z6977 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4749 u72 72),Z7808,(R u79 Z744 79)⟩,⟨(R u68 Z1848 68),(R Z5585 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2594,(R Z6286 u83 83),Z2594,Z2594⟩,⟨Z3585,Z7105,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R (R Z7254 u82 82) u116 116),(R u1 Z44 1)⟩,⟨Z1274,Z4909,Z1274,Z1274⟩,⟨(R u42 Z2137 42),(R Z5776 u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3014 u106 106),Z6552,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,Z7586,(R u65 Z441 65)⟩,⟨Z1410,(R Z5048 u120 120),Z1410,Z1410⟩,⟨Z2278,Z6042,Z2278,Z2278⟩,⟨Z3200,(R Z6692 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4584,Z7719,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5462 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,(R Z6174 u82 82),Z2477,Z2477⟩,⟨Z3324,(R Z6998 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4807 u72 72) u87 87),(R Z7840 u116 116),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5613,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u49 Z2706 49),(R Z6404 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7125 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4004 u72 72),(R Z7285 u82 82),(R u65 Z129 65)⟩,⟨Z1296,Z4966,Z1296,Z1296⟩,⟨(R u42 Z2153 42),Z5826,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3061 127),Z6587,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,(R Z4412 u120 120),(R Z7642 u92 92),Z491⟩,⟨Z1491,Z5111,Z1491,Z1491⟩,⟨Z2326,Z6079,Z2326,Z2326⟩,⟨Z3225,(R Z6885 u83 83),Z3225,Z3225⟩⟩,⟨⟨Z695,Z4688,(R Z7745 u116 116),Z695⟩,⟨Z1770,Z5515,Z1770,Z1770⟩,⟨(R u49 Z2522 49),(R Z6212 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3452,Z7027,Z3452,Z3452⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4825 u72 72),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u38 Z1942 38),(R Z5655 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2756 38),Z6446,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3722,Z7148,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4046 u72 72),(R Z7354 u83 83),(R u65 Z225 65)⟩,⟨Z1324,Z4990,Z1324,Z1324⟩,⟨Z2229,Z5858,Z2229,Z2229⟩,⟨Z3097,Z6623,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z543 79),Z4462,(R Z7665 u92 92),(R u79 Z543 79)⟩,⟨Z1516,(R (R Z5145 u96 96) u120 120),Z1516,Z1516⟩,⟨(R u42 Z2355 42),Z6100,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3248 127),(R Z6911 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R Z4724 u120 120),Z7768,Z719⟩,⟨Z1813,(R Z5541 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2540 113),(R Z6250 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z7048 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u86 Z1057 86),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5712 u96 96),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z2881 u24 24),(R (R Z6483 u92 92) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3773,(R Z7171 u116 116),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R Z7217 u82 82),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4863 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5726 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2932 49),(R Z6492 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4076,(R Z7361 u83 83),(R u65 Z237 65)⟩,⟨(R Z1339 u82 82),Z5001,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨(R Z3120 u92 92),Z6655,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),Z4484,(R Z7676 u92 92),(R u79 Z555 79)⟩,⟨(R u86 Z1531 86),Z5152,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u42 Z2361 42),Z6118,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3253 127),(R Z6924 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4736 u72 72) u87 87),Z7785,(R u15 Z726 15)⟩,⟨(R u40 Z1819 40),Z5550,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2545 49),(R Z6258 u83 83),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,(R Z7058 u83 83),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7238 u82 82),(R u65 Z28 65)⟩,⟨Z1247,(R (R Z4895 u72 72) u120 120),Z1247,Z1247⟩,⟨(R u42 Z2090 42),(R Z5749 u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u42 Z2984 42),Z6534,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4138,(R Z7567 u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5031,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u42 Z2258 42),Z5935,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3165 127),(R Z6678 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4538 u96 96),Z7693,(R u68 Z602 68)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5190 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z6982,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4757 u72 72) u96 96),Z7813,(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),Z5597,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2632 113),(R Z6302 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7113 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3963 u120 120),(R (R Z7262 u82 82) u116 116),(R u65 Z66 65)⟩,⟨Z1285,(R Z4918 u120 120),Z1285,Z1285⟩,⟨(R u42 Z2142 42),Z5781,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3024 63),(R Z6559 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4188,Z7608,(R u65 Z452 65)⟩,⟨(R Z1420 u20 20),(R Z5054 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2289 u106 106),Z6058,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3209,Z6699,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R Z4640 u120 120),Z7726,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5496 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u104 104),(R Z6190 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3378,Z7008,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4812 u72 72) u87 87),Z7845,(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),Z5630,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2727 113),Z6411,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,Z7131,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4020 u72 72),(R (R Z7291 u82 82) u116 116),(R u68 Z182 68)⟩,⟨Z1301,(R Z4976 u120 120),Z1301,Z1301⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨Z3080,Z6600,Z3080,Z3080⟩⟩,⟨⟨Z506,Z4424,(R Z7648 u92 92),Z506⟩,⟨Z1497,Z5125,Z1497,Z1497⟩,⟨Z2338,Z6086,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6893,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R Z4698 u120 120),(R Z7756 u116 116),Z704⟩,⟨Z1786,(R Z5521 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2528 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z7032,Z3465,Z3465⟩⟩,⟨⟨Z934,(R (R Z4835 u72 72) u120 120),Z934,Z934⟩,⟨Z2015,(R Z5662 u96 96),Z2015,Z2015⟩,⟨(R u86 Z2797 86),(R Z6455 u92 92),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3739,Z7159,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R (R Z7224 u82 82) u116 116),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4867 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5730 u96 96),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u113 Z2947 113),Z6503,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z4090,(R Z7375 u83 83),Z247⟩,⟨Z1344,(R Z5007 u96 96),Z1344,Z1344⟩,⟨(R u42 Z2244 42),Z5868,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3124,Z6660,Z3124,Z3124⟩⟩,⟨⟨Z565,Z4498,(R Z7680 u92 92),Z565⟩,⟨(R u86 Z1535 86),Z5156,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u42 (R u38 Z2366 38) 42),Z6128,(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u127 Z3257 127),(R Z6959 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4740 u72 72) u96 96),Z7792,(R u15 Z732 15)⟩,⟨(R u40 Z1824 40),(R Z5574 u120 120),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2549 49),(R Z6270 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,Z7071,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7246 u82 82),(R u65 Z32 65)⟩,⟨Z1260,(R Z4899 u72 72),Z1260,Z1260⟩,⟨Z2122,Z5762,Z2122,Z2122⟩,⟨Z2998,Z6539,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z420 1),Z4158,(R (R Z7575 u92 92) u116 116),(R u1 Z420 1)⟩,⟨Z1397,Z5035,Z1397,Z1397⟩,⟨Z2262,Z6031,Z2262,Z2262⟩,⟨Z3190,Z6683,Z3190,Z3190⟩⟩,⟨⟨(R Z614 u92 92),(R Z4548 u96 96),Z7700,(R Z614 u92 92)⟩,⟨(R Z1628 u24 24),(R (R Z5432 u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6162,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z6990,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4764 u72 72),Z7817,(R u79 Z753 79)⟩,⟨Z1913,(R Z5603 u96 96),Z1913,Z1913⟩,⟨Z2668,Z6314,Z2668,Z2668⟩,⟨Z3617,(R Z7117 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3980 u72 72),(R Z7270 u82 82),(R u1 Z101 1)⟩,⟨Z1289,(R (R Z4955 u87 87) u96 96),Z1289,Z1289⟩,⟨(R u42 Z2146 42),Z5785,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3037 63),Z6564,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4370,(R Z7631 u116 116),(R u42 Z472 42)⟩,⟨Z1455,(R Z5098 u87 87),Z1455,Z1455⟩,⟨(R Z2294 u106 106),Z6066,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3215,(R Z6704 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z671,Z4674,Z7736,Z671⟩,⟨(R u42 (R u38 Z1730 38) 42),(R Z5504 u87 87),(R u42 (R u38 Z1730 38) 42),(R u42 (R u38 Z1730 38) 42)⟩,⟨(R u49 Z2509 49),(R Z6195 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z7013 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z4816 u72 72),(R Z7849 u116 116),Z811⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5644 u120 120),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2738 113),Z6430,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,Z7135,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,(R Z4032 u72 72),(R (R Z7332 u83 83) u92 92),Z194⟩,⟨Z1305,Z4981,Z1305,Z1305⟩,⟨Z2214,(R Z5835 u120 120),Z2214,Z2214⟩,⟨Z3089,Z6612,Z3089,Z3089⟩⟩,⟨⟨(R Z510 u106 106),Z4440,(R Z7652 u92 92),(R Z510 u106 106)⟩,⟨Z1503,Z5134,Z1503,Z1503⟩,⟨Z2345,(R Z6091 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z6898 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,Z4708,(R Z7760 u116 116),Z710⟩,⟨Z1796,(R Z5529 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2532 113),(R Z6230 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z7036,Z3491,Z3491⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4846 u72 72) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),Z5671,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6470 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7163,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R (R Z7228 u82 82) u92 92),(R u65 Z20 65)⟩,⟨Z1141,(R (R Z4880 u72 72) u120 120),Z1141,Z1141⟩,⟨(R u40 Z2047 40),(R (R Z5740 u96 96) u120 120),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2956 113),Z6514,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4106,(R Z7391 u83 83),(R u86 Z290 86)⟩,⟨Z1355,(R Z5011 u96 96),Z1355,Z1355⟩,⟨Z2249,Z5879,Z2249,Z2249⟩,⟨(R u63 Z3140 63),Z6666,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u4 4),Z4510,(R Z7684 u92 92),(R Z587 u4 4)⟩,⟨Z1545,(R Z5169 u120 120),Z1545,Z1545⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z6973 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4746 u72 72),Z7804,(R u15 Z741 15)⟩,⟨Z1832,(R Z5581 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2573 113),(R Z6278 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,Z7098,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R Z7251 u82 82),(R u1 Z41 1)⟩,⟨Z1267,(R Z4906 u87 87),Z1267,Z1267⟩,⟨(R Z2133 u106 106),Z5767,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3009,Z6548,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z434 65),Z4170,Z7582,(R u65 Z434 65)⟩,⟨Z1404,Z5045,Z1404,Z1404⟩,⟨Z2275,(R Z6036 u82 82),Z2275,Z2275⟩,⟨Z3197,Z6688,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),Z4574,(R Z7709 u116 116),(R u15 Z630 15)⟩,⟨Z1659,(R Z5441 u87 87),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6168,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6995,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4801 u72 72) u87 87),Z7836,(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5607 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2672 u20 20),(R Z6338 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3642,Z7122,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3998 u72 72),(R Z7282 u82 82),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1293,(R Z4962 u87 87),Z1293,Z1293⟩,⟨(R u42 Z2150 42),Z5823,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3051 127),Z6571,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z480,Z4398,(R Z7639 u92 92),Z480⟩,⟨Z1470,(R Z5104 u96 96),Z1470,Z1470⟩,⟨Z2317,Z6071,Z2317,Z2317⟩,⟨Z3222,Z6711,Z3222,Z3222⟩⟩,⟨⟨Z692,(R Z4682 u120 120),Z7742,Z692⟩,⟨(R Z1762 u106 106),Z5509,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2515 49),(R Z6204 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z7023,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4822 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5650 u120 120),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,Z7143,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4040 u72 72) u120 120),(R (R Z7342 u83 83) u92 92),(R u1 Z211 1)⟩,⟨Z1314,Z4987,Z1314,Z1314⟩,⟨Z2219,Z5855,Z2219,Z2219⟩,⟨Z3094,(R Z6619 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R Z7662 u92 92),(R u15 Z519 15)⟩,⟨Z1510,(R Z5140 u96 96),Z1510,Z1510⟩,⟨(R u38 Z2350 38),Z6096,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3242 63),(R Z6906 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z716,Z4716,Z7765,Z716⟩,⟨Z1808,(R Z5538 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R Z6244 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7043 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z4853 u72 72) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,(R Z5706 u120 120),Z2029,Z2029⟩,⟨Z2860,(R Z6476 u92 92),Z2860,Z2860⟩,⟨Z3764,Z7168,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R (R Z7234 u82 82) u92 92),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R (R Z4891 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R Z5745 u96 96),Z2083,Z2083⟩,⟨(R u42 Z2968 42),(R Z6523 u116 116),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z341 79),Z4116,(R Z7429 u92 92),(R u79 Z341 79)⟩,⟨Z1364,Z5017,Z1364,Z1364⟩,⟨(R u42 Z2254 42),(R Z5907 u92 92),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3154 127),Z6671,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4522 u96 96),Z7688,(R Z591 u4 4)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5181,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6150,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R Z6978 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4750 u72 72),(R Z7809 u116 116),(R u79 Z745 79)⟩,⟨(R u68 Z1853 68),(R Z5587 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2597 49),(R Z6287 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7106,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7255 u82 82),(R u1 Z45 1)⟩,⟨Z1277,(R Z4910 u96 96),Z1277,Z1277⟩,⟨(R u42 Z2138 42),Z5777,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3015 u106 106),Z6554,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4178 u120 120),Z7587,(R u65 Z446 65)⟩,⟨Z1413,Z5049,Z1413,Z1413⟩,⟨Z2285,Z6050,Z2285,Z2285⟩,⟨Z3201,Z6694,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4586,Z7721,(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5467 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2492,(R Z6182 u82 82),Z2492,Z2492⟩,⟨Z3325,Z6999,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4808 u72 72) u87 87),(R Z7841 u116 116),(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5614 u120 120),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u49 Z2707 49),Z6406,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,Z7126,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4006 u72 72) u96 96),(R Z7286 u82 82),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1297,(R Z4968 u96 96),Z1297,Z1297⟩,⟨(R u42 Z2154 42),Z5827,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3062 127),Z6588,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z496,Z4418,(R Z7643 u92 92),Z496⟩,⟨Z1492,(R Z5112 u120 120),Z1492,Z1492⟩,⟨Z2327,Z6080,Z2327,Z2327⟩,⟨Z3226,Z6888,Z3226,Z3226⟩⟩,⟨⟨Z696,Z4690,Z7746,Z696⟩,⟨Z1771,Z5517,Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R Z6214 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7028 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z4827 u72 72) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u38 Z1943 38),(R Z5657 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2765 38),Z6448,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3725,(R Z7149 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4048 u72 72),(R Z7356 u83 83),(R u65 Z226 65)⟩,⟨Z1333,(R Z4991 u96 96),Z1333,Z1333⟩,⟨Z2230,(R Z5860 u120 120),Z2230,Z2230⟩,⟨Z3100,Z6624,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z544 79),Z4464,(R Z7666 u92 92),(R u79 Z544 79)⟩,⟨Z1519,(R Z5146 u96 96),Z1519,Z1519⟩,⟨(R u38 Z2357 38),(R Z6102 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z6912 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,(R Z4726 u120 120),Z7770,Z720⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,⟨Z2541,(R Z6251 u83 83),Z2541,Z2541⟩,⟨Z3517,(R Z7049 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u86 Z1058 86),(R (R Z4857 u72 72) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5713 u96 96),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2912,(R Z6486 u92 92),Z2912,Z2912⟩,⟨Z3774,Z7172,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R Z7219 u82 82),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4864 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2040 40),(R Z5727 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),Z6494,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4078 u96 96),(R Z7365 u83 83),(R u65 Z238 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5002 u96 96),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R (R Z3121 u92 92) u116 116),Z6656,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R Z7677 u92 92),(R u79 Z556 79)⟩,⟨Z1532,Z5153,Z1532,Z1532⟩,⟨(R u38 Z2362 38),(R Z6124 u92 92),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R Z6926 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4737 u72 72),Z7787,(R u15 Z727 15)⟩,⟨Z1820,(R Z5563 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2546 49),(R Z6260 u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3543,(R Z7063 u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7242 u82 82),(R u65 Z29 65)⟩,⟨Z1256,(R Z4896 u72 72),Z1256,Z1256⟩,⟨(R u42 Z2093 42),(R (R Z5750 u96 96) u120 120),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z2987,Z6535,Z2987,Z2987⟩⟩,⟨⟨Z406,Z4140,(R Z7568 u92 92),Z406⟩,⟨(R Z1390 u92 92),Z5032,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2259,(R Z5943 u116 116),Z2259,Z2259⟩,⟨(R u127 Z3166 127),(R Z6679 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z604,(R (R Z4542 u96 96) u120 120),(R Z7694 u116 116),Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5191 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z6984,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4758 u72 72),Z7814,(R u79 Z750 79)⟩,⟨Z1897,(R Z5598 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6310,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7114 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u72 72),(R Z7264 u82 82),(R u65 Z68 65)⟩,⟨Z1286,Z4919,Z1286,Z1286⟩,⟨(R u42 Z2143 42),Z5782,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3025 63),(R Z6560 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R Z4356 u87 87),Z7611,Z455⟩,⟨Z1447,Z5056,Z1447,Z1447⟩,⟨(R Z2290 u106 106),Z6062,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3210,Z6700,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),Z4644,Z7729,(R u79 Z659 79)⟩,⟨Z1712,(R Z5498 u87 87),Z1712,Z1712⟩,⟨Z2503,(R Z6191 u82 82),Z2503,Z2503⟩,⟨Z3392,Z7010,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z785 79),(R Z4813 u72 72),(R Z7846 u116 116),(R u79 Z785 79)⟩,⟨(R u38 Z1932 38),Z5638,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2731 113),Z6412,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3670,Z7132,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4026 u72 72),(R Z7292 u82 82),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1302,Z4977,Z1302,Z1302⟩,⟨Z2191,(R Z5832 u120 120),Z2191,Z2191⟩,⟨Z3085,Z6607,Z3085,Z3085⟩⟩,⟨⟨(R Z507 u106 106),(R Z4426 u96 96),(R (R Z7649 u92 92) u116 116),(R Z507 u106 106)⟩,⟨Z1499,(R Z5127 u96 96),Z1499,Z1499⟩,⟨Z2342,Z6087,Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,(R Z4700 u120 120),Z7757,Z706⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u113 Z2529 113),(R Z6226 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,Z7033,Z3467,Z3467⟩⟩,⟨⟨Z935,(R Z4836 u72 72),Z935,Z935⟩,⟨Z2016,Z5667,Z2016,Z2016⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6456 u92 92),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3741,(R Z7160 u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R Z7225 u82 82),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4877 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5731 u96 96),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u113 Z2952 113),Z6504,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4092,(R Z7386 u83 83),(R u38 Z262 38)⟩,⟨Z1345,(R Z5008 u96 96),Z1345,Z1345⟩,⟨(R u42 Z2245 42),(R Z5869 u120 120),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3127 63),(R Z6662 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z577,Z4500,(R Z7681 u92 92),Z577⟩,⟨Z1536,Z5166,Z1536,Z1536⟩,⟨(R u42 Z2367 42),Z6130,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3258 127),Z6960,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4741 u72 72),(R Z7795 u116 116),(R u15 Z733 15)⟩,⟨Z1826,Z5576,Z1826,Z1826⟩,⟨(R u49 Z2550 49),(R Z6272 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,(R Z7095 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7247 u82 82),(R u65 Z34 65)⟩,⟨Z1262,(R Z4900 u72 72),Z1262,Z1262⟩,⟨Z2128,Z5763,Z2128,Z2128⟩,⟨Z3002,Z6540,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z4160,(R Z7576 u92 92),(R u1 Z423 1)⟩,⟨Z1398,Z5042,Z1398,Z1398⟩,⟨Z2267,Z6032,Z2267,Z2267⟩,⟨Z3194,Z6684,Z3194,Z3194⟩⟩,⟨⟨Z618,(R Z4550 u96 96),(R Z7702 u116 116),Z618⟩,⟨Z1629,(R Z5433 u87 87),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6163,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z6991,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4765 u72 72) u120 120),Z7833,(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R Z5604 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2669 u20 20),Z6319,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3618,Z7118,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3990 u72 72) u87 87),(R Z7278 u82 82),(R u1 Z102 1)⟩,⟨Z1290,(R Z4956 u87 87),Z1290,Z1290⟩,⟨(R u42 Z2147 42),(R Z5786 u120 120),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3045 127),Z6566,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z474 42),Z4374,Z7632,(R u42 Z474 42)⟩,⟨Z1464,(R (R Z5099 u87 87) u120 120),Z1464,Z1464⟩,⟨Z2295,Z6067,Z2295,Z2295⟩,⟨Z3217,(R Z6706 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z682,Z4676,(R Z7738 u116 116),Z682⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5506 u87 87) u120 120),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2510 49),(R Z6196 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,Z7014,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4818 u72 72),(R Z7850 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5645,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2739 113),Z6434,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,Z7136,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4034 u72 72),(R (R Z7333 u83 83) u92 92),(R u1 Z199 1)⟩,⟨Z1306,Z4983,Z1306,Z1306⟩,⟨Z2215,Z5837,Z2215,Z2215⟩,⟨Z3091,Z6615,Z3091,Z3091⟩⟩,⟨⟨(R Z511 u106 106),Z4446,(R Z7655 u92 92),(R Z511 u106 106)⟩,⟨Z1504,(R Z5135 u120 120),Z1504,Z1504⟩,⟨Z2347,(R Z6092 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6900,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z712,(R Z4710 u120 120),Z7761,Z712⟩,⟨Z1797,Z5531,Z1797,Z1797⟩,⟨(R u113 Z2533 113),(R Z6232 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7040 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z1023,(R Z4848 u72 72),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z5693,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6472 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R Z7164 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7230 u82 82) u92 92),(R u65 Z21 65)⟩,⟨Z1142,(R Z4881 u72 72),Z1142,Z1142⟩,⟨(R u40 Z2048 40),(R Z5741 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2958 113),Z6518,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4108,(R Z7397 u83 83),(R (R Z295 u72 72) u102 102)⟩,⟨Z1356,Z5013,Z1356,Z1356⟩,⟨Z2250,Z5883,Z2250,Z2250⟩,⟨(R u127 Z3151 127),Z6667,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,Z4511,(R (R Z7685 u92 92) u116 116),Z588⟩,⟨(R u86 Z1546 86),Z5178,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2384,Z6139,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6974 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4747 u72 72),(R Z7805 u116 116),(R u79 Z742 79)⟩,⟨(R u40 Z1835 40),Z5583,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2575 113),(R Z6280 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,Z7102,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7252 u82 82),(R u1 Z42 1)⟩,⟨Z1268,Z4907,Z1268,Z1268⟩,⟨(R Z2134 u106 106),Z5774,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z6550,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,Z7583,(R u65 Z437 65)⟩,⟨Z1406,Z5046,Z1406,Z1406⟩,⟨Z2276,(R Z6038 u83 83),Z2276,Z2276⟩,⟨Z3198,(R Z6690 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4576,Z7710,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5451 u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,(R (R Z6170 u82 82) u83 83),Z2454,Z2454⟩,⟨Z3318,Z6996,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7838,(R u15 Z761 15)⟩,⟨Z1923,Z5611,Z1923,Z1923⟩,⟨(R Z2673 u20 20),Z6344,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3644,Z7123,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4000 u72 72),(R Z7283 u82 82),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1294,(R (R Z4963 u87 87) u120 120),Z1294,Z1294⟩,⟨(R u42 Z2151 42),Z5824,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z486,Z4408,(R (R Z7640 u92 92) u116 116),Z486⟩,⟨Z1471,Z5105,Z1471,Z1471⟩,⟨Z2318,Z6072,Z2318,Z2318⟩,⟨Z3223,Z6712,Z3223,Z3223⟩⟩,⟨⟨Z693,(R Z4684 u120 120),Z7743,Z693⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5510 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2518 49),(R Z6210 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R Z7024 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4823 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5652,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2750,Z6443,Z2750,Z2750⟩,⟨Z3718,Z7144,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4042 u72 72),(R Z7343 u83 83),(R u1 Z213 1)⟩,⟨Z1320,(R Z4988 u120 120),Z1320,Z1320⟩,⟨Z2223,Z5856,Z2223,Z2223⟩,⟨Z3095,(R Z6620 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),(R Z4458 u120 120),(R Z7663 u92 92),(R u15 Z531 15)⟩,⟨Z1512,(R Z5142 u96 96),Z1512,Z1512⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6098,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u63 Z3244 63),(R Z6907 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z717,Z4720,(R Z7766 u116 116),Z717⟩,⟨Z1809,(R (R Z5539 u96 96) u120 120),Z1809,Z1809⟩,⟨(R u113 Z2537 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7044 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4854 u72 72) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5709 u96 96),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z2870,(R Z6478 u92 92),Z2870,Z2870⟩,⟨Z3765,Z7169,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z4892 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2084 42),(R Z5746 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u42 Z2977 42),Z6526,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4118,(R (R Z7431 u92 92) u116 116),(R u79 Z344 79)⟩,⟨Z1366,(R Z5018 u120 120),Z1366,Z1366⟩,⟨(R u42 Z2255 42),Z5915,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4530 u96 96),Z7689,(R u68 Z593 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5183,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2397 u106 106),Z6151,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4753 u72 72) u87 87),Z7810,(R u79 Z746 79)⟩,⟨(R u68 Z1859 68),Z5588,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2598 49),(R Z6288 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R Z7107 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R Z7256 u82 82),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1280,Z4911,Z1280,Z1280⟩,⟨(R u42 Z2139 42),Z5778,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3016 u106 106),Z6555,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u120 120),Z7592,(R u65 Z447 65)⟩,⟨(R Z1415 u20 20),Z5050,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2286,Z6052,Z2286,Z2286⟩,⟨Z3202,Z6695,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),Z4588,Z7722,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5469 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2493,(R Z6184 u82 82),Z2493,Z2493⟩,⟨Z3326,Z7000,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4809 u72 72) u87 87),Z7842,(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5615,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u49 Z2713 49),Z6407,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3661,Z7127,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4008 u72 72) u96 96),(R Z7288 u82 82),(R u68 Z176 68)⟩,⟨Z1298,Z4969,Z1298,Z1298⟩,⟨(R u42 Z2155 42),Z5828,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3063 127),(R Z6591 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z497,Z4419,(R Z7644 u92 92),Z497⟩,⟨Z1494,Z5114,Z1494,Z1494⟩,⟨Z2328,Z6082,Z2328,Z2328⟩,⟨Z3227,(R Z6889 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z697,Z4692,Z7747,Z697⟩,⟨Z1772,(R Z5518 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2525 113),(R Z6218 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7029,Z3456,Z3456⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4828 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1944 38),(R Z5659 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2767 38),(R Z6451 u92 92),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3733,Z7150,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4070,(R Z7357 u83 83),(R u65 Z227 65)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4992,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2236,(R Z5861 u120 120),Z2236,Z2236⟩,⟨Z3109,Z6627,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z545 79),Z4466,(R Z7673 u92 92),(R u79 Z545 79)⟩,⟨(R Z1521 u22 22),(R Z5147 u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2358,(R Z6104 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6915 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R Z4728 u120 120),Z7774,Z721⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u49 Z2542 49),(R Z6254 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3521,(R (R Z7050 u82 82) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z4858 u72 72) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2036 40),(R (R Z5714 u96 96) u120 120),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2920 49),(R Z6487 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3793,(R (R Z7178 u82 82) u83 83),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R Z7221 u82 82),(R u1 Z8 1)⟩,⟨(R u86 Z1112 86),(R (R Z4865 u72 72) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5728 u96 96),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2943 113),Z6495,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4080 u96 96),(R Z7368 u83 83),(R u65 Z239 65)⟩,⟨Z1341,(R Z5004 u96 96),Z1341,Z1341⟩,⟨Z2242,(R Z5866 u120 120),Z2242,Z2242⟩,⟨(R (R Z3122 u92 92) u116 116),Z6658,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R Z7678 u92 92),(R u79 Z557 79)⟩,⟨Z1533,(R Z5154 u120 120),Z1533,Z1533⟩,⟨(R u38 Z2363 38),Z6126,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3255 127),(R Z6930 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4738 u72 72),(R Z7788 u116 116),(R u15 Z730 15)⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R Z6262 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R Z7066 u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7243 u82 82),(R u65 Z30 65)⟩,⟨Z1257,(R Z4897 u72 72),Z1257,Z1257⟩,⟨Z2109,(R (R Z5751 u96 96) u120 120),Z2109,Z2109⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R Z7573 u92 92),(R u1 Z414 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5033 u120 120),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2260,Z5947,Z2260,Z2260⟩,⟨Z3175,(R Z6680 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4544 u96 96) u120 120),Z7695,(R u68 Z606 68)⟩,⟨Z1619,(R Z5418 u87 87),Z1619,Z1619⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z6987,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4760 u72 72),(R Z7815 u116 116),(R u79 Z751 79)⟩,⟨Z1911,(R Z5600 u96 96),Z1911,Z1911⟩,⟨(R (R Z2645 u83 83) u116 116),Z6311,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3615,(R (R Z7115 u92 92) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3976 u72 72),(R Z7267 u82 82),(R u65 Z70 65)⟩,⟨Z1287,Z4920,Z1287,Z1287⟩,⟨(R u42 Z2144 42),(R Z5783 u120 120),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3031 63),Z6562,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,(R (R Z4358 u87 87) u120 120),Z7626,Z459⟩,⟨Z1452,(R Z5089 u87 87),Z1452,Z1452⟩,⟨(R Z2291 u106 106),Z6063,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3211,(R Z6702 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),Z4646,(R Z7730 u116 116),(R u79 Z660 79)⟩,⟨(R u42 (R u38 Z1723 38) 42),(R (R Z5500 u87 87) u120 120),(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨(R Z2504 u104 104),(R Z6192 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3395,Z7011,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z788 79),(R Z4814 u72 72),(R Z7847 u116 116),(R u79 Z788 79)⟩,⟨(R u38 Z1933 38),(R Z5640 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,Z7133,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4028 u72 72),(R Z7321 u83 83),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1303,Z4979,Z1303,Z1303⟩,⟨Z2197,Z5833,Z2197,Z2197⟩,⟨Z3086,Z6608,Z3086,Z3086⟩⟩,⟨⟨(R Z508 u106 106),(R Z4428 u96 96),(R Z7650 u92 92),(R Z508 u106 106)⟩,⟨Z1500,Z5128,Z1500,Z1500⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z6896,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,Z4704,Z7758,Z708⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u113 Z2530 113),(R Z6227 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7034 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z4838 u72 72) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2019,(R Z5669 u120 120),Z2019,Z2019⟩,⟨Z2806,(R Z6459 u92 92),Z2806,Z2806⟩,⟨Z3756,Z7161,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7226 u82 82),(R u1 Z18 1)⟩,⟨(R u86 Z1122 86),(R Z4878 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5738 u96 96),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u113 Z2953 113),Z6510,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4098,(R (R Z7389 u83 83) u116 116),(R Z268 u22 22)⟩,⟨Z1349,(R (R Z5009 u96 96) u120 120),Z1349,Z1349⟩,⟨(R u42 Z2246 42),(R Z5870 u120 120),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3128 63),(R Z6663 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,(R Z4502 u120 120),(R (R Z7682 u92 92) u116 116),Z581⟩,⟨(R u86 Z1543 86),Z5167,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u38 Z2368 38),Z6131,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3259 127),Z6970,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4743 u72 72),Z7796,(R u15 Z734 15)⟩,⟨(R u40 Z1829 40),Z5577,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2551 49),(R Z6274 u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,Z7096,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7248 u82 82),Z35⟩,⟨Z1264,(R (R Z4901 u72 72) u120 120),Z1264,Z1264⟩,⟨(R Z2130 u106 106),Z5764,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3004,Z6546,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z424 1),Z4166,(R Z7577 u92 92),(R u1 Z424 1)⟩,⟨Z1400,Z5043,Z1400,Z1400⟩,⟨Z2273,(R Z6034 u82 82),Z2273,Z2273⟩,⟨Z3195,Z6686,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4560,Z7707,(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5439 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6164,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),Z6992,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4767 u72 72),(R Z7834 u116 116),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R (R Z5605 u96 96) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2670 u20 20),Z6320,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3619,Z7119,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3994 u72 72),(R Z7279 u82 82),(R u1 Z104 1)⟩,⟨Z1291,(R Z4960 u87 87),Z1291,Z1291⟩,⟨(R u42 Z2148 42),(R Z5787 u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3049 127),Z6567,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4376,(R Z7633 u92 92),(R u42 Z475 42)⟩,⟨Z1465,Z5102,Z1465,Z1465⟩,⟨Z2300,Z6068,Z2300,Z2300⟩,⟨Z3220,(R Z6708 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z685,Z4678,Z7739,Z685⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5507 u87 87) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2511 49),(R Z6202 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,Z7015,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4820 u72 72),Z7851,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5647 u120 120),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u113 Z2743 113),Z6436,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,Z7140,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4036 u72 72),(R (R Z7338 u83 83) u92 92),(R u1 Z200 1)⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨Z2217,Z5853,Z2217,Z2217⟩,⟨Z3092,Z6616,Z3092,Z3092⟩⟩,⟨⟨Z512,Z4448,(R (R Z7657 u92 92) u116 116),Z512⟩,⟨Z1506,Z5137,Z1506,Z1506⟩,⟨Z2348,Z6094,Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z6904 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z714,(R Z4712 u120 120),Z7762,Z714⟩,⟨Z1798,(R Z5532 u96 96),Z1798,Z1798⟩,⟨(R u113 Z2534 113),(R Z6234 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R (R Z7041 u82 82) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z1037,(R (R Z4849 u72 72) u96 96),Z1037,Z1037⟩,⟨(R Z2027 u104 104),(R Z5699 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6474 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,Z7165,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7232 u82 82) u92 92),(R u65 Z22 65)⟩,⟨Z1145,(R Z4889 u72 72),Z1145,Z1145⟩,⟨(R u40 Z2049 40),(R Z5743 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2961,Z6519,Z2961,Z2961⟩⟩,⟨⟨Z300,(R Z4112 u120 120),(R Z7423 u92 92),Z300⟩,⟨Z1357,Z5015,Z1357,Z1357⟩,⟨Z2252,(R Z5891 u83 83),Z2252,Z2252⟩,⟨(R u127 Z3152 127),Z6668,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u4 4),Z4512,(R (R Z7686 u92 92) u116 116),(R Z589 u4 4)⟩,⟨(R Z1549 u96 96),Z5179,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2390,Z6140,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R Z6976 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4748 u72 72) u120 120),Z7807,(R u79 Z743 79)⟩,⟨Z1846,(R Z5584 u120 120),Z1846,Z1846⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6282 u83 83) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3582,(R Z7104 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7253 u82 82),(R u1 Z43 1)⟩,⟨Z1273,Z4908,Z1273,Z1273⟩,⟨Z2135,Z5775,Z2135,Z2135⟩,⟨Z3013,Z6551,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z440 65),Z4174,Z7584,(R u65 Z440 65)⟩,⟨Z1407,Z5047,Z1407,Z1407⟩,⟨Z2277,(R Z6040 u83 83),Z2277,Z2277⟩,⟨Z3199,(R Z6691 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R Z4580 u120 120),Z7718,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u40 Z2465 40),(R (R Z6172 u82 82) u83 83),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3320,Z6997,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4803 u72 72) u87 87),Z7839,(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5612,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2700,(R Z6403 u92 92),Z2700,Z2700⟩,⟨Z3647,Z7124,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u72 72),(R (R Z7284 u82 82) u116 116),(R u65 Z127 65)⟩,⟨Z1295,(R Z4964 u87 87),Z1295,Z1295⟩,⟨(R u42 Z2152 42),(R Z5825 u120 120),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3057 127),Z6583,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z488,(R Z4410 u120 120),(R Z7641 u92 92),Z488⟩,⟨Z1490,Z5109,Z1490,Z1490⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨Z3224,(R Z6884 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z694,Z4686,Z7744,Z694⟩,⟨Z1765,Z5511,Z1765,Z1765⟩,⟨(R u49 Z2521 49),(R Z6211 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3451,Z7026,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4824 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1941 38),(R Z5653 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2753,Z6444,Z2753,Z2753⟩,⟨Z3719,Z7147,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4044 u72 72),(R Z7353 u83 83),(R u65 Z221 65)⟩,⟨Z1321,Z4989,Z1321,Z1321⟩,⟨Z2224,(R Z5857 u120 120),Z2224,Z2224⟩,⟨Z3096,Z6622,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z539 79),(R Z4460 u120 120),(R (R Z7664 u92 92) u116 116),(R u79 Z539 79)⟩,⟨Z1513,(R Z5144 u96 96),Z1513,Z1513⟩,⟨(R u42 Z2354 42),Z6099,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3247 63),(R Z6909 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,(R Z4722 u120 120),(R Z7767 u116 116),Z718⟩,⟨Z1810,(R Z5540 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2538 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z7047 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z4855 u72 72) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5711 u96 96),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u40 Z2871 40),(R (R Z6482 u92 92) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3767,(R Z7170 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R (R Z7236 u82 82) u92 92),(R u65 Z26 65)⟩,⟨Z1235,(R Z4893 u72 72),Z1235,Z1235⟩,⟨(R u42 Z2086 42),(R (R Z5747 u96 96) u120 120),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2978,Z6527,Z2978,Z2978⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4120,Z7448,(R (R Z349 u72 72) u87 87)⟩,⟨Z1383,Z5019,Z1383,Z1383⟩,⟨(R u42 Z2256 42),Z5923,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3163 127),Z6674,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z595,(R Z4532 u96 96),Z7691,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5184 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6152,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z6980 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4754 u72 72),Z7811,(R u79 Z747 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5595 u120 120),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2609 49),(R Z6290 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3593,(R Z7108 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R Z7259 u82 82),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1282,Z4915,Z1282,Z1282⟩,⟨(R u42 Z2140 42),Z5779,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3017 u106 106),Z6556,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,Z7596,(R u65 Z449 65)⟩,⟨(R Z1416 u20 20),(R Z5051 u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2287,(R Z6054 u92 92),Z2287,Z2287⟩,⟨Z3203,Z6696,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4628,Z7723,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5470 u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2496,(R (R Z6186 u82 82) u92 92),Z2496,Z2496⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7843 u116 116),(R u15 Z766 15)⟩,⟨(R u38 Z1929 38),Z5626,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2718 49),Z6408,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3665,Z7128,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4010 u72 72),(R Z7289 u82 82),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1299,Z4973,Z1299,Z1299⟩,⟨(R u42 Z2156 42),(R Z5829 u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3068,(R Z6592 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z499,Z4420,(R Z7646 u92 92),Z499⟩,⟨Z1495,Z5115,Z1495,Z1495⟩,⟨Z2329,Z6083,Z2329,Z2329⟩,⟨Z3228,Z6890,Z3228,Z3228⟩⟩,⟨⟨Z702,Z4694,Z7754,Z702⟩,⟨Z1773,Z5519,Z1773,Z1773⟩,⟨(R u113 Z2526 113),(R Z6219 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z7030,Z3458,Z3458⟩⟩,⟨⟨(R Z888 u20 20),(R Z4830 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R (R Z5660 u96 96) u120 120),Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R Z6452 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3735,Z7151,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4072,(R (R Z7359 u83 83) u116 116),(R u65 Z232 65)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4997,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨(R Z3118 u116 116),Z6628,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R Z7674 u92 92),(R u79 Z550 79)⟩,⟨(R Z1522 u22 22),Z5149,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u42 (R u38 Z2359 38) 42),(R Z6106 u83 83),(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u127 Z3251 127),(R Z6916 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,Z4732,Z7782,Z722⟩,⟨Z1817,Z5547,Z1817,Z1817⟩,⟨(R u49 Z2543 49),(R Z6255 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z7051 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z1075 u87 87),(R Z4860 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u40 Z2037 40),(R Z5715 u96 96),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2921 49),(R Z6488 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3794,(R (R Z7215 u82 82) u92 92),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33226 ok33226)
