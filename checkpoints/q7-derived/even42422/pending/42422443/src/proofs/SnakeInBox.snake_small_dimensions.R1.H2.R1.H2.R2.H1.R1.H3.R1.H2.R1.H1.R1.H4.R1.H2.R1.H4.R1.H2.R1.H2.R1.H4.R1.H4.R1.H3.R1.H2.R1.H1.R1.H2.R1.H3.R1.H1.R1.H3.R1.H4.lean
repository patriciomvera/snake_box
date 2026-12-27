import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s15368 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 113262583201856) (lf 155653) (lf 155653)) (lf 7315365933) (lf 1008927827197329564) (lf 1117009268907638868)) (node (node (lf 80999653353768227677749252) (lf 8560036924712169029644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12282380438) (lf 9150666052579048063144) (lf 9150593946049359642640)) (node (node (lf 12282159239) (lf 8707628904894762926116) (lf 12282159239) (lf 12282159239)) (lf 963883583311200390) (lf 16980353213) (lf 9298122867041077215256)) (node (node (lf 10805780625) (lf 1062960569982206008) (lf 10805780625) (lf 10805780625)) (lf 8929206034056095482002) (lf 3309941) (lf 954858784151683116))) (node (node (node (lf 4630618117) (lf 16107044940) (lf 4630618117) (lf 4630618117)) (lf 7583686701) (lf 1990887) (lf 8855139796094808195088)) (node (node (lf 13892706443) (lf 1098955282677432332) (lf 13892706443) (lf 13892706443)) (lf 102816351084699) (lf 1135039063399416036) (lf 6862945483724127797272)) (node (node (lf 14698111123) (lf 8117450188125295378468) (lf 14698111123) (lf 14698111123)) (lf 59928551710789) (lf 3244301) (lf 136349911810076)) (node (node (lf 1026913085091496068) (lf 7748542345840383574084) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 121510330785941) (lf 13087473688) (lf 13825065004))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (lf 7583834129) (lf 7852564549) (lf 1116971880478507024)) (node (node (lf 12013707411) (lf 7748542315054057996300) (lf 12013707411) (lf 12013707411)) (lf 68723570745373) (lf 16443662547) (lf 6862972505321892069400)) (node (node (lf 121506840682645) (lf 7305757421183091310630) (lf 121506840682645) (lf 121506840682645)) (lf 44535523139655) (lf 3424567) (lf 1008898681950535720)) (node (node (lf 7046766631) (lf 8707854109065387671632) (lf 7046766631) (lf 7046766631)) (lf 6510272537) (lf 102265520603180) (lf 1117024657037197356))) (node (node (node (lf 1138699) (lf 9298276029010826690656) (lf 1138699) (lf 1138699)) (lf 12684927125) (lf 15638257863) (lf 7896071233846752313360)) (node (node (lf 14295408787) (lf 8117450179329202356244) (lf 14295408787) (lf 14295408787)) (lf 565315) (lf 8121131113) (lf 10201169944)) (node (node (lf 1269911) (lf 8117504234619358806058) (lf 1269911) (lf 1269911)) (lf 132505178595473) (lf 3277139) (lf 9150449844055423057960)) (node (lf 1053944579064422562) (lf 68725987057755) (lf 1135012670153392192) (lf 9298239972726016966702)))) (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 59926403915789) (lf 1843297) (lf 1135039058432458864)) (node (node (lf 702640716170477700) (lf 7231889365801174908940) (lf 702640716170477700) (lf 702640716170477700)) (lf 35737953558553) (lf 1117024664621449384) (lf 702645107706527768)) (node (node (lf 1253401) (lf 1062939679261130788) (lf 1253401) (lf 1253401)) (lf 129207314800843) (lf 2072817) (lf 9298275989428408090648)) (node (node (lf 303139) (lf 1062970465587003448) (lf 303139) (lf 303139)) (lf 7852433491) (lf 3219847) (lf 864791188308672556))) (node (node (node (lf 1155205) (lf 117661971955796) (lf 1155205) (lf 1155205)) (lf 4362461201) (lf 1925315) (lf 7084306408210998558736)) (node (node (lf 5435957261) (lf 8560136003903971360780) (lf 5435957261) (lf 5435957261)) (lf 103366643761306) (lf 138554573168868) (lf 9150341748868272947224)) (node (node (lf 8043618171440365453450) (lf 8707773020082839044132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 59928551710733) (lf 3391773) (lf 1134992876326453276)) (node (node (lf 100617059377319) (lf 8707800059272789360708) (lf 100617059377319) (lf 100617059377319)) (lf 1098995421161226388) (lf 1008913529116033048) (lf 16107044908))) (node (node (node (lf 11342585991) (lf 1135026961187029068) (lf 11342585991) (lf 11342585991)) (lf 12282388627) (lf 15638241477) (lf 95667175669776)) (node (node (lf 12013756563) (lf 8707800028486463782924) (lf 12013756563) (lf 12013756563)) (lf 16980091067) (lf 13724936103172250681444) (lf 9297942723055982067736)) (node (node (lf 121508719730837) (lf 8707709970787567370278) (lf 121508719730837) (lf 121508719730837)) (lf 113813011087502) (lf 3350935) (lf 95668786282536)) (node (lf 7046897705) (lf 8120868889) (lf 123156241842220) (lf 105564793733166))) (node (node (node (lf 9597722763) (lf 6272631652368769122316) (lf 9597722763) (lf 9597722763)) (lf 103366039732372) (lf 66528037642281) (lf 9298023783451228373008)) (node (node (lf 10268876933) (lf 8117513229723985657876) (lf 10268876933) (lf 10268876933)) (lf 1614019) (lf 16712114409) (lf 131951596797976)) (node (node (lf 2214830105) (lf 909830483788398648) (lf 2214830105) (lf 2214830105)) (lf 1080987069898670224) (lf 3440993) (lf 131952670539816)) (node (lf 3020251173) (lf 68725987057741) (lf 14362894422) (lf 12214435894)))) (node (node (node (node (lf 1335431) (lf 1080969471202000960) (lf 1335431) (lf 1335431)) (lf 96218744414351) (lf 843877) (lf 83572547584016)) (node (node (lf 85771370446980) (lf 9002776796880513089548) (lf 85771370446980) (lf 85771370446980)) (lf 66524279136281) (lf 15772246187) (lf 702645109854011416)) (node (node (lf 87971199107220) (lf 7453331372673524531236) (lf 87971199107220) (lf 87971199107220)) (lf 981897982089117834) (lf 2040033) (lf 10469343260)) (node (node (lf 1400995) (lf 8707773033276978577468) (lf 1400995) (lf 1400995)) (lf 64327135158293) (lf 3539325) (lf 1116994970222805036))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (lf 3020234769) (lf 1597603) (lf 8264898028930557345808)) (node (node (lf 10805715085) (lf 7453367388276404027404) (lf 10805715085) (lf 10805715085)) (lf 35738222026781) (lf 7584161873) (lf 837753097467297816)) (node (node (lf 85837127663781805736280076) (lf 8707854084876131860516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 59929625501773) (lf 3195173) (lf 9150666010240467468316)) (node (node (lf 127005875364007) (lf 8707908145663846449220) (lf 127005875364007) (lf 127005875364007)) (lf 118211661586583) (lf 963877533110681628) (lf 131948912148524))) (node (node (node (lf 11342651525) (lf 1117024657037197388) (lf 11342651525) (lf 11342651525)) (lf 133603213598867) (lf 15906676901) (lf 7084369458605781860368)) (node (node (lf 1220629) (lf 9003056020057410568204) (lf 1220629) (lf 1220629)) (lf 1135012671898730652) (lf 16980582645) (lf 9150404799263056248856)) (node (node (lf 8117414157133615939732) (lf 1062942977796014122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535523155985) (lf 3178821) (lf 7084369471799921393704)) (node (lf 127554691580068) (lf 121510733439179) (lf 11678277678) (lf 9298023799943902789678))) (node (node (node (lf 11476787339) (lf 7305649320498383061004) (lf 11476787339) (lf 11476787339)) (lf 1098981675118133396) (lf 13282196226605860044840) (lf 123154966773776)) (node (node (lf 7822122132367603810436) (lf 747687701855387684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1613893) (lf 8255135803) (lf 954846689524023320)) (node (node (lf 6509830169) (lf 1044938474622779448) (lf 6509830169) (lf 6509830169)) (lf 120410953392339) (lf 3539297) (lf 8855392010868080934952)) (node (lf 24741897609229) (lf 123709890978005) (lf 16107462768) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 13825065036) (lf 1335443) (lf 1335443)) (lf 11745411214) (lf 1990885) (lf 9150269686876188377104)) (node (node (lf 9731956871) (lf 936825693676175372) (lf 9731956871) (lf 9731956871)) (lf 66524279021593) (lf 68727060930605) (lf 9297861658262689251352)) (node (node (lf 10537361547) (lf 8560136017098110894116) (lf 10537361547) (lf 10537361547)) (lf 51132727140427) (lf 1843393) (lf 102265050841116)) (node (node (lf 10773348921001831055364) (lf 9003074060844199149628) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 7852433429) (lf 1134996725959720976) (lf 1008911876090232876))) (node (node (node (lf 1171591) (lf 131956428636256) (lf 1171591) (lf 1171591)) (lf 7583670289) (lf 7047258181) (lf 864770297587662864)) (node (node (lf 1204243) (lf 8707745985290935238668) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 16175145169) (lf 1008889885857513496)) (node (node (lf 121506572230797) (lf 6936741474914936373286) (lf 121506572230797) (lf 121506572230797)) (lf 51132458639373) (lf 3162407) (lf 11274649640)) (node (node (lf 8486322024707295297670) (lf 8707809069770579001418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510272597) (lf 819747502097350696) (lf 1117012562409111596))) (node (node (node (lf 92368641507460) (lf 8855446079352376918102) (lf 92368641507460) (lf 92368641507460)) (lf 16443220147) (lf 9003074085041038983332) (lf 8855274904083629555728)) (node (node (lf 10182981046451145187332) (lf 8707628896098669903892) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1581121) (lf 16443547861) (lf 9150422813661565763608)) (node (node (lf 221199) (lf 7674692304856976687146) (lf 221199) (lf 221199)) (lf 53331750395921) (lf 3342661) (lf 7600923341861002149928)) (node (lf 129205167055019) (lf 120960977551514) (lf 1080966176089964602) (lf 131953073193006))) (node (node (node (lf 1155085) (lf 8707601870102859120652) (lf 1155085) (lf 1155085)) (lf 93696104730989123407757334) (lf 132506789388457) (lf 8855364976076177129488)) (node (node (lf 12282175639) (lf 8560036937906308562980) (lf 12282175639) (lf 12282175639)) (lf 116561454579844) (lf 16980549869) (lf 1134990677303197720)) (node (node (lf 10805813401) (lf 990899676335603768) (lf 10805813401) (lf 10805813401)) (lf 133605092909203) (lf 3342697) (lf 9150593959243499175976)) (node (lf 4094009381) (lf 139103053766813) (lf 16912769148) (lf 136351925076026))))) (node (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 1135030266232520860) (lf 1008923977362178134)) (node (node (lf 81000834017446539126980612) (lf 6567806579146423091212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12282282134) (lf 1080992019110461608) (lf 9150666003643397701648)) (node (node (lf 14429642887) (lf 846766893926121508) (lf 14429642887) (lf 14429642887)) (lf 1035941177349128326) (lf 139104664527069) (lf 8855446045267516456984)) (node (node (lf 12953329817) (lf 1044949469739221048) (lf 12953329817) (lf 12953329817)) (lf 1744981) (lf 3252619) (lf 1008901980485435436))) (node (node (node (lf 2483200005) (lf 16643981388) (lf 2483200005) (lf 2483200005)) (lf 4362461225) (lf 1892547) (lf 9297861653864642740240)) (node (node (lf 11745222791) (lf 7231970430594467725324) (lf 11745222791) (lf 11745222791)) (lf 846779546229620890) (lf 131957302051044) (lf 7084306412609045069848)) (node (node (lf 12550627467) (lf 8560172045895129923620) (lf 12550627467) (lf 12550627467)) (lf 42336231399437) (lf 3457297) (lf 138548935098396)) (node (node (lf 1368103) (lf 8117477227315245695044) (lf 1368103) (lf 1368103)) (lf 134705007206597) (lf 954870333587488792) (lf 14227767340))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 11216124835161132302352) (lf 7852564517) (lf 6715398548333900709904)) (node (node (lf 14161191059) (lf 8117477196528920117260) (lf 14161191059) (lf 14161191059)) (lf 12953559227) (lf 16443662515) (lf 95667712540696)) (node (node (lf 103914654638221) (lf 7453331373773036159014) (lf 103914654638221) (lf 103914654638221)) (lf 114912858300615) (lf 3359035) (lf 1080956277062205480)) (node (node (lf 3825541157) (lf 8707908158857985982556) (lf 3825541157) (lf 3825541157)) (lf 8120885273) (lf 105564055535660) (lf 1135043453861691436))) (node (node (node (lf 2885787659) (lf 6051198665889813790732) (lf 2885787659) (lf 2885787659)) (lf 16443220133) (lf 15638257831) (lf 8265006115321614434320)) (node (node (lf 86321931657349) (lf 8707745989688981749780) (lf 86321931657349) (lf 86321931657349)) (lf 581699) (lf 66528306077753) (lf 116558433779736)) (node (node (lf 1269903) (lf 8707800044979138199594) (lf 1269903) (lf 1269903)) (lf 131956429430990) (lf 3318163) (lf 9298023796645367906344)) (node (lf 1053937981793255562) (lf 53332555816989) (lf 1597516) (lf 105565330604086)))) (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (lf 59927477723149) (lf 12986944728738600452128) (lf 6420151563962208682000)) (node (node (lf 702640716170477700) (lf 7674611223571009454092) (lf 702640716170477700) (lf 702640716170477700)) (lf 66524816023607) (lf 7181262891) (lf 6420169582758764707864)) (node (node (lf 3825410069) (lf 1098968476816965668) (lf 3825410069) (lf 3825410069)) (lf 120410416439435) (lf 2072801) (lf 7084306414808068325404)) (node (node (lf 319523) (lf 1062977062656868408) (lf 319523) (lf 319523)) (lf 5704933397) (lf 3375485) (lf 12214255660))) (node (node (node (lf 1220741) (lf 123159530176596) (lf 1220741) (lf 1220741)) (lf 7583834159) (lf 1925283) (lf 92368640737296)) (node (node (lf 10035389081661512728588) (lf 8707709956493916209164) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 102816283967642) (lf 1974385) (lf 9297915701458217795608)) (node (node (lf 1286173) (lf 8117504231320823922724) (lf 1286173) (lf 1286173)) (lf 51132727140421) (lf 3490077) (lf 9298113862040845713436)) (node (node (lf 96218610196615) (lf 8707809066472044118084) (lf 96218610196615) (lf 96218610196615)) (lf 1098999269653250196) (lf 1116999920173121560) (lf 16643981356))) (node (node (node (lf 11342651527) (lf 1080987063388209228) (lf 11342651527) (lf 11342651527)) (lf 12550824083) (lf 15638241445) (lf 8855220860888101011472)) (node (node (lf 14161240211) (lf 8707809035685718540300) (lf 14161240211) (lf 14161240211)) (lf 12953559197) (lf 13724936103172250566740) (lf 7084369463003828371480)) (node (node (lf 121508719730829) (lf 8560172046994641551398) (lf 121508719730829) (lf 121508719730829)) (lf 1712209) (lf 3375425) (lf 7600842277067709333544)) (node (lf 11342766245) (lf 8120967193) (lf 131952334995500) (lf 8265006131814288850990))) (node (node (node (lf 10403029131) (lf 738667308461096972) (lf 10403029131) (lf 10403029131)) (lf 134153036513444) (lf 13282196226605860044900) (lf 9664299024)) (node (node (lf 117108257235077) (lf 8707809040083765051412) (lf 117108257235077) (lf 117108257235077)) (lf 1630403) (lf 16712106216) (lf 136349643374616)) (node (node (lf 4362346525) (lf 936852081955274808) (lf 4362346525) (lf 4362346525)) (lf 131956429430928) (lf 3473761) (lf 136350717116456)) (node (lf 4094009387) (lf 53332555702301) (lf 14631329882) (lf 113261912113206)))) (node (node (node (node (lf 1597575) (lf 8855401031261475225664) (lf 1597575) (lf 1597575)) (lf 96218677297294) (lf 876647) (lf 7895891089861657165840)) (node (node (lf 85771571798148) (lf 846753699786588172) (lf 85771571798148) (lf 85771571798148)) (lf 35737953443865) (lf 129758144315562) (lf 7895909108658213191704)) (node (node (lf 3959660571) (lf 7674692301558441803812) (lf 3959660571) (lf 3959660571)) (lf 1053955576127045770) (lf 2040001) (lf 1116978477548273692)) (node (node (lf 1466531) (lf 8707800054874742849596) (lf 1466531) (lf 1466531)) (lf 6241820741) (lf 3383707) (lf 12885426220))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (lf 7583670313) (lf 8929278100447367282850) (lf 8855193839290336739344)) (node (node (lf 14026940557) (lf 7674728317161321299980) (lf 14026940557) (lf 14026940557)) (lf 68723839311931) (lf 16175177961) (lf 864774695634173976)) (node (node (lf 86322065875085) (lf 8707908128071660404772) (lf 86322065875085) (lf 86322065875085)) (lf 51132727140365) (lf 3227941) (lf 783718697226567720)) (node (node (lf 6715398561535624495238) (lf 8707773038774536716358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14430126278) (lf 1008895937198424092) (lf 136347495530540))) (node (node (node (lf 11342651537) (lf 1135039055815114828) (lf 11342651537) (lf 11342651537)) (lf 8929061901273685835922) (lf 16443547845) (lf 8855256889685120040976)) (node (node (lf 46731190542357) (lf 9003074034455920082956) (lf 46731190542357) (lf 46731190542357)) (lf 532543) (lf 16712114405) (lf 102264782405656)) (node (node (lf 8117414155484147122316) (lf 7231970447087142141994) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 62128917192783) (lf 3195205) (lf 9150404808059149271080)) (node (lf 1400875) (lf 120410684874907) (lf 864793393975787578) (lf 11677564974))) (node (node (node (lf 11476885643) (lf 7453223273088327909388) (lf 11476885643) (lf 11476885643)) (lf 134153036398740) (lf 13282196226605860028456) (lf 131951059927056)) (node (node (lf 3691192343) (lf 6936723459416915230756) (lf 3691192343) (lf 3691192343)) (lf 11953940561512599404548) (lf 2072701) (lf 1008889885857775640)) (node (node (lf 4362346513) (lf 1062952873400696888) (lf 4362346513) (lf 4362346513)) (lf 118211795902611) (lf 3178857) (lf 8855401018067335692328)) (node (lf 59926403964965) (lf 139103322218715) (lf 16107724912) (lf 9150666024534118629430)))) (node (node (node (node (lf 1597587) (lf 14227767372) (lf 1597587) (lf 1597587)) (lf 3154485289) (lf 1876163) (lf 6420169578360718196752)) (node (node (lf 11745239183) (lf 990868890009927692) (lf 11745239183) (lf 11745239183)) (lf 94905178124558541550600218) (lf 62129722466349) (lf 756688303235072024)) (node (node (lf 12550643867) (lf 8707709969688055742500) (lf 12550643867) (lf 12550643867)) (lf 59928820162635) (lf 1135043461647171776) (lf 105563585773596)) (node (node (lf 10773348923200854310916) (lf 7453376426261984362564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 64327135043605) (lf 734172511369134104) (lf 1080969471201902636))) (node (node (node (lf 1237127) (lf 136354475212896) (lf 1237127) (lf 1237127)) (lf 4362412049) (lf 7047258149) (lf 9664036880)) (node (node (lf 5570453523) (lf 7453376395475658784780) (lf 5570453523) (lf 5570453523)) (lf 35738221912093) (lf 132506990739664) (lf 1080947480969183256)) (node (node (lf 121508719730843) (lf 936839987327336486) (lf 121508719730843) (lf 121508719730843)) (lf 59928551661581) (lf 3309863) (lf 92364077367336)) (node (node (lf 1384489) (lf 9002956974950468698186) (lf 1384489) (lf 1384489)) (lf 8120885333) (lf 864783498371137576) (lf 1080987063388209196))) (node (node (node (lf 92369178378372) (lf 9150666042126304673878) (lf 92369178378372) (lf 92369178378372)) (lf 12013838485) (lf 7047274567) (lf 105562780467216)) (node (node (lf 86321931657363) (lf 1044916484390191124) (lf 86321931657363) (lf 86321931657363)) (lf 4362575929) (lf 9298276040563618513108) (lf 105563317338136)) (node (node (lf 1319067) (lf 8117414162626811232298) (lf 1319067) (lf 1319067)) (lf 62128917192721) (lf 3293511) (lf 7896071247040891846696)) (node (lf 129204361715851) (lf 120410617757850) (lf 12886237248) (lf 136351119769646))) (node (node (node (lf 42333143965709) (lf 9002749775282748817420) (lf 42333143965709) (lf 42333143965709)) (lf 100617327796375) (lf 136904835899561) (lf 8265105194513416765456)) (node (node (lf 14429659287) (lf 765702100364902436) (lf 14429659287) (lf 14429659287)) (lf 125357547602052) (lf 16980549821) (lf 8265069170114444247064)) (node (node (lf 10805813393) (lf 1062957271447273528) (lf 10805813393) (lf 10805813393)) (lf 133605361344659) (lf 3285391) (lf 864786790262095916)) (node (lf 3020201997) (lf 139103322218709) (lf 16913031292) (lf 1116994970222952506))))) (node (node (node (node (node (lf 1138821) (lf 117660629778496) (lf 1138821) (lf 1138821)) (lf 33538124849165) (lf 1135030266232471708) (lf 1117010368419266646)) (node (node (lf 86321394720907) (lf 765688906225369100) (lf 86321394720907) (lf 86321394720907)) (lf 100617260679318) (lf 1117020816129425576) (lf 9298239956233342550032)) (node (node (lf 14429905047) (lf 936838887815708708) (lf 14429905047) (lf 14429905047)) (lf 1035945575395639430) (lf 1139544861982818492) (lf 9150666008041444212760)) (node (node (lf 12953329809) (lf 1062963868517138488) (lf 12953329809) (lf 12953329809)) (lf 6241820755) (lf 3449251) (lf 1080959575597105196))) (node (node (node (lf 4630683653) (lf 123159127523406) (lf 4630683653) (lf 4630683653)) (lf 3154452497) (lf 1892515) (lf 756683905188560912)) (node (node (lf 13892968591) (lf 7305757406889440149516) (lf 13892968591) (lf 13892968591)) (lf 103366643826858) (lf 138554573168874) (lf 92369177608216)) (node (node (lf 14698111115) (lf 8707745998485074772004) (lf 14698111115) (lf 14698111115)) (lf 59929625469003) (lf 3277077) (lf 981870486714155036)) (node (node (lf 88859811120685952419553314) (lf 8707773037675025088580) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1098999269653364932) (lf 963859940656201752) (lf 14362001452))) (node (node (node (lf 13356032135) (lf 1008926169741606988) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 6778560549) (lf 6862972500923845558288)) (node (node (lf 12013723795) (lf 8707773006888699510796) (lf 12013723795) (lf 12013723795)) (lf 106115557187741) (lf 16309182643) (lf 8264925054926368129048)) (node (node (lf 103914386137229) (lf 7674692302657953431590) (lf 103914386137229) (lf 103914386137229)) (lf 114363102478478) (lf 3506491) (lf 1116985074618040360)) (node (lf 7046766629) (lf 8120967253) (lf 1335340) (lf 8855256906177794457646))) (node (node (node (lf 5033271307) (lf 8707529812508821061644) (lf 5033271307) (lf 5033271307)) (lf 16443220117) (lf 15503777959) (lf 8855301925681393827856)) (node (node (lf 10537345173) (lf 9002893894868871446548) (lf 10537345173) (lf 10537345173)) (lf 614467) (lf 8121131065) (lf 117657945423896)) (node (node (lf 1237135) (lf 846774590507515954) (lf 1237135) (lf 1237135)) (lf 123159329751184) (lf 3375457) (lf 116559507521576)) (node (lf 1053944578863022218) (lf 68725718605853) (lf 14228676692) (lf 8855301946572114755638)))) (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 15101305041) (lf 6715299469142098378768)) (node (node (lf 79174300680324) (lf 8560054939110678544396) (lf 79174300680324) (lf 79174300680324)) (lf 31339772715033) (lf 15906726091) (lf 6862891440528599253016)) (node (node (lf 10268893333) (lf 7231970443788607258660) (lf 10268893333) (lf 10268893333)) (lf 129206509461643) (lf 2072769) (lf 9150341751067296202780)) (node (node (lf 1351843) (lf 8707746011679214305340) (lf 1351843) (lf 1351843)) (lf 64327135158341) (lf 3391869) (lf 1116992771199516716))) (node (node (node (lf 1351813) (lf 131955623329876) (lf 1351813) (lf 1351813)) (lf 7583686673) (lf 1990851) (lf 7600815242275805528080)) (node (node (lf 9731956877) (lf 9002857861673805905932) (lf 9731956877) (lf 9731956877)) (lf 1548349) (lf 7584194665) (lf 783709901133545496)) (node (node (lf 33537050976269) (lf 8560226089090658467876) (lf 33537050976269) (lf 33537050976269)) (lf 59928820162629) (lf 3522845) (lf 9298140883638609985564)) (node (node (lf 127005338443943) (lf 9002956971651933814852) (lf 127005338443943) (lf 127005338443943)) (lf 1761367) (lf 864780749122306076) (lf 16912449580))) (node (node (node (lf 10268844165) (lf 1117015860944044108) (lf 10268844165) (lf 10268844165)) (lf 16308986035) (lf 16443613413) (lf 9150368766067990708240)) (node (node (lf 14161436819) (lf 8707854071681992327180) (lf 14161436819) (lf 14161436819)) (lf 16980123837) (lf 16712114419) (lf 100065759117336)) (node (node (lf 6936696433977169445004) (lf 8560226090190170095654) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 53331750412365) (lf 3506497) (lf 8264925063722461151272)) (node (lf 15637749927) (lf 1794139) (lf 136350381572140) (lf 8855301942174068244526))) (node (node (node (lf 11476770955) (lf 6936714439023520940044) (lf 11476770955) (lf 11476770955)) (lf 134153036513428) (lf 13282160193960349040680) (lf 113259361976336)) (node (node (lf 14295441557) (lf 9002956945263654748180) (lf 14295441557) (lf 14295441557)) (lf 1663171) (lf 8389615707) (lf 138548666662936)) (node (node (lf 6509830173) (lf 945859281344233528) (lf 6509830173) (lf 6509830173)) (lf 50033618231379) (lf 3490145) (lf 1080956277062467624)) (node (lf 3020251149) (lf 68725987057693) (lf 15033720928) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 8855446067257749012544) (lf 1204363) (lf 1204363)) (lf 11745444006) (lf 1892581) (lf 8264825971336519286800)) (node (node (lf 1171471) (lf 882782497342423052) (lf 1171471) (lf 1171471)) (lf 66524816023593) (lf 1941613) (lf 8855139800492854706200)) (node (node (lf 6107144219) (lf 7748479277853414228004) (lf 6107144219) (lf 6107144219)) (lf 1053962173196812426) (lf 1974497) (lf 7084333436405832597532)) (node (node (lf 10773096719422698307588) (lf 8707809062073997606972) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7852433477) (lf 89619861700624) (lf 105558217064492))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (lf 4362444817) (lf 7315726437) (lf 9150341744470226436112)) (node (node (lf 14027071633) (lf 7748515293456293724172) (lf 14027071633) (lf 14027071633)) (lf 33539064438813) (lf 132507057856721) (lf 10200907800)) (node (node (lf 121506572230805) (lf 9003056033251550101540) (lf 121506572230805) (lf 121506572230805)) (lf 59928820162573) (lf 3260709) (lf 819747494782402600)) (node (node (lf 8486285992611741450374) (lf 8117504252211544850506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430126230) (lf 1116982328255512604) (lf 1080980466318344236))) (node (node (node (lf 756688309946728580) (lf 1135043453861691468) (lf 756688309946728580) (lf 756688309946728580)) (lf 12685041829) (lf 16443547813) (lf 9150404794865009737744)) (node (node (lf 10182981046451145187346) (lf 6272631656766815633428) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 516155) (lf 16712114389) (lf 837753098675372056)) (node (node (lf 8117414157133615890572) (lf 7305757423382114566186) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 53331750412305) (lf 3260741) (lf 105564391079976)) (node (lf 32438747504683) (lf 120960977617098) (lf 13087752250) (lf 116559910174766))) (node (node (node (lf 13624500363) (lf 7674584201973245181964) (lf 13624500363) (lf 13624500363)) (lf 1499191) (lf 132506789404841) (lf 136349106503696)) (node (node (lf 10268893331) (lf 7231871364596804927524) (lf 10268893331) (lf 10268893331)) (lf 11953940565910645915652) (lf 14020088513050675216444) (lf 1080947480969445400)) (node (node (lf 6509830161) (lf 909834881834975288) (lf 6509830161) (lf 6509830161)) (lf 120410819158163) (lf 3211625) (lf 9150548923247225389096)) (node (lf 59927477723179) (lf 123709890977949) (lf 16644333688) (lf 105565599039546)))) (node (node (node (node (lf 7158066364012550996100) (lf 14362001484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4362461229) (lf 1876131) (lf 7084252365015470014480)) (node (node (lf 13892722831) (lf 1044912086343680012) (lf 13892722831) (lf 13892722831)) (lf 103916399648939) (lf 68726792233005) (lf 6420223625954293252120)) (node (node (lf 14698127515) (lf 9002857874867945439268) (lf 14698127515) (lf 14698127515)) (lf 44535388921869) (lf 3219847) (lf 123155772080156)) (node (node (lf 11342749829) (lf 8707755023276515573828) (lf 11342749829) (lf 11342749829)) (lf 121510330785989) (lf 756694357796782104) (lf 1116998268757737516))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 7583834153) (lf 7315693637) (lf 1008885487811002384)) (node (node (lf 10134659219) (lf 8707754992490189996044) (lf 10134659219) (lf 10134659219)) (lf 68723839311917) (lf 7852679219) (lf 1116976278525018136)) (node (node (lf 88521223348365) (lf 1044926379994841126) (lf 88521223348365) (lf 88521223348365)) (lf 59929625468941) (lf 3326257) (lf 954855485616783400)) (node (node (lf 2751782949) (lf 8560280153176907939914) (lf 2751782949) (lf 2751782949)) (lf 5839167513) (lf 11275624488) (lf 1117015860944044076))) (node (node (node (lf 92369178460294) (lf 9150666047623862812768) (lf 92369178460294) (lf 92369178460294)) (lf 16443138213) (lf 7047274535) (lf 864770298393133072)) (node (node (lf 10268876947) (lf 8707709960891962720276) (lf 10268876947) (lf 10268876947)) (lf 11806208975238779568160) (lf 8121147447) (lf 8855301930079440338968)) (node (node (lf 1319063) (lf 8560136020396645777450) (lf 1319063) (lf 1319063)) (lf 12396716465226540220432) (lf 3162443) (lf 8265006128515753967656)) (node (lf 129205167022219) (lf 1810525) (lf 13087801408) (lf 8855446057362144362542))) (node (node (node (lf 42334217707533) (lf 6272640659568023879692) (lf 42334217707533) (lf 42334217707533)) (lf 100617260679318) (lf 136905372803241) (lf 9150548910053085855760)) (node (node (lf 12282159251) (lf 6936741473815424745508) (lf 12282159251) (lf 12282159251)) (lf 1026937276495052932) (lf 16980484317) (lf 8855364980474223640600)) (node (node (lf 12953329821) (lf 936857579513495608) (lf 12953329821) (lf 12953329821)) (lf 8929188018558074372242) (lf 3482023) (lf 11677319212)) (node (lf 7315234853) (lf 123709890928797) (lf 963886881576763476) (lf 9150593969139103825978))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 59927477723173) (lf 794719) (lf 1135024766928781398)) (node (node (lf 86321394720901) (lf 6936741460621285212172) (lf 86321394720901) (lf 86321394720901)) (lf 35737953558569) (lf 1117024664621465768) (lf 6198808653873847435288)) (node (node (lf 7896026202252887867526) (lf 1044925280483213348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 99740291179273090748661770) (lf 2072825) (lf 9298239960631389061144)) (node (node (lf 15100813457) (lf 1098992666072973368) (lf 15100813457) (lf 15100813457)) (lf 5704933445) (lf 3187075) (lf 1116988373152940076))) (node (node (node (lf 4630814725) (lf 131955220676686) (lf 4630814725) (lf 4630814725)) (lf 7583686697) (lf 1990891) (lf 6420223621556246741008)) (node (node (lf 1187857) (lf 7453331359479384997900) (lf 1187857) (lf 1187857)) (lf 103366643826842) (lf 138554371817700) (lf 8855193843688383250456)) (node (node (lf 14698373275) (lf 8117477209723059650596) (lf 14698373275) (lf 14698373275)) (lf 51132458688525) (lf 3326229) (lf 1116978477548535836)) (node (node (lf 88859811084653856798556166) (lf 8117504248913009967172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 990909030104334484) (lf 963877532842246168) (lf 15033172012))) (node (node (node (lf 10268844167) (lf 1080983764853276748) (lf 10268844167) (lf 10268844167)) (lf 12550856883) (lf 15906709733) (lf 7084333429808762830864)) (node (node (lf 14161207443) (lf 8117504218126684389388) (lf 14161207443) (lf 14161207443)) (lf 12685107357) (lf 134156727763122) (lf 8855220865286147522584)) (node (node (lf 121506572181645) (lf 8560136018197622521894) (lf 121506572181645) (lf 121506572181645)) (lf 114363102445710) (lf 3522875) (lf 7084333443002902364200)) (node (lf 57728185999397) (lf 6510256153) (lf 1597484) (lf 7084387489496965791790))) (node (node (node (lf 5033517067) (lf 6125057699778824273932) (lf 5033517067) (lf 5033517067)) (lf 16443023509) (lf 127558852591782) (lf 9150449830861283524624)) (node (node (lf 117108525703317) (lf 8707773011286746021908) (lf 117108525703317) (lf 117108525703317)) (lf 680003) (lf 8121032761) (lf 123155503644696)) (node (node (lf 87971266216078) (lf 882808885621522488) (lf 87971266216078) (lf 87971266216078)) (lf 131955422773392) (lf 3408225) (lf 123156577386536)) (node (lf 8633913991695749628042) (lf 53332555767885) (lf 14362632278) (lf 9150449851752004452406)))) (node (node (node (node (lf 1204359) (lf 927847081589702720) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 123709823778976) (lf 7084234350616960499728)) (node (node (lf 85771571798154) (lf 8707628891700623392780) (lf 85771571798154) (lf 85771571798154)) (lf 66524279136297) (lf 15906726059) (lf 85772107743256)) (node (node (lf 10805780629) (lf 7305757420083579682852) (lf 10805780629) (lf 10805780629)) (lf 1053962173398212802) (lf 2040049) (lf 9297915703657241051164)) (node (node (lf 1368227) (lf 8707755018878469062716) (lf 1368227) (lf 1368227)) (lf 46734814781461) (lf 3416479) (lf 12482723884))) (node (node (node (lf 1613957) (lf 136353669906516) (lf 1613957) (lf 1613957)) (lf 4362444841) (lf 1990819) (lf 7895963147455695224848)) (node (node (lf 14026940559) (lf 7305793435686459179020) (lf 14026940559) (lf 14026940559)) (lf 35738222026797) (lf 7584194641) (lf 819738698689380376)) (node (node (lf 85837127663781805736280084) (lf 8707800041680603316260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535388872717) (lf 3178789) (lf 9150593952646429409308)) (node (node (lf 100616656707719) (lf 8707854102468317904964) (lf 100616656707719) (lf 100616656707719)) (lf 5839151175) (lf 13087506460) (lf 123151745384492))) (node (node (node (lf 11342585989) (lf 1135030259721961548) (lf 11342585989) (lf 11342585989)) (lf 16308920467) (lf 15906676933) (lf 9297942718657935556624)) (node (node (lf 7748434236364146507923) (lf 8707908114877520871436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16980091037) (lf 16443662549) (lf 8855256894083166552088)) (node (node (lf 8117288054694580748428) (lf 846770192461004842) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 62127843434573) (lf 3547567) (lf 8855220874082240544808)) (node (lf 15637749925) (lf 51133398278219) (lf 138549404860460) (lf 9150449847353957941294))) (node (node (node (lf 13624254603) (lf 7231862344203410636812) (lf 13624254603) (lf 13624254603)) (lf 134152365310100) (lf 13282196222757368004648) (lf 116557896908816)) (node (node (lf 14295474325) (lf 8707854076080038838292) (lf 14295474325) (lf 14295474325)) (lf 1728707) (lf 8389615675) (lf 927825091357147160)) (node (node (lf 4362346521) (lf 990895278289027128) (lf 4362346521) (lf 4362346521)) (lf 102158438020455122562727954) (lf 3514795) (lf 1116985074618302504)) (node (lf 7315234859) (lf 68725718491165) (lf 15033983072) (lf 131953610063926)))) (node (node (node (node (lf 1335435) (lf 9150666030031676768320) (lf 1335435) (lf 1335435)) (lf 11745443982) (lf 1925349) (lf 8855121781696298680336)) (node (node (lf 9731956875) (lf 909804095509299212) (lf 9731956875) (lf 9731956875)) (lf 66524816023577) (lf 68727060930637) (lf 9150287705672744402968)) (node (node (lf 10537361555) (lf 8117414159328276348964) (lf 10537361555) (lf 10537361555)) (lf 44535388921925) (lf 1974465) (lf 8855220867485170778140)) (node (node (lf 88255274378863047984037892) (lf 8707908141265799938108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5704818709) (lf 864780748316999696) (lf 954868679756480556))) (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (lf 7583834157) (lf 7852597349) (lf 783705503087034384)) (node (node (lf 936836693155233932) (lf 8117450174931155845132) (lf 936836693155233932) (lf 936836693155233932)) (lf 68723570860077) (lf 16175177937) (lf 83567984345112)) (node (node (lf 103914386186381) (lf 9003074047650059616292) (lf 103914386186381) (lf 103914386186381)) (lf 59929625468997) (lf 3326245) (lf 864783491727196200)) (node (node (lf 8486322021408760414342) (lf 8707800062571324244042) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14430027926) (lf 92369915838504) (lf 1117010363385823276))) (node (node (node (lf 83572548485252) (lf 9150666037728258162766) (lf 83572548485252) (lf 83572548485252)) (lf 12685041813) (lf 15369543845) (lf 7084387473004291375120)) (node (node (lf 10182981046450943836164) (lf 8707601874500905631764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 516151) (lf 16980549845) (lf 8855274908481676066840)) (node (node (lf 270363) (lf 7453331375972059414570) (lf 270363) (lf 270363)) (lf 62128917192781) (lf 3293509) (lf 864783492532666408)) (node (lf 102816082649227) (lf 120960977617050) (lf 1008908582051905594) (lf 123156980039726))) (node (node (node (lf 7453250302387237781643) (lf 8560027917512914272268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 93696104730989123407855654) (lf 136904835915945) (lf 1080943082922934288)) (node (node (lf 10268893319) (lf 7674593222366639472676) (lf 10268893319) (lf 10268893319)) (lf 97926681115943859833552900) (lf 14020088513050138345532) (lf 1116976278525280280)) (node (node (lf 6510092321) (lf 936856480001851448) (lf 6510092321) (lf 6510092321)) (lf 133605361377491) (lf 3260777) (lf 8855446054063609479208)) (node (lf 59926403964941) (lf 121510733455517) (lf 16644595832) (lf 123157785346106)))) (node (node (node (node (lf 2483134469) (lf 15033172044) (lf 2483134469) (lf 2483134469)) (lf 3154485265) (lf 1925351) (lf 85771570872336)) (node (node (lf 11745222795) (lf 1062926485121597452) (lf 11745222795) (lf 11745222795)) (lf 103916399583387) (lf 1135039063399416036) (lf 6715371531134182948888)) (node (node (lf 12550627475) (lf 7453367401470543560740) (lf 12550627475) (lf 12550627475)) (lf 51132458688581) (lf 3285391) (lf 131951865233436)) (node (node (lf 15369314469) (lf 7674755369545411149892) (lf 15369314469) (lf 15369314469)) (lf 134705007206611) (lf 89620398571544) (lf 622636))) (node (node (node (lf 1630343) (lf 136355548954736) (lf 1630343) (lf 1630343)) (lf 7583637521) (lf 7315693605) (lf 1080943082922672144)) (node (node (lf 10403094675) (lf 7674755338759085572108) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 7718199347) (lf 1134990677302935576)) (node (node (lf 103914654638229) (lf 7231970444888118886438) (lf 103914654638229) (lf 103914654638229)) (lf 1695823) (lf 3359031) (lf 963862685005742120)) (node (node (lf 3825541159) (lf 8707854105766852788298) (lf 3825541159) (lf 3825541159)) (lf 8120967255) (lf 1080956280485314600) (lf 1135030259721961516))) (node (node (node (lf 92369178460292) (lf 9298240000213807661152) (lf 92369178460292) (lf 92369178460292)) (lf 16443138197) (lf 6912794663) (lf 7600923328666862616592)) (node (node (lf 117108257235091) (lf 7748515297854340235284) (lf 117108257235091) (lf 117108257235091)) (lf 12953551008) (lf 2039929) (lf 9150449835259330035736)) (node (node (lf 1319055) (lf 8707709972986590625834) (lf 1319055) (lf 1319055)) (lf 123709085573265) (lf 3211601) (lf 8855301938875533361192)) (node (lf 837765199679471754) (lf 53332555817037) (lf 1080969474624847936) (lf 9150666020136072118318))) (node (node (node (lf 42334217805837) (lf 6936723446222775697420) (lf 42334217805837) (lf 42334217805837)) (lf 12282380454) (lf 1117024664621465828) (lf 8855446040869469945872)) (node (node (lf 14429642899) (lf 7674611236765148987428) (lf 14429642899) (lf 14429642899)) (lf 12027736546106338197510) (lf 16980484285) (lf 8855401009271242670104)) (node (node (lf 15100813469) (lf 936859778536783928) (lf 15100813469) (lf 15100813469)) (lf 8929206032956583854226) (lf 3277173) (lf 95662612267052)) (node (lf 4094009357) (lf 1135030266232520916) (lf 1008922877850550356) (lf 12885524544))))))
set_option maxRecDepth 524288 in
private def p15368 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf1437143e793c2146428b85130a1a1bc42868519080a27ac2898517090e026c10c818505be0f9c1b18349136e1cae4fe80f904ae0442378c405094a1c343d9885104661dba1f3c4a507ce0f2c37843e793de0a344e583e709ce26f21f3c3e907d60f9c395470d93de1cc43e0870d04661c4a3e0c9ef07d601fc51087c28e631cc403f87c08d0f1a1c03f869a94470014006805a8de30f143784a2193de125c14689be8537026c10b850d10c20b0c3fe84ef05961cbc08987bd055a074c14d85170a8621742c58499142b285427b4a1f8236059a4e2c9c503c528760528346827f04fc05e4a1b80da281624781e290af0d341ac866c909b13c442e89c7109913c62788851069a215a278c3571045122608984f107c60a6c5028130890f121c20a848894330c141a440eb81be03ac00e4a17805202221b8c371076913b627684f6942b285439783ef109928561f683e90e4d284e0158056942303f413e4a0f820a0eda506c9ff0431282e052821893cb279421889fa941304840b34a078a5a04c2502c52b0a8915ee08984ef0af604c2501c1a9043205941414a0186e20bea4fdc0a5042d27e628e855280ab00e402a49e1805e0be24e2c4910689156604b80b685eb156417a49c1822e04644e9488b810e279a354c1170232007234fc11f02cd164e07d83b68b23046c15445318a3a14c22c7c3ed04f11636089858989de0a6a2c1c1fb1115160607180db0039156629b85588aff0f6c1ec8371080915ee27b852d8a5a16422b8c3e9093a00ee01d82788adf118c0da456788ca0c122b1c17901ce053a2afc09b042d15362a682788aab03e4088454f822604c22a4c06f0121068609881a104f1151e01c80588a3f118c4fb440b8a3e155201dc4f70abe159a01cc0390076059a203c29b0a8e15c21ccc19313f104ce0188132860f063c2c042ff87121aa2179c9e113810b5e1178398851b0ca42b141998d3e0a320c4c189033106560c4819484f3101c20541a585ae09e20c5c18b0349069e0c581a685cb0b94183427785ae09da0cdc18903350b4e16989c485bb0b4c16e42e185c20bca17bc2e105ed0b8e17182fe8a8f153c2a3452b8ade14aa29ec5490a7914de2a485368abf163c2c645438b26150a29fc5930a7d14862bd857e86df160c29042d58b12157a14dc2d505350b9e173836e87270e5c1c948e5839623924fbc18f13ed0bf617482fc8da3064436849f585de27ea4f5c1850f7d278e26289ea93af0bb44f1458585da275a02fc2e900bd077e0c881de83c706440f141e18322078217cc2e905f10c461768310861f0bb418741b7831e06da0dcc18f037107960c881e487030bbc1c041b3831e06ca182c2eb0609094e0c9825283cf06440f3430385d60c0a180c2eb06010c4e1768312862b0bb418a437f85de0dfa218c19113e9004e21880128afb00cc2be4581842e06ca293c52705e915062c285408aaf0bd42ab858093ff028c04f801c85eb0b8417a49fd81f20a021ccc231046619921c4c38907320e5446f437d85de0df24d6c09b043123960c6802d13ee105404947e7824a025c0b34753888e1212296c54f0a591d4623184848d9703e413e469f8d961d44351828b0d3d1d4614b82910ea11b2e14c828f052a1b2a354c8e5071626b21bec4c506f90a3614686a88dbf0bbc17483a886fb03341be46d185da124421940138846004c0db428d851a0a4c1448752851b1d8414687e68d531b4435482870dbd27ee061837e93f3094c00e81d702460aa24fbc03d036d27d6248807503c905f60be82de911f223c44381ef1155223e10081eb111d273e0ff89ce93e710e423749f187860f0441d49ef93de27c445b8321119927c64f789f1063e22e24f8c32513df231446183371161214e199832f063a268a423c84710a60f8442549ed81f60ed22b1c327064626ba2abc5630aad149e2ac85490a4d26de23289b6909f02741a247bf813602da3d7c7af0932126c42747af8f5e125c3df49eb819a0e024f4c44b0125279e2548529803a045c0b341a18ace163c2944093831a0682047c08f000a024a0dac18f0369275e0378312936f063c4eb49a9936e26a44f3899e936f26dc1918321119126de4db833b117d279e194832111652796052834493c701bc18a49e193c226a419c88c893c30cdc19e88b29383231c4e0833b134d15362a6856d8ade15b20aac031017a00720a9c15302b605520ccc43b0331277e0c4819893bb060c08849db82f20442099c089026604f40b34587820a0a02292c10f021a059a17dc1050769035e06b85350af6149202fc03305f5017603680888007017c001805c817f0bb42488075062502f605f80bd02cd15d6174844f05f5156e2b1855a8abb161c2ae456181f6059a28fc51f0ac1147628e857488af0ba422b82fa8afb0ba422482fa8ad70ba417d45398b0e14e2291c56b0afa148a254c0ff02060072252c4a9082e12924ecc10101fa007207bc0f701ea00721ebc11d07ad275e02281b693ab150c2c9858a93a70124027801c93a307f40fd81e9111d24de49b820310f5273e10181ed12bd273625884af1315272e4e58981067625d24e5c329064625ea0cbc189032d272608d82a686b727244e3881f06b619aa4e4c82110720d6433949c786ae0d3c41248e98082010c0b342fd80660bf21c9c387072623a24e2c17705b9) (q (ReplayFast.packedGroup 6 0x164409180908fc702cc3e1c02901191ef60bd814c8f7300fc18147b78ce20b823b1c763040207fc43c476390da080c48d470b8ec60b0438547af84761e6a398c20313251a4611387a88b13162434841af87961cc2080c101035d13c604e84f08f2307e40f4895c8ef3056c0b180b68eeb07e40f489588b7716ec10e82230b6d16ee2dd821b0b851dbe1e883148e5f01b40348216881f05fc20741af835e0a0a396c23904821e4a2d3c09d02cd16962d285a708651c9e03681e48e2706043f38a0903a50e0626a84ea81af13041c040238046035c4ef470d83960162384c53113bd1c0610b81b88dfb01b40f142e386820b8a1e7c48f03c9071e01e805a8313071c0c440bb879e02ea171c03708be0b8a346c4170a85115e20a868c80bf113c02f4035806a115a37ac34d06a61bd2377c6ef06ae1bf237cc44f0a851bde17789e28de312341874301807e0c022b3c0450acd1bb616482a68ce327e4236460f8ce2183a0d3c037034d1b6623083028dab123c25346d3891e128a35fc41f036912fe248831488170ffc08e840485ef005404842e788160bda05dc0bb097e0b9a35cc539034d1ade00a800701191ac600a82528d57116c258846c8d43087c11a87cc8d33116c2364697828a0242349c7e30522202a17ac02705e91a3e14882970f111a3620f84a68d131ccc11487368d03107c24f467d882a107c251467b8182094a2c2c48d0b090bd617a89de83cf124403a81e68917122c172467187860f2c33d460f8cfa18641e086808c1b1834145860e86a3215c41283510ce11a1e23280450371163e24689d68117015c006808a88a70d0c05f4305807e0c12224c4530a850bf622982fc8747130426d42fd87460bf2066c0cd098a094a0cac4490a85020e0ca836f0105163640b82910fc9162e333821f0f9d15ee0e7802d13d114ce3ce82890f190dbe1b785328acb116c4f9454b88c20c122a1c02f0ad514fe076811089eb00f40d944f186c20d1a24dc53f0a9512260c8818f0429093e27784f6819f093c06784c104dd101e229805e8573123c24f429b83060b7a12ac0970132007208bc119022e074e02680470039055e16081d50b1900ee04d8217030a026c0ab806d043200ec0c882df0586079420f8429005200f40b889f6834b0ae42bd417193b20074124828082d312a41db415580da06440aa4131882e11fa01dc15700da061416f82c303ca10a404d8219035606b416582ad0a2614640e9819100f202cc014805313a627940638303093600ec3d382550f221c4c0d287b88077061404d82190356055c16f82c300da0794214819113a6031c0d680b313ca0c0c02982cb055a145c289851900f21434098803b09e20a6a098c05303a609543fb883d09de1c74089858d0a8a150c295858b02e213dc098849902d21c0a12ac3cb077e0ecc37241a582da12220abc50d013606144f5834b042e055c50180530a320b7c2898517055a0b2c161821911ca07340d2803b04aa20f41e586ec84ab095438e805307961a3a12ac05304aa1fdc1e586d284ab074c277858d0a86162c12a83ed02e1095627b84f5093a138c2c4417187ba0f9441b8431009e01240c8849b07b20bbc063807313a500ee0e9803b0ffa2174430872f09de163424c85430b16285201dc1710db21a5c382870909de05b41f6803a82e3074c421872102e2163c2b285430b1a1fe20d2c05303a60d2c0d287bd0d7a1f0c3c8871302e2163c2778113080d069602981d306961e9c1e586b10d121afc089816d0b1e13bc20340f3852203cc26e81a482af061404d821713d6143428985170a3208640ab82df058609522c4c20303fa21da24ec20303fa21aa14cc89f03f6242212ac589094a10c4243803d03221a1c0f2841f085206dc34681610502092412a801d009a0a6424e88390d2211a43b34691926607ec467468d82ce041450c83628d0f00f4002807302ce016c1b180f9136e0d2224ec7af10be12744254299894a1ae43dd874105321ebc234898a8b131de442e82330f7915c637389f1106115b637886ea893710c40c883db00e604840f28429003900ee24c803a87cf0f9c41a83cb0dc90f9e1df83c10dd50dd64f7828d13460cec4df40c78196031c0b341578136086428c85170a26061410b89eb0a1a0f9c4de82cb058610c40ab80ed06c60d242aa89b682af10c415684870136086401e81d306961c34343849b06ea0f740ab85450ada09e40b681710d2e28041df869282af0d2c243868709361adc3488157140215c20abc15702da1a342c486988ae31b5435086ab0d3613bc2b846d58dee1b5437f83bf0e091bde38483bf0e011b5624b803b09de08cc35846b78696121c343849b14020f2c1e0885b0eea08cc3db437583220f541ec82ef06ea0584039801d050200ac12c83aa8937100c24d83cb0ded0f7e1f483eb07be1cb2343c02f00b5126e25288510d221a1c24d86bf092e1aea24dc76f09361c1a343c8cd138626240e486868d23214434886d50df21ada386c431136e1fea37cc6f902da13bc3b7803a8def1294386872710aa0fb437b49bd830a0b7a428c85107d20fb434848518df20fac34c47fb86920d8a3e0c0ef02990f9e1f387b3859605f23b7c49d09321bd237bc7b310a21fec37b8855093213bc15b817100750f9e0c2809b042e0f9c21882c305bd1cc61e3882e8de3) (ReplayFast.packedGroup 6 0xf143b3406380c607c404142b593e207f446481fb13e10ac6158871b0f260ad43fa46bd8a661aca158c6bd05760ac43c746bd8e220abc38c46af8a661abc35e46e385920aa22b6c8ab12be07c448d44f78012005c04844ef8dc61b9441783bd106913764e3883886a70d4c40c427789ba09da0d7c7ef06a61faa097c56d035e1b9a089c4ef022604bc27b437186e2100a42cc32312fd09e61f4827886eb05840b2807701ed06860ba81a0851b27bc1ba828d067a0ce44d241a180f60fac0d040ab815609e232ac3510cd51536123854d054d194601480568c1b195430682970522194232ac6670c320a2432a41af821215b40d783c91055183e084860e822b0afc08a480f824623e23f9c187013a0d7c05b40c9832603244e946ff901e1ffa263c85b0dfe131c38146ff87960f0c42c44c7877e1bfa1bdc37b098d1b3e367828b0db916363f9858c820304040b846e587920f0c41446e38dc61b941dd86ea93ab283c1f3457182d20f9e1f3857082d31a3c0b449cf90160f2c40348458bee17bc1df85e8901f208411587d287df2024403835306ae203a1f2c3ef07ca2112493c06b00d2059a24dc49b124d1dd601d88148cc30efc3304749885e0dfa3a3c7470d8515360b08280835f06bc41d4545900e1d243ff452b8eea244c0f588fe849f0d04400415d82ba28220abc3ed02ae093c2a282030a561532127c2c102ae2754127464d939e193411a87ce939f087c10e866691ab23540f788d690cb07f40fd8864911f07bc47e449d939e223a14cc49d053123660fe81e911b12896163824d1391171e1df875a8b8b171c2e2843294430f1c3d1401180220c0a50cc503094d28563d587a3078a1e9a3d0c7a10f2528260b280b6940f063c0c9827e93a3093415347f793221fdc4c648eb91d60e1c47149bf8f4a1eac1dd87a28a5303dc29449638f561ad41e487a2876700c40784103876a0ecc0818302929b1e4c144878a8d1f0bbc17583b28a671a3c299492f820a0a1417d84c583260bbc2628432925b0f043d248f78052016a324c7cb043a19223d0c7a10ef914b629689be8f97192410f865a8f4308a431d46498f9208d4324477b80e2078a296c1fd0ef504be296812e8ef7258c0f4892e8d131dec10d86888ef71f2c117874c8e930d344004747843a1b6a356c3cb0fb51a2610e875c8c8f191c117821b0f91191e3a4821d0ea918e63d387a1069a1e7a31bc79304461df2314c629125a06f44a64629838a070447b462783c205be4e8816e8c4b0a740f04225844a1894313822f0436191a313c639044618da312c2250c4a189c10e8628844b1a24118823b044a1dea344c689046a087c3a34587848e161a34ec6ad0466088434e48d183f623424f1c9e310d607a444249e383f607b447d449b93c6126a501c22104721932500c2210472190a4fcc221047219224efc50d09491fce14b82890fe521861e587408ffb142c252479b835207422a7c2470dd915360b682b50a9d0b4e2a682d28f0b202c40383cb0db518fe3d386b507961eaa120c665048218fc3fe879a89db13b43a788610f36088c3c249cd8ebe217e42f87a893971ba411b86da914f202414487ee85430a840b3486f8192059a42ec9cb113e225419088968e131c2434c472d820a0a0a35cc02713bd14be35c852e8a4721bc39640ab8a4602aa0d3c45f034d1cb639687a8906f0b0c0f047438f9a229c3d444ed8e9e21843a14115822a281c276469b8e821a6c1e587448e6718cc39987430c7e08943c247af85ae20dc3a187af0c7d216e42e87050782216a41fc80b046e20fa4e1c29d04dd260e0f788fa91f3047c4e942138052084a3efc1c9037e23e2341c7df043e1a0a332c665046e08e41108646895b27344c284ad1305248602181b690f30b0c0f2416f82de21e2437c9c312411f9603587e490872494101886e8ee31a9c3b883c70eed18ce3198239044208cc31342d790860b5c11b82390c5127c6497820310e91d7e3af823704421f223a7c74f046e0884119874693d724c43b4821b0fb124c611082330e9124a601d87cd93d627c23afc7d9043a2022192c3251252249418f89308e9f1f343af821d0e9d27ce02281b493e31da4117880893d708cc11b875493d320fc1e5883890f324040f6887893c708cc11c862a938708e411b865a8427023404f821282df080c0f7886881e705bc07949bf925e07bc47f49a382c60862319c9a30c66086c32549a3843e08c43a746178c2e087c363498b8ce6087c3ec49278ed208c433949218ce608d440446a1879620fa2b6c1af0ad919963508665043a192a3e6c22f04361f32421c84305ae18ca3f2c13701111cce3998227047e18da356c6ad044e1a6a399c625045a1cca257c921095e1f92490c933096224ba396c72d0c751f96256892c8eff00143f2449b8e7208fc31d42dd84561dfa079c0f309360b72357c28b0d5d247e11e8792914f1e4c11e8738842701b4109486190c208ac11e873290c31cdc113877a90bf1e4c115877c84830904116822b0c7109063bd82410c6d215e0a5808e90ab03b4139432590aa2484192891e90ab0c8419b892690a300fc36c4843846a08c43af4837906e18e411e8624906f08fc1208736904b026c10947fd84521e123fdc91d09c6240a3fcc8a70642228a3fbc32311551f9e036808c8fcb003402b45918552))) (q (ReplayFast.packedGroup 6 0x88c00882330ef9004600887d90adb088c10d822700221ea2111c01104461da21e2c7770e9a08843a042d98a4a053a111c9310e710046008851710361d52008c0110a2a081c16c869e80230b64103869f030212142b6822300220dfe04e8361016d088e2428181007e0bac11184bb015e0d84180830301f6108438983b5018e0dfc1b9c0fb0a7d088e0c08819090a15b425b80b7013a0c04175804d04aa05741da83730b1e0f143eb82230ecd0f161e2876b04461f6a2c7c76504461f522b6c20b015a01340c0803f05d615b43578011060203ec493801d018e27b22b6c0ad03020bac037858f0ada1094182856107a627b22b6c04d0ad9121640c803f05d6121c2308851104e1d4c1828485013a1abc1b088e7083a145428b869b11ee20ac4eb469b813a02dc0c08a23138a05bc31b869a8d031a043ef87048cc720bc0de8662905f22040e288669037191c31b48198a1e144c276469f8d3e13b2344c6890e811a7e4d687ae8ccf084434f83ce8c470aec311425984b213aa320c433091e085a150c6670c6a08bc320427b84f60a8240ac6a902f6059c05b808513b11f76247855e8e3308bc11b8776887f282c21f46dd8dba1c6440a41db83b6157a3ddc32112fd10fe05f8214887b0e5c17a430d86e603fe07f83b4814302841864435887e10f4492843512451ec63978a168f2b061c05b40e382f2038c0884775941602fa1c3c38711951d26197802105c10f461e883a880e3123c038472b8e5623d40e089228e5707140de894a8cc7070443b46618cc2198a35dc7bb0eee086c11787750fb91a9e35d86a7043608bc363803b0db90c4e04e809706251c1634088f10382241a37dc83109751a060e286808deb1cbc04846f3920e13844854071879e07840388218861b0c341a246ef83860bd622282f48d7f060c395829a8d7b015c01681d08d5f02741b083448ab3123c393452781f22482000c5270001115615681f90ec50c5622a809286230c5418886be86870d0c0224311897e27ec18844ef86860c0a207c1a904310fd60ef80a1105d0dbe20c849e869f1634382433186621c0c379834f0df50cc637a86ee83430d640d0431d86660cc445c4271919e138c469419b891a0c520bfc47708f610ca0a3c42b083a129a09cc139112a226418b8896827304e44bb831d12e904e619788588197109420e847e818720ec1354013865a2332003c40f0196051c0bf83f5000e030c00940cb87ea103c1fe817f000e004c34785190a2a1444285819b019605740a58139032620ec13842dd8d5e1af2065c4a513c21a3c1da83b7007e032c0b385a7012e02b404d8311029a07dc1b7879505ba1ec21b7c4a502de0b1c0ef419b8a1605fc28a840f07fa004c1fa89e10d1e063409c84a50a3202dc04d855903ee1bfa09cc0ad010a04e401c888a8197032c3a486a8818704d40ae83b5018610bc40c40c38d1e0ed40b380c304a9020600f819b06de0202240c447093e107c20b84808027001c0bf840f07fa146428a8511103602b404281390072059c27788f701ea03e44778013043213b2477c73709d923b6215841d093d2326214841b093d206e0bf83f5103615663f98559062104c620f813090371454207850b094a0ff44f0851103ee206a277c05309dd206e40e88230776206a003c0870fe60fd420783fd010e23b447780070f7210841bf88c891df05741db48ed8a22013420783fd09dd09f607e886f05010926124827c91d71aa40a648e788c2073c22584830a1e1212357c2d90d5d233617882f3065e0cac4664697841619421c5c8eb072e0e2c4d5452f80da1f8a018c0310d2d065e297819691c7081c0528044824b09940884121824a0482386c0290e19097612e82a6919305741da48c588660c241ec48bf889a129a42dc461060920ee20e842f09b50486090801c8e971d2c2194835824e0f6a1a3c09d068d20c628484a687f30fe425343f587ea103a40cc3a113e91c36037801c8cab01a4037834485a705dc1694355805a00f438643518caa0d4440f8355103120be0f38344897f01d425f482b81f61c4a1d8c3b10b4d20a61b0809b0432011602284650605209e20f84170909204e47788e3063e239a3f5c463036d1e26223847e8ee70dac4f2474b802e0c5208cc5670431038e07180db13fe059c08c85808e6f122400e89ff007a0862340c1bd038624f206bc3ab01ae0e9a067c42d085e033c00e4011884a0042261c2690986094a06cc4150d01035601f80588003036400080d48d4b1184241456d81ee1c4a21ec4450879081e23289f283eb07d4103883b077220d218dc15d0a7d07de4d481f7065a0cd418d88b087130c6c4ba420b816612ea104c02d0e6907ce0f9856c840f07d41e286a483eb20ac41783bf105107ce0fa81f283ef07dc18e832f134907de45c8317118907d610581f5040e21a20f9c1f710da07cc44341f7841207da17fc2ff07120e5c1c388ec8aaf111c2514441863e22fa1c6c915071a24721cdc441004a0e6c2ab84ca8e6b114404947198782204a373c6a707821dca245c7370e8a0a2c39a41f783ee082c47e435386a62082033c06709150a56486832312210a3e14a828f0f1110f621e8439126510fe21d843f088a26c217bc00705ed1b9610e874a8d4b0eec41844dd89ba207a1a6c34d104d07c63b5876707961a92041c76b0eca) (q (ReplayFast.packedGroup 6 0x170c2f082b70ba50a062e585df055e176212fc88f123507c60c68191022a05ae43681ed11f904560f481fb110d0416076826e81e3002c04e81050502169c06480d180d602da05dc6350c5e0efc318407b907a0f9438e406782da0fac1ac807b0155016e2ae806680b30b141f9401b8136103a005c68f0036002c28885ee801717a4005816b00b20f5200dc5e90016016417482ef07720efc00d83c50c01006e2f483b905ce002e02c842d083610a421180d1022a1694301800b0a2207c430283c90bf9002e02c80d1022a180c28c85dd0852108c20d842d0b4a0ba417682ef0b62002c1c183a5074e016c30284d704ce099412f82970c0e0afc4b3896912ca25bc48180bb12d9002e08a85b10852108c20d842d0b4a016400d82e900160bbc2fe80f101a60e4c470838511bd045602c811500b6140208ac5a1078617da068c059052617a402d80d080b31a3c2f4805905d6045202cc68f00b221142f4811507720b9e26085e4822b01642f740d1877e0f042d540598a2a178c34785e90a2205ac1fd838300b20c8403c83dd0be617ec1738497022a0342190c5110d1e17a42f583f102d70eec2fb411582d60452175c3c10b410a4e204842d083610a421183bd0bfa0f1c2d24113813a0d22068c5190bb9016606880590bdd03462d185e305d6125402c83ad05d20bbc1dc83c1108a16842f2856d01a2140c20540d18b5e05b41ee85fb08060c841e682930226034428f4321857e0dda18fc1e302dd0bae17482eb05de0db4190831f065216a445a436d85d60bbc2ea84fd0646232c1d788bc80b3178c28a80590be6142c24b85fa80b310342d1851505de016428588c90baa1794191838680b310342d18515083610a427e849f0a0601642f585e5063e0bb4177836d072a26ea206c51505d20bb41fd88c9081a07da2d4c3af115d0c7e17482eb05da0bbc18f432186760c842d445d585d20bac17789ab075e2672280c5010b4116a617582ed05de22ec1d788c08b471a3c2f442e785ce17922c3c0ed04d10ef61de85ff0782168a1dec3b9077a16a22b6c0ef0a3f135436f450582c204421ddc3bb0bc913f617582ed05de13f2280c3bd0bc913f64dc83af1365130617482ef09aa102a18fc9a1075e266a173c3fd0b5d02ee0138445063e0b9c05d4459888a1ae2205c0ed07510fce08d82a287ab0bbc17483c581da0e9a1bbc5130bb90dc626b8504862305241d4405987e60162181c08902dd0a4e17682ef0baa20d42f541f185d20bbc07783a680b70ba417784d50749016617682ef07a900be0528348802300bc28782eb002200bc181809b01aa016c4d689b70526016428a81f08607016439c8059005e145c09d4301938609ca09dc62b046a1d5202cc02f00b2238c00889b70a1e145c28a80d500b60bac09d82930c7e08bc3c2413b8a2e0c04118813a860318ec117865a80b30164008802f141626b442882fb897608ee28a836482a718ec09dc23b0f25016e10a88e3042d016601780590a12115a02cc0110f7227ec50589b701aa029402c848f00b504661ac87fe81ab159c5058300805f00bc230830500222144505851f014a27ec3528059082e016e2c381e480b30bac0028a2305260352017c01105f6000c04d8119007e08644db8105008a27ec02d802f005600ec51188f702a601642c383cf13ca10c405a85a7062209cc181828d02761404168430386061db2188c01105f6000c04d8119007e08644db8105008a161c0a988f700b600bc4fd89e5016a169c5118431079e1fcc01d805903e2141c26a840b051a1dc4181c757046e1cea17dc01105d60bec50580a513f6159c4db82930f5e0bac00882fb141602942b389b713f60a4c2c385190ee50bee008803f0606011420f8219042a027c04d87af10f20a6a07dc0fb02210a4e082856d05f5054e01f82eb005a035402d809b023203ec10c804513f615b41da4059878a01640a98293008a141c001803f11ee1fcc35d86a10d4d0a4e0088045000600fc47b829282a70f1402c8003007e23dc0088153008a0a4e3f9823d046600ec359879907961e4c28987aa82a713041e28567136e04141da804500b2000c01f88f70fe6016c017802b08ca238c00882eb02a60a4c1a180b502ce212c146840b06e20e7c09d82728527000c47b805b005e288c18880b682a713041e28059000600fc47b805b005e00ac511801109fa159c4db8105076a01143f9846511c600fc175803b0622059c05b834b06860ddc08e81530276102c1cf827282a70a340a98811108e0ab414982d286ef0dc41468820862300ec1da87f3031e056c05a817b068a0c441b88377118a1164269851a89fb1a9c00144c1898213f4252437186e21012260c2eb00220f140c788e308ca159c4db8105076a130402c8003007e23dc02d802f005613ac1d580450fe604ba260c4c10b1f11343204059878a159c4db8105002201144fd88e3007e0bac1da856d00b21ebc01589dc8adb06040268167018e01cc39b454789a613aa1e2c011141608640b1815f0136151c014802f0cc61cac1b383c4838324640e088f2890b14641b543c58c5202a4197866a8023004439985170449088e1b084ba8023088c2048011103207c41038485002200fc02d802d0d01088e10383c504461e9c10d87d6878b15b41e285170d1115b610382238a2a146434f40118ada) (ReplayFast.packedGroup 6 0x107c4c987b9131e07be1a0848303dd11660fd81fd049e22ac22c84b303fa093c0fd88ab01161164239c4470da511ae0c080b688b3022c0fe824f03f622ac502800507aa0f944de81bf115210ec32381d10ebe12ac3578045114a1a642bc85370aea116445143e5811612442398241049e0f9423587630a1e193425984e7123111ce1f2808b053605f43bf8a05142e1d8a1f2c08b0922093c04581fd03f60f94120846b1156143c32684b309ce22a21f2c29b02fa1dfc5028a17115507be372875881e3138c456408b811626f41f2824f11fa0894235805301e204b4479820f03de11f4238c7c90d860a5c3ed41ef88e6022a078c3e5049e23f40f6886d011602cc48980b1137a07bc48d805f121a08940df891903a21d7c23880f10acd11c648784f100b6161448840f1808a03c4343408b87ca093c47e81ed011621b202dc31708721aac1a0805b0ae50f9624b89bd049e07a408a81fd12be11c411281bf00a61d7c23e805f12a614541f2812e892f093c08a808b8052192414d817d011511c6127822508d6074401e8471137a1d7c28781e912ba139c3ed821d101511c608a865108ab0a6c324424f88aa26f4127850f0ebd093e2388455137a07ac0fc824f03fe21a423582db001202cc056802900a6012436d8693078a1534158447188e2115622a851708d60b6c3e5445583fe07ac0fc824f10d219940be808e849f0f5424b849f0d5e26f422a81f903fe286c439846b05b6191c25981d1008a21c412784b710e9130624a880a893f115424f84a98a0e129224fc497137a115450d848f03fe11ac16d81f9093e1254251449f8f9e088440b4497892e143c28484970a2e11542478a1b03fe11ac16d81f90b1612cc43b84e3117e21ea24bc455091e286c0ff81f908d61994286851309420a4c24ac447089a21dc271887a88ab1154112c4710449115622a8495090701b40ef8009005201241c98483054d125622a849180da1f0a241c24b003911ce4de875e844b089428b863288d711ac0fc81eb040207fc47d8909143621aa238c9bd0c8d06fe23581c3037e0724479812d123111ae48181e903fa07ec4a789731436224a219c0f713b510b62c983be819301cc0644429818a041a1a7c58d0d9e0d3a212c19301920a94211c0c502cd0c7e18f82dc883b145c20dc513090d0efe3d587a5077e1e9a208c50d0dc60ac2206c179008e045c0b38097015a0ddc0a7440b81f2059a204c1790ac201441cb40ab81ba03a405543f38302026c0b343eb81da1354139857b09d50f7e36182210d690e160eb8216862b10e422d8565046611aa17ec02d062909f626783bc84f702d405780f913fa059c1c2827d04f6045c0398128848f0f7c17e4205853a091c380412d807a07342b74081825a081404043e587060bd21f1c80507821b6a1f0c9d105450e4630a8613077e186217ec2fd0e520f8439242fd87c60fb442442e9884e106425142d38f3606a40ce80c30775098e1c78391131a0bf44cc425d84c60972116c3e905a508a626984cd0545075635e80028113002411681d50b320b3404441d5845a0b9c10f8229001207542e1422d85ce0ba4116821f0452172c28b85c285d3002417482cb01110ba62798595028e0ba2176c193031e0bb21eec1790ac6039c2824089811216521eac0750922078a1e6c16711d203e407b872f03710f1e23181cd0905038e239841108e1002e00580e2878b002c40a43bd8016163a1ddc00b141905fe005817e8763002c38643af80161d2a090c00b02410eb600588ea874b002c39b43998016222a1cbc00b0d510dd600583748727002c407438780162702080c00b0201032600580c8870b002c38941d38016074a08bc00b022d0956005825482e3002c0b8437780161602075c00b01d50556005815486db002c1cc43298016279a190c00b13b103de00580f68607002c25442a58016274a00ec00b00390a8e00584328527280c3414285850a07a42c1428591fe07b443a428180161cbc2948a1680ef1de403b424983f607f445c41f3831a063c34041d5859a173a0bac5f50bda0efc2f340fd87621b62079c193031e0a12009c34b0025030e07e82488157002c10682e713fd018e0ba80aa80b3007c0314017851203ca000c3970001002618180170012172a00bc01703220b9c02c81d5031a23f420e842b094607ca02cc2e70326064415280590bb2030c11585d280b3064c0c882a505ce145c14985c080130024173822b0545005e02c80170326064400482a50606143414043038a120022175c41d084a120a151c50d0b8507c62dd82e681871434004408985ce087410f859680130b9c02c800903aa02240c8814703e2257a004c0c300b200241738293843a174a0f8c191031a016404482e703aa07f447e40c383e2030a0f9c1fd12bd07c60c981910546046c27b40c3811207c402c40898bf20164004819303220af4160829307e616b202cc42f083a10ac21285c4801326f4004401784420b9a004c18d032609ac1348513107603bc06185190a2e0c0c20e80170856064400484a101120c840f982c105d60162190c5cd0b3e0f2c2e443038b32145c304822d05cd0bbe0c9818f0d9501660c9819105820adc2eb80590b650bb62ce86cb0b71030e0c9818d0a1a161c06142eb8b360f2c2da42e9831a005c0c8800906050b9e24485d08527)))) (q (q (ReplayFast.packedGroup 6 0xa4046808b135a00840148033024e01b40458009042200f40138043142d009e019812701160084014806d004e12ec2878463039a132c41381e4804f00cc013813d046e08cc25781cd083a1d5209ec9bd027a009c04587cd1012014c0d486e90fde0a24481413d8066009c045803b0402202416d8908806700840458033135a084a019c02101161cbc3e1872f00520e9405880330abd04ce099849f0e3504ce15e82bb0e4502ee05d823504621d742e3876081770a8405d822f0cc1049e01384fd04bd045615e862280fb19dc11b865c80cb1874160866880671564333811f0a55008601380650ec601f425a8459011605ac24780330312008443d8437105221c422d886d0956029c1068115037611b4435857905b614f41214115804e019403e80210ec612d422c886d0a2e21ac0e482db0ea9008601387630df2009c032876300fa12d422c808b006620a40ff890f08b60d8428b84ab02d6243409980210ffe08bc24b407d804e1d8c0b5848f00fa21b425184a50a1a21ac16d8507098101f6013876302d6022c019809b043201f408a84588233208411b87fe822b009c0b5808b00ca00cc05a81ff01361d8c004811502320d242528075086212fc28681270f9a169c15380c50549046601381ff01161d8c0b5803300ca045448786f9121a008421c848f02660b842a9851d062a02a43fd41158df2114c008829500a606a437087e9137a240c14487fe80cb009c3b180650966009c3b1850300cb00cc045809b016e05ec3bc81bf004e002422c806510da21d425882b1022a0e1428482a704960a9408c41158e3e0aec4044065811600cc4d6802703fe244c22c80a70ec601942588439065e1d242a982d506ba0cfc02281148233046438582bb057a1c3a08cc027039221aa08ac90f08b60f940e489028067009c3b180330966009c3b185030067009c3b18033096e12142914033804e00cc0ff887710ea12c443582db022a145c28a865b0232201a08ac03303fe009c435816b0ec6123c291850d068205f44208513092a0b0439040a9889a13e425040338152009c019808b14161d8c08a84b508fd0456054808b0066282c0138763122612cc28f40a9804e00cc479891908ba07040458a0b10da1d8c0b580a9027a0192054ca0b1226147c28a835080fb111c24784448067009c3b18033088e01f425a83c680fb00cc0e68011004e21b448980a9011628740b580bf099e18b411782330cf2145c32f4033804e1d8c01980658df22432019c027123205ac045821110da1d8c24780210066244c08a8065121e116c09e834900ea12fc03e866b00fe0ce430f891707ee0e543b7838d0cdd04f601082f108fe12ac24b8133817e0a52032c02108720bc42478453008a244414a833f00ca0b8448185510aa6157428e82e50826125c23784ab09c6148c48e844d068101f611c807d092d045611782310466196c28b8672806710e425880a9065e1d242a9851d05aa0d7419f80330d3201144874033867e06ec00880bf099d009e04581f903d207f40fd80271156257c0198133022a25240de89491416083405988511326263c0d3853b0ab60b8c09e4115811604cc01981fd03f207a4013895f03f622ac08a824e827b02fc4c84115813601b4014803d01620e940aa80c711ba265408a81c312e500ce0458033135a04ce01381f903fa07a44af81fb092222aa019c03303fa07e40f4802712be022c0fd88ab0422265c21d81c500da0024014803d074a02c405c8155018e23744ca809102560e5c0a88263004504561c782f4808719440bc8280806707f40fc802703f622ac0f4895f006626340458211132e07140478043087a2372021c06d026604f40218154804f07bc259802681c708bc118865a804f0454013806d0fc6038a1cac44d14310626226883081c70454013808b01c626b424840e383de022c08a80270ab20844269806d001200a401e87e7003a0244058811f07320f144e48a1f079a10a2013c1ef096607bc28481f903f622a40f781f903f6045424783951146224c01381c50956129c22688ad09c6062429880e2872b113c25341ef811607bc04d8219072a045404581ef0a5201b42ac800901620e4c15286670a570314153452980da002401480b1007a23dc1d280f70ccd132e04d80b1007a23dc4fb83a5023e102a1cac115091e155c04581ef013608640fc81fb1152022c0f7809b0a5206b421d81fb03f2002402785751126228c01384a509e60ba41de88ad09c6062429a8521072a132a294c4a50a1a1f320f7c1ef0a4511fe2828368888b118c250850708fd0d0628684a0822b07a40fc808b13f604542c289570a52157c10a80450a2e25542228791096a14ac1a0866d046a2002222c4ab00be254c0138445038a1c22294c08b0abe022c4fd83670a56147e1ad85058a32148a281c4470da605aa019c0330fcd1406105875e89fb07ac100890089a7105420f86fa899f24441a0890e893f0b04406449788721eda0b5c16b03d607fc4344459923207fc43b43e5887219c43a4424f8afa26320f7c51713bd06fe0c280b68117022c1ea824f08b224441f289bd037e125c37e80b3109e107c48987b903de243a24bc08b08b21d8c5028005049e21b41f289bd07aa15d414a84838ffe08743e9445983fa0f944de808b07aa093c0df845914361bf40598991109e) (q (ReplayFast.packedGroup 6 0x26c20789ad091e129c20c844d004601f416883cf01de03c2011c00f091e129c22680530a2a008a078c6b104dd029605282350db6200c1e4880a814b184433a83c90cdd016e0e58214804713ac097400f801a008c10682e7033a09840e583bb043226b4007815f02ca04440ea4057853e04dc1684023841a0b9c006805b0046015c0e88519035a06ac05280f1020104ee2188127881203541a44119841a0b9c0eb829f022b03dc0b341018a32038400682c30ee503c601486510fca060c1e640e3898e08e4307839081c30da41ad82b481a704841ec40c991b22352054c42704a50296052821100e30da41ad852c80af148c011c03b00ae016c029802303a206b40d4816f01a602a410682e7001a032416380710d1a0792064c1d1035a013c06483a503ae141c16840c9813602f406480e104de134416840a98532162405a82b5096202a2069c29900a6045202bc0b10046012404d820d05ce157c3978155054a0324203826e804700ec10682e700ae07440d6802300e3076c03840238046034c10682e700b6014c04d800d054a04fc04782990216272a069c05b004602e406980568193032421140d38abe07440d481ad00b60a64029800d139602a411b871b01a6099427540d38532137c006808f01c2034c16886ef09e613441cd89368173092442140a9914e272a011c55f0162016c21a8049013606ec10682e7001a01b40aa82a50172031c054812b029604641eb84bf064a07f4409838b004502a603680a881c30834173829d03b208a4137405780a6016c4d681a900ae045414c4057935a06a40d1805b00a602cc02b40a9809e024202bc00d055a04544e5883f095a015a047c86510c6080c46b40578fde005c404402b8efe015c1e7802b138501fe137820504a600541e7405f891e0a8a02dc05b00be144c291405f80b61f7402f4071845213aa02dc00d0f36074402d85230a321ecc16682c30f6201c42478211007e0ae41e780a9083200543bf82530a4a09ba038c9fb06b60da4142405b83a206ac0d6800d01361f742af803b015201c402d883e80fb157c04d81ab035a083417381d7040a0a94070826e80e302c42ac8155040a09ba02fc0a909d5016e02d84e709ca234449a405b8de607ec44e84e1114100fe14f8073079d00861f18806801b0084006822480430084006805b007e017c4d680658a2e022a02fc44b0a1e1d4202dc05b00be282c01f84bb135a08ea02fc00d00420024016835511ca00f40e3855f0362149c1f9807302e1016e010800d041100fe0068929093500ce07b83f2801b00842bd8021033a01c402d800d093a049c1ea803300be192428c829b05be145c3bf80570a26056c0af81df007e0a4c12e834901e20da41ad873080bf0034010805b006601c424e83d5137a038a019c02100b600340938071006604ec332850900ca05f408d850f04ba04f43264033801a080402d81ff119e049c16d89bd0066139c287880a806726f4038875e801b008402d8071033a0024006803300be192428c87b30536143416f85170efe144c0ad810105520a4c0b5821f04721f6202fc05b00fa003402f80210396054422e803300e206740cf81bb137a014c3af84ab031215d41b0808f087211b42b985390316087410787ff110e0c8c03f833912ae1c6c4ad848d07f21bc20c5c7c90d860a240c5418980e226f43af80530042072c02d815d0a1e0a0c0d3400d8042072c0388a05001a062422a81d4834f11c410e81bc80fb00840e5805b00e206740dd800903d607fc0e089bd03121d7c446887d006612ac22e82db0aea222421c846d0aee148403e838707260ac203ec9bd00fa1ef4154826704b61fd44488883056e138c25e84c883130084038848f033e26f4418875e81c700d40718482811f228c0f6895280bf22a40f6895c80b7016c038805e80b7016c03889bd0a01016e038805b00bf19243d9808e80b702cc02480530042072c4de8071036e06740dd875f0a1e1d7c28a80ad0162002402d80850385016e3af85151436017c2a486af09a61ee402d81890fa611c40d34189843a083c2a2895882fb05f40c4821d055e19120dbc1b700e207020dbc9bd00e214040388a1b004206740048053009202c405689bd0ebe06dc28785150a1204cc0e1c32907cd0706324813b8f66143428b813a836f01ac042807d882204ca038c0710382282c4d682fb004200d401081c1038626b40db8a0b00e20d9c03e843f03ed070e00489ad033a1adc1dd4115869e08dc0de407183820024010819f043208540b18071033a0eec125848f022907060e58020837f183411a81bd8d261b6a0dbc2df02be08620d3c96712d20c5c4b541898cae0adc334417d846a087c3e382b70fa105ae0b582210c160a44321416b8c42196433f868502ae192a09dc13b02d6087c3f082c10e2d05ae31082c10d0902fe05f81f680fb01f411a82391021016e49c893f128a251c4a1805b1281054649c81ed10fd045637684a680cb019411a821f0fa20b0438a4065822a019209ec20103fe09c2093c127040207fc44f40f181e222a2019c03303d607fc442413b8472088430d82c10c9d049e449820312e5038e3fb82030ff100ce44981ed129d009e0ec8009033e0f82010c0330042049c2978026811b19ac11a87fe8117038c09d4043836e0e5c1908166804f0084019812700da) (ReplayFast.packedGroup 6 0x940118001001a0904289808c807f00940008473005b00042598025800200b4012802308360b5a016c5170046022c012c0250a2600b401f4025805a008c2828024807f008c291402580fa00940168023000200fc0e68a0b01c100fe012802d0046000400681cd0f62085416381310e4d0096016802304821464011802d0482144c00081cd0af6008c0168241001a00fc0b7829907aa00940c1813100a203843bd829f0692158442d403f804600b400081cd0af6090400680290fca0174033802503060b2c50b806f00d2158442d8070804b008c149804b0522009439680e2805b14540168001039a282c2bd8043004600fa021c2150046124201fc36500460d4415a402d80b6008e000800d004600b401f80430a2601543a7404389fe120201fc06b0136010c000857b02de008c01680650432118c4fb803f04f611aa01fc0a500460004035809b005a086423189f70a260044288803e814b00b40118487000100b600084b30a1e000403589ad08c6157c04d8023001a00b40c08527104e01341f9811900ff01cc0f2402d80d6145402180230a2e00b400889d480d7008c000841d0c8d01563ee8556807f283c01f822f04661b7201fc03f00aa08dc37340558d460f043ad40438002010c011841c8087015404d802303e20004006806b02f6021409b80870432118c474804280d7015401486f480ab008c323405180020034098808d0c4d008e02885170002144c0358055004600040068131011a003413080a480d7014c02885190a1a145c011800d028a00ec12b800104c201e42898131011a1bf4064806b055601fc059852d0caa21341e584dc819300040288513030a145c0658023017702b401cc0bd0549008e01c80510a1a129400085130046015400681310af6029641b816e8073145c028402380a6014401d80510a32061428b85130002012405683e70196008c00080510a26145c09886fd0af6003404680c900721464033850d00f2042c03f40398072014203fc07f014a088436286c90d8205b41f684990349029603f82210d1501460298050811b1e2427f80d880a300040288055839a26b2028c75f00aa1454000805100fa11f423c8475039a012402780b1015a26b40528085011a070a052c4f705ee02441d8806d09260f9c033892f034d01f62bd800080a31454000804908fa07344d6857b00aa05bc1ea86af0db2014414c405589660002028c9d5034d002e05680b10052045c04281148003002c00089eb00160004028400b8016145c02a800b0a2a02940298517000201f44e7821d0d5a1f5a05cc085028e0e62052c50f0015023e18b88c2811b0b9c10e85da80fb00043a3400b80160004289875e804702141cc400b8016014c00089f900f9002e000800d00160b3416582c30a32008c4f4807e80471464011407f8d2a1b5c363870302ae1c1a011c2210002008c1ef407d8002262a038c34900e1008e00086ad0045019e033895103d22422033c1fd1305017602e806d058a077a032c2e70442086c2df405b8a2e192202bc2ab05a10156000864880a3145c323402594020092025c6170472088430540258ca6087c3e240238fae088441c400f82f6053a005c75f00030004005800f0abe0192007c00b093600ec02540018002145c005849b00760006005820d05ce0034025850f0a2a142401180250422000402d81790816045c00740258a2a143c00589ad001d0006011800b00961454287821113ee239420a8001001f004402b400180460424028804b001e142425d820d05ce003402680b50a86046405c843505a204ac08b82d90292023c01280008047002c007804b0a1e01440168011004500b60cc829911ca00b44d18219135a057c02a405b85a20a744fe40578b2602ea028c04b001e01b43f184ba8097002c3e6400f801a13fc007403f8e321d72007c4a50a2e003c005808a801f129425b809b001a00fc10682e7001e0b440eb804b009a00ca025c4a5001600444d6845713ee143c011c51513a9003e163817b0ab202da005c00f0a2e003c2848023042e014410a804b0082059410682e7001a002c1684051801e008c10a81a900b6085c020855f0a1e19440df89e28097008c10b809f009601441d2816304960aaa025c023042a06a402d821702c6157c00682c70f62278c1558259037d008e0078509001e145c011403985860032015c15900cd008e01181cb001e26b4505819f0daa0bea011c023001e0834173800d005612ec28a8039009601440e881ad042201f402b836500fe10c409382d080ff0a7403f84d9020901fe10682e703b2075c14f80a50545015e006800f004600e4025805103a2084402b802b0a2a143c25d820d05ce0d9403f82c7027501fe4f0800d05a2101403f8343051a023203fc20d05ce075c0b481f480fb08341738525021e02f4072829f00e604840944057841a0b9c3d88143050100e6007802b0046003401c800f0a1e1e6c0df829880731a5c3d88057028600e2015c79b001a01f4015804b01da07440d6821100fd00ae03e8023001a07440d5820d05ce06b4108827d005501f6006803f0f3601f402581d1035a0844292807f8daa1064226807e814b03dc067407d801e143c0528023801e013c0298515041a0b9c00680230976143c105829910521624097857109ce075c37582d1021603bc0474023801a))) (q (q (ReplayFast.packedGroup 6 0xb9c0288035005e060400880470136013410682e700a2014c2aa809b025602dc0ed81d70e4d00d60688524805f010c029810a802306040218047009a014c057801105d61074017403380a610740c08047009a010c175802f80a204ec01a846300e6012a008c0530022164c026800505f202bc0298181012600bc030840b00e61afc01a402f815e024c0298181005e04342928033024a002403e807f007900ce057802f0a4a04340498053009a011c002818100860474275805100fa01cc03f812b0d0204f428c8082805f02bc0498053009a011c00281810222058407a8067005e144c2a384d1099a023c004826900a2031412984f50552119c0ee82a2805f001402980930302044407a806702c20134054813d005e1224019809f098502a628c803b09ea1a04041402f800a014c057809300ce013409e802f09f60b42033c04309d609bc03381150a3207d2049c05305fa13ac0028092813300043d14093800226fa032c40100ca004a038c18f00e10206476816e80e3063434085b6806b010c093400f80860d8a002c00501ce014c0268043001e021408e8432801f0014073818102fa00143d98181000a039c07d800f07ba0ff40218363031603540a640058302001401a80f9124e011c02680ad01f203cc0284061809a011c0c08051031e014c13a8181021204bc34082ed03a500f634080c8806b03b401a8053008600ec0854035800a014c0c08043022203d408e805303a601b401e813a800b06040028009006a059404b809901d500d6002829b006a035c029804d0e6a001402183eb0152215201ac181006a03e429f403580a6013402380050302010c01a82fd012603b41368419018a0a6c2764035800a0a6c029804d000a002401a81810086029c00080ed07d60444243812d00e203dc21a8907113a236c4b880610101035e02187fc8153135c28d4005800a02bc0cb4005800a1464285808f80a6013402182d109da00be0c081190abd00160268189000a060407c82ef0816037c088400583020c6c017803b031200bc06c804d0086014c2898181015e15840ba80f701ea1494286803501ae06141ed808f06ea0e7c00280a9020900be0c4802f01f203640cb402f805e065e0c0831a805f014c026818900860d8c0c5848907e6157c50580f700ea00ba0c5c04300a613b206fc0df04a906260b081810a7d06161b1830b01ad023e1ec808e82fb05740884035806a1124076827304de150c20c804300a606042aa811101ea094c18082c3025613b2075c0eb022102a614e80a90c49048e4f683be80ff014c27a89f7007a0fcc20f807e80fb048c03e402b805606820bcc48905a5017e0c8805e8113022402185ca81fb03f42a54041885a18fa013c027055100be4db802f008100de0f985bc803f007c01b4059918e24ac02c896082e304841ed416d85ce17c411585da82c70e7c1d1415f8eea079a0a6c9fb097e00ba087c4dd021e0d5c1a6404593f6011410a414182c6057c0a64041840e06cc0208348826b050409a816682d7142c1b5406583361004032413380021e82052c133014905a6000863a82b70b74071c72d01c50566000879e82af253435a414f829e055c19c833b1311055e44f8337113505461fd8370829f25ec4bc833d1129051e135867b04e50386070897b071225da038c071091505163c9823d0f510016161800482871d0439f83b90e7904fe0218364823f0c0c2144069817a0eca009c2f300260c744d78335116d01960328069027e047a062c0c506d904fe19c8440827b010c276411d8002047209dc043135a13b2097c0c51421047617385b7044e172a062c0c510dd003e08e83f7001d04b639c87ab08d21ea2095c03d1049035e20180d682530f441d541278abe13b208fc8b3064e267a02ac055103d038e3d286b507861eaa001c0e30006000408587390f5200ec48f40a5814a1e4a08ac82d0eca08f4401410f86a6207a085c0010efa1a4439c4037806e065a01ec03d09ea026c1834101884e0dba033c38300cd01de04b807681e312241de40ef80120eb2032c34b00c9027e04f838481d3281c0b840e38086000a070c0e1065a1eea070c981062e2612034c065136a231c19189a680cb019403440dd80120952047c3a7018e035a034c06910a6023a02ac0550dc102363d5879305161e2a021c08d00a6010a06cc0b5015e059a021c0430193000439c404b8a4e060447483f30369010e284808d009a011c0c081bb0192143c021812d104e1fac2af809b0096102a021c0c90a2a02340c08047009a010c28780010859010e02284650085033e0008a1506e60efa064c9ad0002145c31b404386fe010c111408d8a1e023205dc0010c7d02e6000806a814b1eb415f8710811b000428a863e811703a406e801c80fb047c0e9407b8d6a24b43d34071851e1e74143878c80d71ad451087a680d3269c42988b680cf0df417f406586660c6419588b080bb100c18883fe80af051412b805680b7105421084da80ab0f0440e405181ee007405e8110800b07840ef8417000a024a025c07303ca078c08f83a4808702b405884f10d5e0c1405c8548805b00b437586cd05161b6a01fc0b5016600241c387c0805b1a4c14482970fe10096370881f0796208a011c24700f5003605880ba80030004011802d09350006000800d039a00fc10a400d805a) (ReplayFast.packedGroup 6 0x6ac0d1855f0136000c00280430912001c02787a90f261eb400b8033095a0ab415980a5030e02cc3c780ef03ae00e200ec001000a1ad200cc019000e0e0200cc0050002144403540138026144c00087390032007c0028019002600ec34e801d000200843a2800110c1008600280190d3a007400082270f060f2c3c3401f847e05a200ec5190025006600c85170025006600087a8802b0acc1164013802a010c3a140038006157a008c1590972004c23e8001039e11e425980430a2e142428a8011024618fa008c00102c628541d0839d0022215c1394011800207dc020813300220112009c195039a004c02180290fce085400c4013896612e400940198a2e003a00ac00102a61ce2001c0430005003e09980431399002e03c806280071ff4252850d003a001c27586d3001e064400a80030726002a00ac4510df2001c002848f03c2156421883cf14461e6c016801e80071b4c22882e90cfa1294003801d000a000c00c804f0092153c16480150371007e09c8024801f003c369401d889a1b4a00cc1d1000500560a3826b04960db2007c4b7094a003c00284b7089a111c2758001094a142c31f400f896e05aa006c13f06c5002e0028002800f0014001804f005e11ec2b58007001600340028054801b00340028003005e144c0e6872d0002055a005c00f000a000c0e68043000e002c1b18a0b016600bc28981cf002a05bc42f401580861294283802e801f0014001804f00920734017847708f6002c021800706c6003c0c880b501660064274885b0a0e0054146801d070e03f40b8805d007e0ffa00ec403024215fa007c04700310036005800f000a000c0e68a0b039e00bc23d800d0a2600d200cc191022613a403a86d102be12fc00e825106f50056080805e801f002c003800e801b02cc02189e30da60a62005c005000600bc00381cd039e06ec021801510a2002c274800d00320084087898712fa24ec482889908860004115845f003d00860028007005e0054428800b02ba144c1db80208033001402180190dd20054428800b02ba010c1e083b7106500660038043107100360028003039e0734003802f002a002c0ae82830a26003400c8285000a055a00cc00500860cc41f78289035e0014021833105121fb2006c00d000a000c017847b08ee010c02f8507020100360028003039e001c00a8851001605741db8043021e0ad4018400b805e002c00384d5000a02e2005c019002a21440028003005e11ec2898477000e07340e7800d004601bc036803705fe0ea4005403784de010c26284a90925003601b80050006013c05680b100d20e8405e804902aa144c01e800d001209ac1d880d30ded00360028003016202b405e80490a26010c12b827f020e249c0b6800c807b1cb41db850702c200f402b826a807b095c2c880cc806f040c0008031800a01ea011c0b1015a10941374019800a000c0e78019010a02c40568049009e00140748023006204dc13781670326047a011c00904e609ac06082a4803313a40174015800a000c017851308ee005400c8023009e01240588655003a10ac23d8347109e216c283803701fa0f4c4eb4037801210bc2158191076a0584155803702960f5c1d7403785a20022011c1930caa0a9200cc09d002a02c4063834701fe216a00ac005000600bc01e8019002a001c0e7834710b60c34011837901fd008e23d84770a0e213c04e80b702f606ec02180a702fe1b44246830902de10140328023006e016201ec0050006073c003802f0a2611ec0e68a0b007a0a94050817f0096141c0028003054a144c0dd809d016e05ec3bc804d05a2093415580750689013604e80b702f61de402180a70002274401b83f500ee0c2c201802300260162025c0a10086155a01ec5db0856010c25182e7032205bc01e402f800a02ec003c005000607340218519000e02cc0ca85110262155c000802f0096056c0a7404b808604c42ab835f000a013442e804b061d0136002815a800f14440038795012e06540268005000614640e68049039e013c0218131019600740618097104a001402183130aae0c7c02940078a22001c0028003032a01bc0e6804d0a32010c09885570002038c028405381c200ba028c00505ba038441280430dfd001e0028003009e001c048404d800a000c0e689ad009a010c37e85110261013600280030322013402881870f7e005450240518086061c3df87f3032a146405f86fe809b013c12a82a500da1e52025c3f112c5011e23084ee806f00dc3cf403d8456022201bc7a906ae1e9a00bc7ab0f161e4c00b86b4806b010c42f40338002001431f400b8086002a017c043135a1bfa008c129097d002e00087970f6a26b41158780800b00440728011001602140438005008610cc02982ea801700140c0804300a6002c1758047016e00440c08165012e0ddc088400b800a02bc01940058022014c002803700150016029804d0022001408680db005e00dc2064005830205f400880e5015e014c02680470022060402180ef006a0b2c167803d022e15840288053015e06042b080050086000409d804b00b614440a18001028901460c080af0022010c0298047009a03bc167803d022e102c002806700220b2c02988e5027500f60c8818d010201c201ac00513c100be0a480dd026900460c08011008e00bc04d804d041a)) (q (ReplayFast.packedGroup 3 0x4400b800f02f200043c9863b0f4e1eb4005815906b20fa413c85690a82002422b8027000a09cc00380f0801300043c5800f002212ec28789c9001a02343d582450012282a00ac1590032004400b800f02f200042878793011a1e9c3d680150f1d006600b800f00020d2c4f28638802f146400b85130175005e28c81830a26033a005c17302ee18f2004c1a304ed001e04a800b028100160998005014602ac50940058012004c10b82190356284c04580730a49000e00780190002001c4d681a30026006c00180050a1a007435a87ab002e0ab40a883c90131007600c8032800f00ec00c8001003a004c00d8533135a) (ReplayFast.packedGroup 1 0x80170005000600280010025001600b85228003142428a80170002001431d80a50f4e1c440158158800b0054512811b058e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15368 : (runProg 6 (evenMask 217) (s15368,get4 s15368 0) p15368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h44 h68 h86 h88 h90 h92 h100 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s15368 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5709 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u24 Z1091 24),(R Z2396 u102 102),Z4668⟩,⟨⟨Z268,Z6929,Z268,Z268⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2695,Z4899⟩,⟨⟨(R u79 Z555 79),Z7200,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1813 u100 100),(R u128 Z3219 128),Z5046⟩,⟨⟨(R u79 Z789 79),(R Z7665 u92 92),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2135,Z3848,(R Z5320 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u24 Z1186 24),(R u113 Z2531 113),Z4765⟩,⟨⟨(R u79 Z341 79),(R Z6981 u92 92),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1490,(R Z2801 u86 86),Z4925⟩,⟨⟨(R u79 Z657 79),Z7253,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1930,Z3375,(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R Z913 u86 86),Z7742,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2169,(R (R Z4084 u36 36) u100 100),(R (R (R Z5374 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5787 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u24 Z1202 24),(R u49 Z2549 49),(R Z4797 u86 86)⟩,⟨⟨(R u65 Z440 65),Z7010,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1520,(R u113 Z2946 113),Z4954⟩,⟨⟨Z710,Z7344,Z710,Z710⟩,Z1978,Z3575,(R Z5204 u86 86)⟩,⟨⟨(R u24 Z977 24),Z7828,(R u24 Z977 24),(R u24 Z977 24)⟩,(R u44 Z2249 44),(R Z4266 u86 86),(R Z5415 u86 86)⟩⟩,⟨⟨⟨Z194,Z5871,Z194,Z194⟩,(R u90 Z1331 90),(R u113 Z2623 113),Z4853⟩,⟨⟨(R u90 Z495 90),Z7133,(R u90 Z495 90),(R u90 Z495 90)⟩,(R u49 (R u1 Z1669 1) 49),(R u44 Z3085 44),(R (R (R Z5012 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z747 79),Z7470,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2066,Z3703,Z5266⟩,⟨(R Z1071 u86 86),Z2351,Z4550,Z5507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5714 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1095,Z2454,Z4726⟩,⟨⟨(R Z294 u86 86),Z6936,(R Z294 u86 86),(R Z294 u86 86)⟩,Z1400,(R Z2699 u100 100),(R Z4905 u86 86)⟩,⟨⟨Z565,(R Z7236 u92 92),Z565,Z565⟩,Z1911,(R u128 (R u127 Z3292 127) 128),Z5056⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7683 u92 92),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u44 Z2139 44),Z3868,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5768 u36 36) u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u24 Z1190 24),(R u113 Z2535 113),Z4773⟩,⟨⟨(R u24 Z369 24),Z6989,(R u24 Z369 24),(R u24 Z369 24)⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2805 u86 86) u102 102),Z4935⟩,⟨⟨Z669,Z7270,Z669,Z669⟩,Z1934,Z3452,(R Z5164 u102 102)⟩,⟨⟨Z948,Z7752,Z948,Z948⟩,(R Z2186 u108 108),Z4108,(R (R (R Z5379 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5810 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u90 Z1264 90),(R u113 Z2570 113),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u65 Z449 65),Z7020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u90 Z1533 90),(R Z2987 u26 26),Z4965⟩,⟨⟨Z716,Z7351,Z716,Z716⟩,(R (R Z2029 u111 111) u119 119),Z3613,(R (R Z5212 u36 36) u100 100)⟩,⟨(R u24 Z988 24),(R u44 Z2258 44),(R Z4298 u86 86),(R (R Z5454 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6902,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R u90 Z1335 90) u92 92),Z2665,Z4858⟩,⟨⟨(R u90 Z499 90),Z7159,(R u90 Z499 90),(R u90 Z499 90)⟩,(R u113 (R u65 Z1695 65) 113),(R u128 Z3108 128),(R (R Z5018 u36 36) u100 100)⟩,⟨⟨(R u15 Z759 15),(R Z7635 u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2081 u100 100),Z3760,(R (R Z5274 u36 36) u100 100)⟩,⟨(R u24 Z1077 24),Z2362,(R (R Z4568 u36 36) u100 100),(R (R (R Z5608 u36 36) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5722 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1167,(R u49 Z2509 49),(R (R Z4741 u36 36) u100 100)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6945,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z1404,(R u113 Z2745 113),(R Z4912 u102 102)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z7240,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1919 u102 102),(R u128 (R u127 Z3296 127) 128),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7710,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2146,Z3879,(R Z5361 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5775 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u24 Z1194 24),(R u113 Z2539 113),Z4780⟩,⟨⟨(R u68 Z390 68),Z6993,(R u68 Z390 68),(R u68 Z390 68)⟩,Z1503,(R u24 Z2878 24),(R Z4940 u86 86)⟩,⟨⟨Z695,Z7288,Z695,Z695⟩,Z1938,Z3489,Z5190⟩,⟨⟨Z961,Z7766,Z961,Z961⟩,Z2230,Z4168,(R (R Z5387 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z5814 u102 102),(R u68 Z181 68),(R u68 Z181 68)⟩,Z1280,(R u113 Z2574 113),Z4827⟩,⟨⟨Z459,Z7035,Z459,Z459⟩,(R Z1550 u86 86),(R u90 Z3004 90),Z4989⟩,⟨⟨Z720,(R Z7432 u92 92),Z720,Z720⟩,Z2034,Z3632,Z5236⟩,⟨(R (R Z1018 u88 88) u92 92),Z2326,(R (R Z4330 u36 36) u100 100),Z5463⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6908,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 Z1339 90),(R Z2672 u36 36),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z507,(R Z7176 u92 92),Z507,Z507⟩,Z1712,(R u63 Z3140 63),(R Z5022 u102 102)⟩,⟨⟨(R u15 Z765 15),(R Z7640 u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2110,Z3764,Z5295⟩,⟨Z1082,Z2375,(R (R Z4578 u36 36) u100 100),(R (R Z5615 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u113 Z2527 113),Z4749⟩,⟨⟨(R u79 Z331 79),(R Z6975 u92 92),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1414,Z2768,Z4920⟩,⟨⟨(R u79 Z646 79),Z7245,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1926,(R u128 (R u127 Z3300 127) 128),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R Z888 u26 26),Z7732,(R Z888 u26 26),(R Z888 u26 26)⟩,(R u44 Z2152 44),Z4046,(R Z5369 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5783 u36 36) u100 100),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u24 Z1198 24),(R u49 Z2544 49),(R Z4788 u86 86)⟩,⟨⟨Z406,Z6999,Z406,Z406⟩,Z1510,(R u128 Z2902 128),(R Z4948 u86 86)⟩,⟨⟨Z706,Z7296,Z706,Z706⟩,Z1942,Z3498,(R (R (R Z5198 u36 36) u86 86) u100 100)⟩,⟨⟨Z969,Z7806,Z969,Z969⟩,(R u44 Z2243 44),Z4202,(R Z5410 u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z5857,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,(R u90 Z1321 90),Z2593,Z4846⟩,⟨⟨(R Z485 u26 26),Z7080,(R Z485 u26 26),(R Z485 u26 26)⟩,Z1606,(R u90 Z3011 90),Z5000⟩,⟨⟨(R u15 Z732 15),Z7437,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2045,Z3641,Z5260⟩,⟨Z1064,(R (R Z2345 u111 111) u125 125),Z4502,(R (R Z5470 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z6915,Z247,Z247⟩,Z1366,Z2686,Z4880⟩,⟨⟨(R u79 Z544 79),Z7185,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1760 u100 100) u102 102),(R u128 Z3214 128),(R Z5028 u102 102)⟩,⟨⟨(R u79 Z785 79),(R Z7648 u92 92),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2125,Z3800,Z5308⟩,⟨(R u24 Z1087 24),Z2384,(R (R Z4586 u36 36) u100 100),(R (R Z5670 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5710 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 Z1092 24),(R Z2398 u102 102),Z4680⟩,⟨⟨Z270,Z6933,Z270,Z270⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2696 u100 100),Z4901⟩,⟨⟨(R u79 Z556 79),(R Z7227 u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1814 u100 100),Z3220,Z5051⟩,⟨⟨(R u79 Z790 79),(R Z7670 u92 92),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2136,Z3854,(R Z5323 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1187 24),(R u113 Z2532 113),Z4767⟩,⟨⟨(R u79 Z343 79),Z6982,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1494 u95 95),(R (R Z2802 u86 86) u102 102),Z4926⟩,⟨⟨(R u79 Z658 79),Z7254,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1931,Z3395,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨Z917,Z7744,Z917,Z917⟩,Z2179,Z4096,(R (R (R Z5375 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5788 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u24 Z1207 24),(R u49 Z2550 49),Z4800⟩,⟨⟨(R u65 Z441 65),Z7012,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u90 Z1527 90),(R u113 Z2947 113),(R (R Z4956 u36 36) u100 100)⟩,⟨⟨Z711,Z7345,Z711,Z711⟩,Z2004,Z3589,(R Z5205 u86 86)⟩,⟨⟨(R u24 Z981 24),Z7849,(R u24 Z981 24),(R u24 Z981 24)⟩,(R u44 Z2252 44),(R Z4270 u86 86),(R Z5417 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6884,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u90 Z1332 90),(R u113 Z2624 113),Z4855⟩,⟨⟨Z496,Z7135,Z496,Z496⟩,(R u49 (R u1 Z1675 1) 49),Z3086,(R (R Z5014 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),Z7472,(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2077 u100 100) u102 102),Z3756,Z5267⟩,⟨(R Z1072 u86 86),Z2352,(R (R (R Z4556 u36 36) u100 100) u102 102),(R (R Z5598 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5715 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1096,(R Z2478 u64 64),Z4736⟩,⟨⟨(R Z295 u102 102),Z6939,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1401,(R u49 Z2719 49),Z4906⟩,⟨⟨(R u44 Z581 44),(R Z7237 u92 92),(R u44 Z581 44),(R u44 Z581 44)⟩,Z1912,(R u128 (R u127 Z3293 127) 128),Z5062⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7685 u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u44 Z2140 44),Z3873,(R (R (R Z5342 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5770 u36 36) u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u24 Z1191 24),(R u113 Z2536 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R Z375 u4 4),Z6990,(R Z375 u4 4),(R Z375 u4 4)⟩,(R (R Z1499 u95 95) u125 125),Z2859,Z4936⟩,⟨⟨Z671,Z7274,Z671,Z671⟩,Z1935,Z3456,Z5177⟩,⟨⟨Z949,Z7757,Z949,Z949⟩,(R Z2188 u108 108),Z4116,(R (R (R Z5380 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z5811 u102 102),(R u68 Z175 68),(R u68 Z175 68)⟩,(R u90 Z1267 90),(R u113 Z2571 113),Z4810⟩,⟨⟨(R u65 Z450 65),Z7025,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u90 Z1538 90),(R Z2991 u26 26),Z4980⟩,⟨⟨Z717,Z7359,Z717,Z717⟩,Z2030,Z3614,Z5214⟩,⟨(R u68 Z999 68),(R u44 Z2261 44),(R Z4302 u86 86),Z5460⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6905 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R u90 Z1336 90) u92 92),(R Z2668 u36 36),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨Z500,Z7161,Z500,Z500⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z3121 u92 92) u108 108) u123 123),(R (R Z5019 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R Z7636 u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2082 u100 100) u102 102),Z3761,(R (R Z5275 u36 36) u100 100)⟩,⟨(R u24 Z1078 24),Z2363,(R (R Z4572 u36 36) u100 100),(R (R Z5609 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5740,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1176 u88 88) u95 95),(R u49 Z2514 49),Z4745⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z6971 u92 92),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,Z1411,(R (R Z2750 u119 119) u125 125),Z4915⟩,⟨⟨(R u15 Z621 15),Z7241,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1920 u102 102),(R u128 (R u127 Z3297 127) 128),(R Z5086 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7716,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u44 Z2147 44),Z3881,(R (R (R Z5363 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5776 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u24 Z1195 24),(R u113 Z2540 113),Z4781⟩,⟨⟨(R u68 Z392 68),Z6994,(R u68 Z392 68),(R u68 Z392 68)⟩,Z1504,(R u128 Z2896 128),(R Z4941 u86 86)⟩,⟨⟨Z702,Z7290,Z702,Z702⟩,Z1939,Z3491,(R Z5193 u86 86)⟩,⟨⟨Z964,Z7774,Z964,Z964⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z4174,(R (R Z5388 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z5815 u102 102),(R u68 Z184 68),(R u68 Z184 68)⟩,Z1287,(R u113 Z2575 113),Z4835⟩,⟨⟨Z472,Z7036,Z472,Z472⟩,(R u63 (R u15 Z1563 15) 63),(R u90 Z3006 90),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨Z722,Z7434,Z722,Z722⟩,Z2038,Z3633,Z5245⟩,⟨Z1023,Z2339,Z4470,(R (R (R Z5464 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6909,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R u90 Z1340 90) u92 92),(R Z2673 u36 36),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u15 Z518 15),Z7177,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1735 u36 36),Z3177,(R Z5025 u102 102)⟩,⟨⟨(R u15 Z766 15),(R Z7641 u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2113,Z3793,Z5300⟩,⟨Z1083,Z2377,(R (R Z4580 u36 36) u100 100),Z5650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u24 Z1183 24),(R u113 Z2528 113),Z4753⟩,⟨⟨(R u79 Z334 79),(R Z6978 u92 92),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1471,Z2769,(R Z4921 u86 86)⟩,⟨⟨(R u79 Z647 79),Z7246,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1927,(R u128 Z3316 128),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R Z889 u26 26),Z7733,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2156,Z4050,(R Z5370 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5784 u36 36) u100 100),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u24 Z1199 24),(R u49 Z2545 49),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u1 Z426 1),Z7001,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1514,(R (R Z2908 u88 88) u119 119),(R Z4949 u86 86)⟩,⟨⟨Z707,(R Z7336 u92 92),Z707,Z707⟩,Z1943,Z3505,(R (R Z5199 u86 86) u102 102)⟩,⟨⟨Z970,Z7807,Z970,Z970⟩,(R u44 Z2245 44),Z4210,(R Z5412 u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z5860,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,(R u90 Z1322 90),(R u49 Z2597 49),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨Z486,(R Z7115 u92 92),Z486,Z486⟩,(R u24 Z1617 24),Z3012,(R (R Z5002 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),Z7440,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2050,Z3649,Z5262⟩,⟨Z1065,(R (R Z2347 u111 111) u125 125),(R (R Z4514 u36 36) u100 100),(R (R Z5471 u36 36) u100 100)⟩⟩,⟨⟨⟨Z262,Z6916,Z262,Z262⟩,Z1381,Z2688,Z4890⟩,⟨⟨(R u79 Z545 79),(R Z7190 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1761 u100 100) u102 102),(R u128 Z3216 128),Z5032⟩,⟨⟨(R u79 Z786 79),(R Z7650 u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2128,Z3823,(R Z5316 u86 86)⟩,⟨(R u24 Z1088 24),Z2386,(R (R Z4588 u36 36) u100 100),(R Z5678 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5711 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1093,(R Z2400 u102 102),Z4688⟩,⟨⟨Z275,(R Z6934 u92 92),Z275,Z275⟩,(R (R Z1393 u95 95) u123 123),(R Z2697 u100 100),Z4902⟩,⟨⟨(R u79 Z557 79),(R Z7231 u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1815 u100 100),(R Z3228 u125 125),Z5054⟩,⟨⟨(R u79 Z792 79),(R Z7671 u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u44 Z2137 44),Z3861,(R Z5324 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5764 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z1188 24),(R u113 Z2533 113),(R Z4768 u86 86)⟩,⟨⟨(R u79 Z346 79),Z6983,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2803 u86 86) u102 102),(R (R Z4927 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),Z7255,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1932,Z3417,(R Z5160 u102 102)⟩,⟨⟨Z939,Z7746,Z939,Z939⟩,(R Z2183 u108 108),Z4098,(R (R (R Z5376 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5807 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R u49 Z2551 49),Z4801⟩,⟨⟨(R u65 Z446 65),Z7014,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1529,(R u113 Z2958 113),Z4962⟩,⟨⟨Z714,Z7346,Z714,Z714⟩,(R (R Z2027 u111 111) u119 119),Z3595,(R Z5206 u86 86)⟩,⟨(R u24 Z983 24),(R u44 Z2254 44),(R (R (R Z4274 u36 36) u86 86) u100 100),Z5440⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6899,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u90 Z1333 90),(R u113 Z2636 113),Z4856⟩,⟨⟨(R u90 Z497 90),Z7136,(R u90 Z497 90),(R u90 Z497 90)⟩,(R u49 (R u1 Z1678 1) 49),(R u44 Z3087 44),(R (R Z5015 u36 36) u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z7567 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2078 u100 100) u102 102),Z3758,(R (R Z5270 u36 36) u100 100)⟩,⟨(R Z1074 u86 86),Z2358,(R (R Z4564 u36 36) u100 100),Z5605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5716 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R u128 Z2494 128),Z4738⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6943,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1402,(R u113 Z2732 113),Z4909⟩,⟨⟨(R u68 Z593 68),Z7238,(R u68 Z593 68),(R u68 Z593 68)⟩,Z1913,(R u128 (R u127 Z3294 127) 128),Z5071⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7695,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2144,Z3874,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5771 u36 36) u100 100),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u24 Z1192 24),(R u113 Z2537 113),Z4776⟩,⟨⟨(R u68 Z380 68),Z6991,(R u68 Z380 68),(R u68 Z380 68)⟩,Z1500,(R u24 Z2872 24),(R Z4937 u86 86)⟩,⟨⟨Z688,Z7275,Z688,Z688⟩,Z1936,Z3458,Z5186⟩,⟨⟨Z950,Z7758,Z950,Z950⟩,Z2189,Z4146,(R (R (R Z5381 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z5812 u102 102),(R u68 Z178 68),(R u68 Z178 68)⟩,(R u90 Z1268 90),(R u113 Z2572 113),Z4811⟩,⟨⟨(R u65 Z452 65),Z7032,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u90 Z1539 90),(R u90 Z2995 90),(R (R Z4981 u36 36) u100 100)⟩,⟨⟨Z718,Z7380,Z718,Z718⟩,Z2032,Z3618,Z5218⟩,⟨(R u68 Z1006 68),Z2295,(R Z4306 u86 86),Z5461⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6906,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R u90 Z1337 90) u92 92),(R Z2670 u36 36),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u90 Z501 90),Z7162,(R u90 Z501 90),(R u90 Z501 90)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3127 63),(R (R Z5020 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),(R Z7637 u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2084,Z3762,(R Z5282 u102 102)⟩,⟨(R u24 Z1079 24),Z2364,(R (R Z4574 u36 36) u100 100),(R (R Z5613 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5747,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u113 Z2525 113),Z4747⟩,⟨⟨Z300,(R Z6972 u92 92),Z300,Z300⟩,Z1412,Z2753,Z4918⟩,⟨⟨(R u15 Z622 15),Z7242,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1922 u102 102),(R u128 (R u127 Z3298 127) 128),Z5091⟩,⟨⟨(R Z885 u26 26),Z7721,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u44 Z2150 44),(R Z3986 u86 86),(R (R Z5364 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5777 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u24 Z1196 24),(R u49 Z2542 49),Z4782⟩,⟨⟨(R u68 Z397 68),Z6995,(R u68 Z397 68),(R u68 Z397 68)⟩,Z1508,Z2897,(R (R (R Z4942 u36 36) u86 86) u100 100)⟩,⟨⟨Z704,Z7291,Z704,Z704⟩,Z1940,Z3493,(R Z5195 u86 86)⟩,⟨⟨Z966,Z7799,Z966,Z966⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z4182,(R Z5400 u86 86)⟩⟩,⟨⟨⟨(R u68 Z188 68),(R Z5816 u102 102),(R u68 Z188 68),(R u68 Z188 68)⟩,(R u90 Z1319 90),(R u113 Z2576 113),Z4836⟩,⟨⟨(R Z482 u26 26),Z7038,(R Z482 u26 26),(R Z482 u26 26)⟩,(R u63 (R u15 Z1569 15) 63),(R u90 Z3007 90),(R Z4993 u102 102)⟩,⟨⟨Z723,Z7435,Z723,Z723⟩,Z2039,Z3637,(R (R Z5258 u36 36) u100 100)⟩,⟨Z1025,(R (R Z2342 u111 111) u125 125),(R (R Z4476 u36 36) u100 100),(R (R Z5466 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6910,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1341,Z2680,(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z539 79),Z7178,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1736 u36 36),(R Z3200 u64 64),(R Z5026 u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z7644 u92 92),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2116,Z3794,Z5301⟩,⟨Z1085,Z2378,(R (R Z4582 u36 36) u100 100),(R (R Z5653 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u24 Z1184 24),(R u113 Z2529 113),Z4757⟩,⟨⟨(R u79 Z335 79),(R Z6979 u92 92),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1478,Z2773,Z4922⟩,⟨⟨(R u79 Z648 79),Z7247,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1928,Z3320,(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u90 Z904 90),Z7739,(R u90 Z904 90),(R u90 Z904 90)⟩,Z2167,Z4054,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5785 u36 36) u100 100),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u24 Z1200 24),(R u49 Z2547 49),(R Z4795 u86 86)⟩,⟨⟨(R u65 Z434 65),Z7007,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1515,(R u49 Z2921 49),(R Z4950 u86 86)⟩,⟨⟨Z708,(R Z7340 u92 92),Z708,Z708⟩,Z1944,Z3551,(R Z5201 u86 86)⟩,⟨⟨(R u24 Z971 24),Z7812,(R u24 Z971 24),(R u24 Z971 24)⟩,(R u44 Z2246 44),(R (R Z4214 u36 36) u100 100),(R Z5413 u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z5869,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,(R u90 Z1323 90),(R u49 Z2598 49),(R Z4850 u102 102)⟩,⟨⟨(R u90 Z488 90),Z7126,(R u90 Z488 90),(R u90 Z488 90)⟩,(R Z1629 u64 64),(R u63 Z3025 63),Z5009⟩,⟨⟨(R u79 Z743 79),Z7441,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2053 u36 36),Z3661,Z5264⟩,⟨Z1069,Z2348,(R (R Z4516 u36 36) u100 100),Z5503⟩⟩,⟨⟨⟨Z263,Z6917,Z263,Z263⟩,(R (R Z1388 u92 92) u95 95),Z2691,Z4892⟩,⟨⟨(R u79 Z550 79),Z7191,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1763 u102 102),(R u128 Z3217 128),Z5033⟩,⟨⟨(R u79 Z787 79),(R Z7653 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2133,Z3830,(R (R (R Z5317 u36 36) u86 86) u100 100)⟩,⟨(R u24 Z1089 24),Z2387,Z4652,Z5703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5713 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1094,(R u63 (R u15 Z2411 15) 63),Z4692⟩,⟨⟨Z284,Z6935,Z284,Z284⟩,Z1399,(R Z2698 u100 100),Z4904⟩,⟨⟨Z562,(R Z7235 u92 92),Z562,Z562⟩,Z1894,(R u128 (R u127 Z3291 127) 128),Z5055⟩,⟨⟨(R u79 Z793 79),(R Z7672 u92 92),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u44 Z2138 44),Z3866,(R Z5325 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5765 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z1189 24),(R u113 Z2534 113),Z4769⟩,⟨⟨Z353,Z6984,Z353,Z353⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2804 u86 86) u102 102),Z4934⟩,⟨⟨(R u79 Z660 79),Z7268,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1933,Z3420,(R Z5163 u102 102)⟩,⟨⟨Z940,Z7750,Z940,Z940⟩,(R Z2184 u108 108),Z4100,(R (R (R Z5378 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5808 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u90 Z1262 90),(R u113 Z2568 113),Z4802⟩,⟨⟨(R u65 Z447 65),Z7018,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u90 Z1532 90),(R (R Z2961 u123 123) u125 125),Z4963⟩,⟨⟨Z715,Z7350,Z715,Z715⟩,(R (R Z2028 u111 111) u119 119),Z3596,Z5211⟩,⟨Z985,(R u44 Z2255 44),(R (R (R Z4276 u36 36) u86 86) u100 100),Z5443⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6901,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u90 Z1334 90),(R (R Z2645 u119 119) u123 123),Z4857⟩,⟨⟨Z498,Z7150,Z498,Z498⟩,(R u49 (R u1 Z1679 1) 49),(R u44 Z3091 44),(R (R Z5017 u36 36) u100 100)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z7633 u92 92),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R (R Z2079 u100 100) u102 102),Z3759,(R (R Z5273 u36 36) u100 100)⟩,⟨Z1075,Z2359,(R (R Z4566 u36 36) u100 100),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5717 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 Z1130 24),(R (R Z2502 u108 108) u111 111),Z4740⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6944,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1403,(R u113 Z2733 113),(R (R Z4911 u36 36) u100 100)⟩,⟨⟨(R u68 Z602 68),Z7239,(R u68 Z602 68),(R u68 Z602 68)⟩,(R Z1918 u102 102),(R u128 (R u127 Z3295 127) 128),Z5072⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7703,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2145,Z3875,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5772 u36 36) u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u24 Z1193 24),(R u113 Z2538 113),Z4778⟩,⟨⟨(R u68 Z386 68),Z6992,(R u68 Z386 68),(R u68 Z386 68)⟩,Z1502,(R u24 Z2875 24),(R Z4939 u86 86)⟩,⟨⟨Z694,Z7276,Z694,Z694⟩,Z1937,Z3488,Z5188⟩,⟨⟨Z951,Z7764,Z951,Z951⟩,(R u44 Z2191 44),(R (R Z4152 u36 36) u100 100),(R (R Z5386 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z5813 u102 102),(R u68 Z179 68),(R u68 Z179 68)⟩,(R u90 Z1271 90),(R u113 Z2573 113),Z4812⟩,⟨⟨Z455,Z7034,Z455,Z455⟩,(R u90 Z1545 90),(R u90 Z3001 90),Z4988⟩,⟨⟨Z719,(R Z7423 u92 92),Z719,Z719⟩,Z2033,Z3620,Z5219⟩,⟨(R u68 Z1012 68),Z2300,(R Z4310 u86 86),Z5462⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6907,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R u90 Z1338 90) u92 92),(R Z2671 u36 36),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u90 Z504 90),Z7168,(R u90 Z504 90),(R u90 Z504 90)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3128 63),(R Z5021 u102 102)⟩,⟨⟨(R u15 Z764 15),(R Z7639 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2108,Z3763,(R Z5283 u102 102)⟩,⟨(R u24 Z1080 24),Z2368,(R (R Z4576 u36 36) u100 100),(R (R Z5614 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5750,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u113 Z2526 113),Z4748⟩,⟨⟨(R u79 Z328 79),(R Z6974 u92 92),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1413,Z2767,Z4919⟩,⟨⟨(R u79 Z645 79),Z7244,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1925,(R u128 (R u127 Z3299 127) 128),Z5099⟩,⟨⟨Z887,Z7730,Z887,Z887⟩,(R u44 Z2151 44),Z4006,(R Z5366 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5779 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u24 Z1197 24),(R u49 Z2543 49),(R Z4784 u86 86)⟩,⟨⟨(R Z403 u88 88),Z6997,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1509,(R u128 Z2899 128),(R (R Z4943 u86 86) u102 102)⟩,⟨⟨Z705,Z7292,Z705,Z705⟩,Z1941,Z3496,(R Z5197 u86 86)⟩,⟨⟨Z967,Z7801,Z967,Z967⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4190 u86 86),(R Z5406 u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z5835,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,(R u90 Z1320 90),(R u113 Z2577 113),Z4838⟩,⟨⟨(R Z484 u26 26),Z7051,(R Z484 u26 26),(R Z484 u26 26)⟩,(R u63 (R u15 Z1572 15) 63),(R u90 Z3010 90),Z4999⟩,⟨⟨(R u15 Z726 15),Z7436,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2044,Z3639,(R Z5259 u102 102)⟩,⟨Z1063,(R (R Z2344 u111 111) u125 125),Z4498,(R (R Z5469 u36 36) u100 100)⟩⟩,⟨⟨⟨Z244,Z6914,Z244,Z244⟩,Z1363,Z2682,(R Z4873 u102 102)⟩,⟨⟨(R u79 Z543 79),Z7181,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1737,(R Z3201 u64 64),(R Z5027 u102 102)⟩,⟨⟨(R u15 Z768 15),(R Z7645 u92 92),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2121,Z3797,Z5307⟩,⟨Z1086,Z2381,(R (R Z4584 u36 36) u100 100),(R (R Z5668 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u24 Z1185 24),(R u113 Z2530 113),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z340 79),(R Z6980 u92 92),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1481,(R Z2800 u102 102),Z4924⟩,⟨⟨(R u79 Z656 79),Z7249,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1929,Z3324,(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R u90 Z905 90),Z7741,(R u90 Z905 90),(R u90 Z905 90)⟩,Z2168,(R Z4058 u86 86),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5786 u36 36) u100 100),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u24 Z1201 24),(R u49 Z2548 49),(R Z4796 u86 86)⟩,⟨⟨(R u65 Z437 65),Z7009,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1516,(R u49 Z2932 49),(R Z4951 u86 86)⟩,⟨⟨Z709,Z7343,Z709,Z709⟩,Z1977,Z3572,(R Z5202 u86 86)⟩,⟨⟨(R u24 Z975 24),Z7813,(R u24 Z975 24),(R u24 Z975 24)⟩,(R u44 Z2248 44),Z4242,(R Z5414 u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z5870,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,(R u90 Z1324 90),(R u49 Z2610 49),Z4851⟩,⟨⟨Z489,Z7131,Z489,Z489⟩,(R (R (R Z1653 u88 88) u92 92) u95 95),Z3071,Z5010⟩,⟨⟨(R u79 Z744 79),Z7442,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2065,Z3690,Z5265⟩,⟨(R Z1070 u86 86),Z2350,Z4542,Z5506⟩⟩,⟨⟨⟨Z267,Z6921,Z267,Z267⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2694 u100 100),Z4898⟩,⟨⟨(R u79 Z551 79),Z7195,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1788 u36 36),(R u128 Z3218 128),Z5044⟩,⟨⟨(R u79 Z788 79),(R Z7660 u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2134,Z3847,(R (R Z5318 u86 86) u102 102)⟩,⟨(R u24 Z1090 24),(R Z2395 u102 102),Z4660,(R (R (R Z5708 u36 36) u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15368 ok15368)
