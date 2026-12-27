import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s19789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379508363183486566428) (lf 57349) (lf 57349)) (node (lf 12416622741) (lf 9932455956) (lf 12416622741) (lf 12416622741)) (lf 139103053766861) (lf 3375425)) (node (node (lf 109960827576452) (lf 1080976073640771648) (lf 109960827576452) (lf 109960827576452)) (node (lf 1441222253865320480) (lf 655402) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16175145191) (lf 3260781)) (node (node (lf 98966046916740) (lf 1564752) (lf 98966046916740) (lf 98966046916740)) (node (lf 128107668906183) (lf 828753594659717158) (lf 128107668906183) (lf 128107668906183)) (lf 16980549875) (lf 119860458971226)) (node (node (lf 56628003282983) (lf 134149546344456) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933972369477) (lf 1098997064119550032) (lf 48933972369477) (lf 48933972369477)) (lf 2023615) (lf 13825065000))) (node (node (node (lf 1335431) (lf 981883680853491752) (lf 1335431) (lf 1335431)) (node (lf 135801968320663) (lf 9002758786880050085908) (lf 135801968320663) (lf 135801968320663)) (lf 876647) (lf 3260743)) (node (node (lf 9731956875) (lf 8855419050058031251528) (lf 9731956875) (lf 9731956875)) (node (lf 125907840344261) (lf 107764488110136) (lf 125907840344261) (lf 125907840344261)) (lf 1639371844329750628) (lf 3219847)) (node (node (lf 14698111123) (lf 105015709368376) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 7969876246530466807864) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577650871) (lf 131951059927056)) (node (node (lf 57728185999369) (lf 7748524298456525225992) (lf 57728185999369) (lf 57728185999369)) (lf 51132995510293) (lf 3350935) (lf 117659824472116))) (node (node (node (lf 13221568645) (lf 113263388508200) (lf 13221568645) (lf 13221568645)) (node (lf 1531963) (lf 882786898073387028) (lf 1531963) (lf 1531963)) (lf 7315726437) (lf 3227987)) (node (node (lf 10035389081661512728584) (lf 972852292678778888) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 118211393167559) (lf 13154222148) (lf 118211393167559) (lf 118211393167559)) (lf 16040911055) (lf 10940022812)) (node (node (lf 121506840682645) (lf 118754504335448) (lf 121506840682645) (lf 121506840682645)) (node (lf 100949364644900102929465358) (lf 1044936275868319800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056315) (lf 7379517363785671557136)) (node (node (lf 1433745) (lf 9003056017858387312648) (lf 1433745) (lf 1433745)) (lf 1549287205854937160) (lf 3326229) (lf 13691781184))) (node (node (node (lf 7305658333200028598407) (lf 7600959377255090946100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482909) (lf 11140415526) (lf 1482909) (lf 1482909)) (lf 15638257863) (lf 3318163)) (node (node (lf 14161240211) (lf 1044916484390510612) (lf 14161240211) (lf 14161240211)) (node (lf 57730333745223) (lf 15570108496) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691) (lf 16912769148)) (node (node (lf 855771900466610318) (lf 8559955857719852957704) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728595) (lf 9003002007648207601732) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 95667980976156)) (node (node (lf 8929043885775664726162) (lf 16375513100) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 121510733373595) (lf 3326251) (lf 14362968150)))) (node (node (node (node (lf 548869) (lf 1134992876326518812) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 108861583835156) (lf 1499191) (lf 1499191)) (lf 16980353181) (lf 3506497)) (node (node (lf 13624369291) (lf 1135012667535818816) (lf 13624369291) (lf 13624369291)) (node (lf 614467) (lf 15570108458) (lf 614467) (lf 614467)) (lf 16175145161) (lf 3375473)) (node (node (lf 12282159251) (lf 14497079384) (lf 12282159251) (lf 12282159251)) (node (lf 119310502109321) (lf 7748515307749944885286) (lf 119310502109321) (lf 119310502109321)) (lf 16443547829) (lf 85771570872336)) (node (node (lf 88859811084653856798556166) (lf 7305739390291907379208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045651) (lf 972892975481421906) (lf 64327672045651) (lf 64327672045651)) (lf 8658067521) (lf 16107044904))) (node (node (node (lf 1597579) (lf 900822184887795752) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651826838) (lf 801722102901522452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925349) (lf 3260747)) (node (node (lf 11745222795) (lf 1080981572004216918) (lf 11745222795) (lf 11745222795)) (node (lf 1026932878649893058) (lf 115461069619256) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1957999) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 972885278027612228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 8560181064089500958776) (lf 129207314800843) (lf 129207314800843)) (lf 16577798361) (lf 7379400270195359711248)) (node (node (lf 10920940896786378440712) (lf 9002902895471056437256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 48934106587207) (lf 3293449) (lf 105565330604086))) (node (node (node (lf 2617319431) (lf 1135020364117164072) (lf 2617319431) (lf 2617319431)) (node (lf 12550824091) (lf 945837291111841812) (lf 12550824091) (lf 12550824091)) (lf 7315693637) (lf 3408215)) (node (node (lf 1204243) (lf 1564684) (lf 1204243) (lf 1204243)) (node (lf 7896134315035445444742) (lf 115462009143366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974385) (lf 12080930868)) (node (node (lf 221199) (lf 9126903816) (lf 221199) (lf 221199)) (node (lf 130855776895174) (lf 972885277557784644) (lf 130855776895174) (lf 130855776895174)) (lf 8255332443) (lf 864770298930003984)) (node (node (lf 1974417) (lf 344076) (lf 1974417) (lf 1974417)) (lf 14564384969) (lf 3359007) (lf 119859653066816))) (node (node (node (lf 40134926016521) (lf 927853685504589876) (lf 40134926016521) (lf 40134926016521)) (node (lf 532543) (lf 108862791794726) (lf 532543) (lf 532543)) (lf 16577781959) (lf 3228003)) (node (node (lf 29139004465171) (lf 1564714) (lf 29139004465171) (lf 29139004465171)) (node (lf 57729796874309) (lf 120960372670546) (lf 57729796874309) (lf 57729796874309)) (lf 16577880275) (lf 109962102112296)) (node (node (lf 4362346513) (lf 9127149576) (lf 4362346513) (lf 4362346513)) (node (lf 50033618214931) (lf 1044943972181082182) (lf 50033618214931) (lf 50033618214931)) (lf 14020102025499227553884) (lf 109961632350236)) (node (node (lf 31339638579221) (lf 101160438923276) (lf 31339638579221) (lf 31339638579221)) (lf 1126020867820175514) (lf 3162419) (lf 13825114190)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754091852234792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 118757188632596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778319) (lf 3195205)) (node (node (lf 9887580933094851559428) (lf 112163608494152) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1663171) (lf 107764085456946) (lf 1663171) (lf 1663171)) (lf 7315742763) (lf 3539313)) (node (node (lf 14429905047) (lf 15570821224) (lf 14429905047) (lf 14429905047)) (node (lf 972888033719779464) (lf 9002956955159259398182) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023667) (lf 102264245534736)) (node (node (lf 819750800901554310) (lf 828737105475076104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158293) (lf 8560280160873489334360) (lf 64327135158293) (lf 64327135158293)) (lf 3195139) (lf 13691633710))) (node (node (node (lf 1089541) (lf 105558753935400) (lf 1089541) (lf 1089541)) (node (lf 31339772813353) (lf 7969822183543728963604) (lf 31339772813353) (lf 31339772813353)) (lf 1925351) (lf 3490127)) (node (node (lf 13892968591) (lf 9298239996915272777818) (lf 13892968591) (lf 13892968591)) (node (lf 1630279) (lf 12348915768) (lf 1630279) (lf 1630279)) (lf 7584210991) (lf 9663963152)) (node (node (lf 10478164982626875818004) (lf 990900776048754758) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058123378647646346) (lf 972878680488017976) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16443580601) (lf 900799095143464976)) (node (node (lf 25841409253391) (lf 74774039101448) (lf 25841409253391) (lf 25841409253391)) (lf 119311441649815) (lf 3260685) (lf 119858981978166))) (node (node (node (lf 10134560903) (lf 918844286823890990) (lf 10134560903) (lf 10134560903)) (node (lf 1126004372998078618) (lf 8560235087493820203028) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443547845) (lf 3293529)) (node (node (lf 5570453523) (lf 118753631862796) (lf 5570453523) (lf 5570453523)) (node (lf 1646665) (lf 13556645962) (lf 1646665) (lf 1646665)) (lf 13577380161132323209296) (lf 13423108168)) (node (node (lf 1319055) (lf 74772159496200) (lf 1319055) (lf 1319055)) (node (lf 62127843434569) (lf 7969939303522319876164) (lf 62127843434569) (lf 62127843434569)) (lf 16980599003) (lf 900799095949033488)) (node (node (lf 92487031301390908245950482) (lf 13288128524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1794139) (lf 3211559) (lf 113263120072776))) (node (node (node (lf 9740205152083120300036) (lf 1080962874132299828) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1581247) (lf 120957419880486) (lf 1581247) (lf 1581247)) (lf 1908841) (lf 3178857)) (node (node (lf 10182981046450943836164) (lf 12819300408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729259970569) (lf 127557845188696) (lf 57729259970569) (lf 57729259970569)) (lf 16309182643) (lf 112163609141320)) (node (node (lf 1581217) (lf 108860778528776) (lf 1581217) (lf 1581217)) (node (lf 102158438020455122562727954) (lf 8560235114981610897478) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980549853) (lf 119857237147676)) (node (node (lf 1387139475112869908) (lf 945863679390810124) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 51133398294557) (lf 3506485) (lf 14630469716)))) (node (node (node (node (lf 1335429) (lf 112162266054696) (lf 1335429) (lf 1335429)) (node (lf 101717107859607) (lf 134150351650836) (lf 101717107859607) (lf 101717107859607)) (lf 14765719712) (lf 3342661)) (node (node (lf 1140973575) (lf 8043708267617806041160) (lf 1140973575) (lf 1140973575)) (node (lf 11953868501719538221060) (lf 120958225186866) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 137454927306954) (lf 3342709)) (node (node (lf 6107144219) (lf 16376127604) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 1098979471933243434) (lf 1663051) (lf 1663051)) (lf 16577880279) (lf 113259361976336)) (node (node (lf 8486322024707295297670) (lf 7969876220142187741192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 64327403610181) (lf 3285391) (lf 109963242962996))) (node (node (node (lf 1409392645) (lf 963880277192015912) (lf 1409392645) (lf 1409392645)) (node (lf 12416639157) (lf 7748515297854340235284) (lf 12416639157) (lf 12416639157)) (lf 1925283) (lf 3244369)) (node (node (lf 18143082815497) (lf 9127583752) (lf 18143082815497) (lf 18143082815497)) (node (lf 98531217821735768226848834) (lf 115461874925636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194319) (lf 810737552788455440)) (node (node (lf 10537361557) (lf 1044950569250971730) (lf 10537361557) (lf 10537361557)) (node (lf 14765629642) (lf 945857084065988664) (lf 14765629642) (lf 14765629642)) (lf 135256306679992) (lf 7084360451406527102992)) (node (node (lf 16040452263) (lf 9002956938666584981512) (lf 16040452263) (lf 16040452263)) (lf 1108004270019068054) (lf 3522833) (lf 13691732026))) (node (node (node (lf 13355835527) (lf 8043645206227906461748) (lf 13355835527) (lf 13355835527)) (node (lf 2072763) (lf 972858890620960788) (lf 2072763) (lf 2072763)) (lf 7047274535) (lf 3490139)) (node (node (lf 14161191059) (lf 882786897200971796) (lf 14161191059) (lf 14161191059)) (node (lf 40136939708425) (lf 134153975529546) (lf 40136939708425) (lf 40136939708425)) (lf 7852679251) (lf 1335380)) (node (node (lf 1564827) (lf 7231790284410349322248) (lf 1564827) (lf 1564827)) (node (lf 1513271052884099144) (lf 8117540277710028996676) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16846250203) (lf 981896878617214992)) (node (node (lf 133602945179827) (lf 14496235532) (lf 133602945179827) (lf 133602945179827)) (lf 121510733439179) (lf 3162411) (lf 131954818023496))) (node (node (node (lf 900799099506311300) (lf 864793388674187322) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581121) (lf 11945787434) (lf 1581121) (lf 1581121)) (lf 13282160193960349040712) (lf 3309929)) (node (node (lf 10182981059645553156100) (lf 13289119814) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 57730333745161) (lf 134155183489116) (lf 57730333745161) (lf 57730333745161)) (lf 68727329169461) (lf 1080973872671359048)) (node (node (lf 1368227) (lf 118756383326216) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 1044943972449714246) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056439) (lf 12482723880)) (node (node (lf 101716973740181) (lf 972892974139195404) (lf 101716973740181) (lf 101716973740181)) (lf 1567320846287716380) (lf 3359035) (lf 131956025983066))))) (node (node (node (node (node (lf 90117) (lf 864776895999770652) (lf 90117) (lf 90117)) (node (lf 16443187381) (lf 97866467393556) (lf 16443187381) (lf 16443187381)) (lf 121510733389981) (lf 3408193)) (node (node (lf 2885787659) (lf 927847081992372288) (lf 2885787659) (lf 2885787659)) (node (lf 1581241) (lf 14093533226) (lf 1581241) (lf 1581241)) (lf 15638257865) (lf 3309933)) (node (node (lf 810733704834072708) (lf 778320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502125705) (lf 7231952430489609371686) (lf 119310502125705) (lf 119310502125705)) (lf 16443662517) (lf 131955086876784)) (node (node (lf 30239321546759) (lf 6789149491433807593480) (lf 30239321546759) (lf 30239321546759)) (node (lf 64327403610195) (lf 127550597431376) (lf 64327403610195) (lf 64327403610195)) (lf 1958079) (lf 688168))) (node (node (node (lf 1597575) (lf 1080962874132037672) (lf 1597575) (lf 1597575)) (node (lf 7010591510958326464662) (lf 828743699055067156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 942187) (lf 3162443)) (node (node (lf 9731956871) (lf 113263388557390) (lf 9731956871) (lf 9731956871)) (node (lf 112713432342661) (lf 108863999754296) (lf 112713432342661) (lf 112713432342661)) (lf 1639378441600868458) (lf 3375485)) (node (node (lf 12550627467) (lf 891820484734795844) (lf 12550627467) (lf 12550627467)) (node (lf 120410416455883) (lf 8560172056890246201400) (lf 120410416455883) (lf 120410416455883)) (lf 16577896681) (lf 138548129792016)) (node (node (lf 1333096278779019272) (lf 7969885227341442498568) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 64327672045589) (lf 3178761) (lf 119858847760436))) (node (node (node (lf 13221666949) (lf 131955086458920) (lf 13221666949) (lf 13221666949)) (node (lf 32439015923739) (lf 9002893894868871446548) (lf 32439015923739) (lf 32439015923739)) (lf 7852597349) (lf 3277139)) (node (node (lf 9731956873) (lf 990866691188293640) (lf 9731956873) (lf 9731956873)) (node (lf 127008023109831) (lf 134153572876356) (lf 127008023109831) (lf 127008023109831)) (lf 16040911023) (lf 1335336)) (node (node (lf 14832345237) (lf 120953527591004) (lf 14832345237) (lf 14832345237)) (node (lf 100949364644900102929432590) (lf 891820483728162884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389615731) (lf 7379562399781945344016)) (node (node (lf 1974447) (lf 9932275724) (lf 1974447) (lf 1974447)) (lf 1549287205854937160) (lf 3391773) (lf 113262583201856))) (node (node (node (lf 1122313) (lf 7896107282434980642868) (lf 1122313) (lf 1122313)) (node (lf 2072757) (lf 97867675353126) (lf 2072757) (lf 2072757)) (lf 15638257831) (lf 3514795)) (node (node (lf 14161436819) (lf 81371108990996) (lf 14161436819) (lf 14161436819)) (node (lf 48933166964745) (lf 884816) (lf 48933166964745) (lf 48933166964745)) (lf 16846332147) (lf 89620666974236)) (node (node (lf 1318945) (lf 666607518889443336) (lf 1318945) (lf 1318945)) (node (lf 50033618231379) (lf 9003056050843736145988) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084845) (lf 98966515908636)) (node (node (lf 8929061900174174208146) (lf 828753594659684364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 138003542139035) (lf 3359023) (lf 14631403610)))) (node (node (node (node (lf 90119) (lf 9298122869240100470812) (lf 90119) (lf 90119)) (node (lf 31339772796967) (lf 111060607123476) (lf 31339772796967) (lf 31339772796967)) (lf 1135028616763637916) (lf 3522881)) (node (node (lf 111061010333835) (lf 8855401031261475225664) (lf 111061010333835) (lf 111061010333835)) (node (lf 680003) (lf 884778) (lf 680003) (lf 680003)) (lf 1080992019110461640) (lf 3457393)) (node (node (lf 14429642899) (lf 14496292952) (lf 14429642899) (lf 14429642899)) (node (lf 128106595131529) (lf 7969876236634862157862) (lf 128106595131529) (lf 128106595131529)) (lf 1135041812513980596) (lf 9664004112)) (node (node (lf 88859811120682653817520134) (lf 828737103596027912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995624981) (lf 9002984000946279481426) (lf 51132995624981) (lf 51132995624981)) (lf 8657969217) (lf 16912449576))) (node (node (node (lf 1335443) (lf 927843783054671912) (lf 1335443) (lf 1335443)) (node (lf 9076653868811560468630) (lf 8560090972305744085012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990885) (lf 3293515)) (node (node (lf 13892706443) (lf 1080983771027472474) (lf 13892706443) (lf 13892706443)) (node (lf 918844288368394372) (lf 118759604551736) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584211051) (lf 3359103)) (node (node (lf 1286173) (lf 990899676537126980) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456770) (lf 891813888537444408) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577798329) (lf 702640712344371216)) (node (node (lf 10994736874783047434250) (lf 945830694042075144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 103367511432038939215151126) (lf 3178765) (lf 109963377180726))) (node (node (node (lf 4764803079) (lf 131948912214056) (lf 4764803079) (lf 4764803079)) (node (lf 16845856947) (lf 972858889278717972) (lf 16845856947) (lf 16845856947)) (lf 7852564549) (lf 3178841)) (node (node (lf 1543675923) (lf 778252) (lf 1543675923) (lf 1543675923)) (node (lf 8486430125394151096454) (lf 118760544075846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856946281) (lf 12215148598)) (node (node (lf 86441664369572614215221262) (lf 747672307484426248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813011087502) (lf 1044942872669454404) (lf 113813011087502) (lf 113813011087502)) (lf 8255135803) (lf 7896071233846752313360)) (node (node (lf 131954281660560) (lf 11945787404) (lf 131954281660560) (lf 131954281660560)) (lf 1777879) (lf 3490079) (lf 131954281152576))) (node (node (node (lf 79791760605864921497911300) (lf 1080976072835465268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 516155) (lf 111061815083046) (lf 516155) (lf 516155)) (lf 16577781927) (lf 3260771)) (node (node (lf 46731190509587) (lf 778282) (lf 46731190509587) (lf 46731190509587)) (node (lf 44535120437257) (lf 127557442535506) (lf 44535120437257) (lf 44535120437257)) (lf 16577880243) (lf 1080966176089964602)) (node (node (lf 10805813393) (lf 97865662087176) (lf 10805813393) (lf 10805813393)) (node (lf 63228026183699) (lf 108858899562566) (lf 63228026183699) (lf 63228026183699)) (lf 139105067245789) (lf 13691486236)) (node (node (lf 64325255864371) (lf 945857082320945164) (lf 64325255864371) (lf 64325255864371)) (lf 1126020317460381850) (lf 3277107) (lf 117661569302606)))) (node (node (node (node (lf 1106053) (lf 837768490630152232) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 120956211920916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832836769) (lf 3227973)) (node (node (lf 1206973497100812292) (lf 981896882375311432) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1728707) (lf 108863597101106) (lf 1728707) (lf 1728707)) (lf 7181262891) (lf 3178869)) (node (node (lf 963870385950048390) (lf 15570108511) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1044945627757707400) (lf 945857082320945194) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023655) (lf 105562780467216)) (node (node (lf 1035927981531652258) (lf 7305793433487435923464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133264076869) (lf 9003056064037875679324) (lf 51133264076869) (lf 51133264076869)) (lf 3219847) (lf 11677630510))) (node (node (node (lf 872488965) (lf 112163608395816) (lf 872488965) (lf 872488965)) (node (lf 35737953558569) (lf 828743702544842772) (lf 35737953558569) (lf 35737953558569)) (lf 1990887) (lf 3539279)) (node (node (lf 1187857) (lf 74773166129160) (lf 1187857) (lf 1187857)) (node (lf 56630687948871) (lf 134152767569976) (lf 56630687948871) (lf 56630687948871)) (lf 7449731119) (lf 10939924496)) (node (node (lf 10478164982626875817996) (lf 108858899685446) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 1044936275599687736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443449529) (lf 927820693310341136)) (node (node (lf 11142328850567594852366) (lf 1098953083654373384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 135804116164807) (lf 3293453) (lf 138550679928886))) (node (node (node (lf 11208302727) (lf 900815588623450158) (lf 11208302727) (lf 11208302727)) (node (lf 1581243) (lf 945837292856688660) (lf 1581243) (lf 1581243)) (lf 134155989721284) (lf 3359067)) (node (node (lf 10134659219) (lf 7248535564) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453701) (lf 115462277578826) (lf 44535120453701) (lf 44535120453701)) (lf 16175194345) (lf 1671331)) (node (node (lf 1564833) (lf 972852292208394248) (lf 1564833) (lf 1564833)) (node (lf 44535523123217) (lf 8560235113882099269700) (lf 44535523123217) (lf 44535523123217)) (lf 16980598971) (lf 8043681215233716191248)) (node (node (lf 92487031319406406267060242) (lf 13556596748) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 104576584825608357357961290) (lf 3326247) (lf 13422461000))) (node (node (node (lf 110510650499207) (lf 7379562420672666271798) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564859) (lf 127554489745446) (lf 1564859) (lf 1564859)) (lf 62129454243913) (lf 3211625)) (node (node (lf 10182981059645553156114) (lf 12348809272) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 57730333810761) (lf 14496399448) (lf 57730333810761) (lf 57730333810761)) (lf 9224480056519836713138) (lf 927851485340483656)) (node (node (lf 319523) (lf 111059801817096) (lf 319523) (lf 319523)) (node (lf 102158438020456222074355730) (lf 9002956972751445442630) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 139105000128732) (lf 131951865233436)) (node (node (lf 11363716797751741530132) (lf 972885277557686284) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 68725718605853) (lf 3424567) (lf 16107044948)))) (node (node (node (node (lf 1597573) (lf 927840484519739432) (lf 1597573) (lf 1597573)) (node (lf 135802102669479) (lf 7231871355800711905300) (lf 135802102669479) (lf 135802102669479)) (lf 1802400) (lf 3162439)) (node (node (lf 3154255887) (lf 981894675970031688) (lf 3154255887) (lf 3154255887)) (node (lf 11953940559313576148996) (lf 127555295051826) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 68727060930667) (lf 3252619)) (node (node (lf 6107389979) (lf 16375513183) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519692063694914) (lf 7305793459875714990136) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577880247) (lf 9664364560)) (node (node (lf 31338833174537) (lf 8560172030501967134728) (lf 31338833174537) (lf 31338833174537)) (lf 48933972254741) (lf 3293443) (lf 13691682868))) (node (node (node (lf 4630618117) (lf 981894675969933352) (lf 4630618117) (lf 4630618117)) (node (lf 12953526455) (lf 7969876226739257507860) (lf 12953526455) (lf 12953526455)) (lf 1990819) (lf 3260753)) (node (node (lf 44531361882121) (lf 860288693024784392) (lf 44531361882121) (lf 44531361882121)) (node (lf 98530627489893313900199942) (lf 118760409858116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194287) (lf 864780748316999696)) (node (node (lf 121506572230805) (lf 115455969452114) (lf 121506572230805) (lf 121506572230805)) (node (lf 14765629636) (lf 9002956965054864048184) (lf 14765629636) (lf 14765629636)) (lf 135256306548920) (lf 7600869285471334072336)) (node (node (lf 16040452239) (lf 8560262102494514708488) (lf 16040452239) (lf 16040452239)) (lf 1108004270018969750) (lf 3178773) (lf 12482936890))) (node (node (node (lf 11208417415) (lf 8855301945472603127860) (lf 11208417415) (lf 11208417415)) (node (lf 1581237) (lf 9002983966861419020308) (lf 1581237) (lf 1581237)) (lf 6912794663) (lf 3539291)) (node (node (lf 12013723795) (lf 945837291984273428) (lf 12013723795) (lf 12013723795)) (node (lf 48933703852103) (lf 14093533264) (lf 48933703852103) (lf 48933703852103)) (lf 7852679219) (lf 14362632278)) (node (node (lf 1237135) (lf 7305577260705321746440) (lf 1237135) (lf 1237135)) (node (lf 1513254010252492816) (lf 972885278900027460) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16846250171) (lf 981863889644453904)) (node (node (lf 133603213631667) (lf 14764703756) (lf 133603213631667) (lf 133603213631667)) (lf 138003542139091) (lf 3195179) (lf 138551887888456))) (node (node (node (lf 900799099506311300) (lf 900825484228100160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1441187619047669792) (lf 12348489770) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 108807456308923179341512744) (lf 3178861)) (node (node (lf 810733704834072708) (lf 13288333382) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502125765) (lf 15570141288) (lf 119310502125765) (lf 119310502125765)) (lf 13724936101522781798484) (lf 13690896419)) (node (node (lf 1466531) (lf 120955406614536) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 9003056051943247773766) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056431) (lf 12885426216)) (node (node (lf 12148170901) (lf 1098993765584617484) (lf 12148170901) (lf 12148170901)) (lf 14832853197) (lf 3391803) (lf 138554572243056))))) (node (node (node (node (node (lf 155653) (lf 918844285615931420) (lf 155653) (lf 155653)) (node (lf 16443154581) (lf 101165002326036) (lf 16443154581) (lf 16443154581)) (lf 16980353229) (lf 3440961)) (node (node (lf 5033271307) (lf 981890277923520576) (lf 5033271307) (lf 5033271307)) (node (lf 565315) (lf 14496235562) (lf 565315) (lf 565315)) (lf 16175145189) (lf 3342701)) (node (node (lf 98966516703364) (lf 14094426194) (lf 98966516703364) (lf 98966516703364)) (node (lf 128106595147913) (lf 828753596270444582) (lf 128106595147913) (lf 128106595147913)) (lf 16980549861) (lf 1135026961187029059)) (node (node (lf 56628540153895) (lf 828737101985300488) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972369429) (lf 1099005860212703312) (lf 48933972369429) (lf 48933972369429)) (lf 137455464202430) (lf 14362001448))) (node (node (node (lf 1204363) (lf 1135006070465789992) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 909808493555695636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106994141370981130044981282) (lf 3195211)) (node (node (lf 11745239183) (lf 981897982155374670) (lf 11745239183) (lf 11745239183)) (node (lf 125907571875973) (lf 111063023042616) (lf 125907571875973) (lf 125907571875973)) (lf 1639378441399517284) (lf 3391869)) (node (node (lf 14698111115) (lf 909834883244310596) (lf 14698111115) (lf 14698111115)) (node (lf 129206509478091) (lf 9002893914660080746552) (lf 129206509478091) (lf 129206509478091)) (lf 16577896665) (lf 6641530507245635469328)) (node (node (lf 1333122668064743462) (lf 8560181037701221892104) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 64327135043605) (lf 3211529) (lf 131953475846196))) (node (node (node (lf 1105927) (lf 113255335444520) (lf 1105927) (lf 1105927)) (node (lf 11585104751532957909018) (lf 7748524305053594992660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7047258181) (lf 3293523)) (node (node (lf 10805715081) (lf 74774039224328) (lf 10805715081) (lf 10805715081)) (node (lf 118211393151111) (lf 111063962566726) (lf 118211393151111) (lf 118211393151111)) (lf 16040714415) (lf 11678277678)) (node (node (lf 990879889489084564) (lf 127550597431391) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 7969885260326791331908) (lf 131405532717255) (lf 131405532717255)) (lf 8389615707) (lf 918839886764048400)) (node (node (lf 1581201) (lf 828743699054886924) (lf 1581201) (lf 1581201)) (lf 189121973370952) (lf 3490077) (lf 12885590080))) (node (node (node (lf 22541129293831) (lf 8043681235024925491252) (lf 22541129293831) (lf 22541129293831)) (node (lf 2072733) (lf 101166210285606) (lf 2072733) (lf 2072733)) (lf 16040911047) (lf 3162467)) (node (node (lf 7748434236364146507923) (lf 12819152934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259986953) (lf 16375513168) (lf 57729259986953) (lf 57729259986953)) (lf 16443662547) (lf 1080953531236483100)) (node (node (lf 2214830097) (lf 9002677715489687502856) (lf 2214830097) (lf 2214830097)) (node (lf 50033483997203) (lf 945864778902536262) (lf 50033483997203) (lf 50033483997203)) (lf 68727329366109) (lf 102265050841116)) (node (node (lf 8929061901273685835922) (lf 1044926379994693644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 138003407790235) (lf 3457327) (lf 16107798640)))) (node (node (node (node (lf 155655) (lf 9298140883638609985564) (lf 155655) (lf 155655)) (node (lf 30239992635415) (lf 9932767252) (lf 30239992635415) (lf 30239992635415)) (lf 778331) (lf 3547567)) (node (node (lf 15944059559947) (lf 8855419045659984740416) (lf 15944059559947) (lf 15944059559947)) (node (lf 1614019) (lf 16375513130) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 3482023)) (node (node (lf 12282159239) (lf 14765514844) (lf 12282159239) (lf 12282159239)) (node (lf 128107668906121) (lf 9002893904764476096550) (lf 128107668906121) (lf 128107668906121)) (lf 2023543) (lf 95667175669776)) (node (node (lf 100617059360903) (lf 7969822176946659196936) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158341) (lf 8560280157574954451026) (lf 64327135158341) (lf 64327135158341)) (lf 3162371) (lf 98967723868206))) (node (node (node (lf 1597587) (lf 900825483422728232) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 7231952420594004721684) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3342667)) (node (node (lf 11745222791) (lf 981902372551442516) (lf 11745222791) (lf 11745222791)) (node (lf 1026930679425286276) (lf 120958627840056) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584211047) (lf 3383707)) (node (node (lf 15944730714125) (lf 1044942872669577284) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 909828287046959160) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577667257) (lf 810727101253877776)) (node (node (lf 10994736881380117200906) (lf 972852292208951304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 119311441748167) (lf 3195149) (lf 13691699254))) (node (node (node (lf 4765048839) (lf 1135026961187029032) (lf 4765048839) (lf 4765048839)) (node (lf 16845856923) (lf 1044916484390387732) (lf 16845856923) (lf 16845856923)) (lf 16443580645) (lf 3211609)) (node (node (lf 3422724115) (lf 108858027065356) (lf 3422724115) (lf 3422724115)) (node (lf 8486466154191170060422) (lf 127556637229126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722695761) (lf 12483584058)) (node (node (lf 1319067) (lf 828737101985054728) (lf 1319067) (lf 1319067)) (node (lf 130855776895118) (lf 107759387934788) (lf 130855776895118) (lf 130855776895118)) (lf 16980599027) (lf 8043645186436697161744)) (node (node (lf 1466419) (lf 12348489740) (lf 1466419) (lf 1466419)) (lf 14564384969) (lf 3522847) (lf 138551351017536))) (node (node (node (lf 9740205152082650513412) (lf 927840484922605620) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516151) (lf 11140726822) (lf 516151) (lf 516151)) (lf 15503777959) (lf 3309923)) (node (node (lf 46732801187861) (lf 12819251250) (lf 46732801187861) (lf 46732801187861)) (node (lf 57730333745221) (lf 14093746258) (lf 57730333745221) (lf 57730333745221)) (lf 16846315731) (lf 1080969474624847936)) (node (node (lf 1319069) (lf 101164197019656) (lf 1319069) (lf 1319069)) (node (lf 102158438020456222141603906) (lf 1098987168514834502) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599029) (lf 10469670940)) (node (node (lf 64324987412501) (lf 1044936275599491084) (lf 64324987412501) (lf 64324987412501)) (lf 1810525) (lf 3326259) (lf 119860592590926)))) (node (node (node (node (lf 1138821) (lf 864790088797028392) (lf 1138821) (lf 1138821)) (node (lf 101717107957927) (lf 127553281785876) (lf 101717107957927) (lf 101717107957927)) (lf 1802456) (lf 3260741)) (node (node (lf 1206980094170578948) (lf 1080976074177642568) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1613893) (lf 11946033202) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 3277173)) (node (node (lf 1946378251) (lf 1564780) (lf 1946378251) (lf 1946378251)) (node (lf 1044953874296258696) (lf 1044936275599491114) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2023639) (lf 109960827043856)) (node (node (lf 1035923583015338118) (lf 882780299124572168) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 64327672078421) (lf 3227907) (lf 100067638165556))) (node (node (node (lf 1409359877) (lf 927851479636181032) (lf 1409359877) (lf 1409359877)) (node (lf 35737953542185) (lf 9002839851673342902292) (lf 35737953542185) (lf 35737953542185)) (lf 1892515) (lf 3178833)) (node (node (lf 9346855575561) (lf 666607518017028104) (lf 9346855575561) (lf 9346855575561)) (node (lf 47834057990151) (lf 108864805060676) (lf 47834057990151) (lf 47834057990151)) (lf 16175194347) (lf 9664225296)) (node (node (lf 10478164980977407000588) (lf 111057922941002) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 121509793849541) (lf 101162318168120) (lf 121509793849541) (lf 121509793849541)) (lf 15638143161) (lf 79170474672144)) (node (node (lf 11142328850567594819598) (lf 7969939270536971042824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1108004270019068102) (lf 3326221) (lf 105565599039546))) (node (node (node (lf 13355786375) (lf 7379562419573154644020) (lf 13355786375) (lf 13355786375)) (node (lf 1532085) (lf 9002956945263654748180) (lf 1532085) (lf 1532085)) (lf 1892455) (lf 3391835)) (node (node (lf 10403094675) (lf 12819005460) (lf 10403094675) (lf 10403094675)) (node (lf 48933166964805) (lf 118760812511306) (lf 48933166964805) (lf 48933166964805)) (lf 16175186152) (lf 1671363)) (node (node (lf 1269911) (lf 1044909887320064008) (lf 1269911) (lf 1269911)) (node (lf 62127843434513) (lf 945863681135755332) (lf 62127843434513) (lf 62127843434513)) (lf 16846315739) (lf 9298059812248247402512)) (node (node (lf 102816619602099) (lf 655372) (lf 102816619602099) (lf 102816619602099)) (lf 104576584825608357357961242) (lf 3424553) (lf 117661166649416))) (node (node (node (lf 110510650499205) (lf 918844287360761910) (lf 110510650499205) (lf 110510650499205)) (node (lf 1564855) (lf 11140956198) (lf 1564855) (lf 1564855)) (lf 62129454243881) (lf 3228009)) (node (node (lf 10182981059645083369476) (lf 13154902084) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933703852041) (lf 134154915053656) (lf 48933703852041) (lf 48933703852041)) (lf 2007157) (lf 109956800512035)) (node (node (lf 352291) (lf 9127460872) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 8560262136579375169606) (lf 133605361377491) (lf 133605361377491)) (lf 1007727) (lf 12080021544)) (node (node (lf 1387172460663054356) (lf 1098986069003108364) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 68725718556701) (lf 3178809) (lf 16912449620)))) (node (node (node (node (lf 1138823) (lf 98961684070440) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 7748380189865518874644) (lf 100617327796375) (lf 100617327796375)) (lf 1769632) (lf 3211591)) (node (node (lf 5301739535) (lf 1135017065582329928) (lf 5301739535) (lf 5301739535)) (node (lf 97926681115941660810297348) (lf 11946262578) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930661) (lf 3449251)) (node (node (lf 12550643867) (lf 105015708942378) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 882806687403638840) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781975) (lf 117657408552976)) (node (node (lf 57728185999399) (lf 9002893888271801679880) (lf 57728185999399) (lf 57728185999399)) (lf 64327403610133) (lf 3318163) (lf 113261777895476))) (node (node (node (lf 4630683653) (lf 1080973869248479272) (lf 4630683653) (lf 4630683653)) (node (lf 12953526453) (lf 8117450179329202356244) (lf 12953526453) (lf 12953526453)) (lf 8929278100447367282850) (lf 3293521)) (node (node (lf 44532435656717) (lf 882780300131205128) (lf 44532435656717) (lf 44532435656717)) (node (lf 98531217785703672605851654) (lf 120959433146436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943823) (lf 900809545336029200)) (node (node (lf 14832345243) (lf 990910671653404760) (lf 14832345243) (lf 14832345243)) (node (lf 1695823) (lf 972878681830260792) (lf 1695823) (lf 1695823)) (lf 135255501242552) (lf 810727103401459728)) (node (node (lf 1071961176664227982) (lf 9002983960264349253640) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1108003719927611542) (lf 3277077) (lf 119859250413626))) (node (node (node (lf 13355901063) (lf 9298023803242437673012) (lf 13355901063) (lf 13355901063)) (node (lf 1581213) (lf 8560280123490093989908) (lf 1581213) (lf 1581213)) (lf 16040927463) (lf 3244381)) (node (node (lf 14161207443) (lf 972858889748545556) (lf 14161207443) (lf 14161207443)) (node (lf 57729796874311) (lf 14496235600) (lf 57729796874311) (lf 57729796874311)) (lf 7986896947) (lf 14362894422)) (node (node (lf 1564823) (lf 7453151213295266594824) (lf 1564823) (lf 1564823)) (node (lf 1513271052884099088) (lf 9002983993249698086980) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846119099) (lf 1134986279256752144)) (node (node (lf 6863008549520194945170) (lf 15570108428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 121510733439131) (lf 3260715) (lf 13826097230))) (node (node (node (lf 109960357789828) (lf 927853686309896256) (lf 109960357789828) (lf 109960357789828)) (node (lf 1441222253865320504) (lf 13288128554) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 13282128667113555558440) (lf 3195245)) (node (node (lf 85771907383428) (lf 13556768842) (lf 85771907383428) (lf 85771907383428)) (node (lf 128106595147973) (lf 134155988795496) (lf 128106595147973) (lf 128106595147973)) (lf 13724904574675183108148) (lf 13691543636)) (node (node (lf 1368103) (lf 127552476479496) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 1044950569250865232) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056383) (lf 13422362664)) (node (node (lf 16443154611) (lf 1098997064119549964) (lf 16443154611) (lf 16443154611)) (lf 16980353243) (lf 3506491) (lf 1134992876326158364))))) (node (node (node (node (node (lf 286725) (lf 900805693018800156) (lf 286725) (lf 286725)) (node (lf 1098979476296319124) (lf 107762072190996) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14832738461) (lf 3473729)) (node (node (lf 5033517067) (lf 1080969471202066496) (lf 5033517067) (lf 5033517067)) (node (lf 581699) (lf 14764703786) (lf 581699) (lf 581699)) (lf 15638241481) (lf 3285391)) (node (node (lf 5838921751) (lf 14093639762) (lf 5838921751) (lf 5838921751)) (node (lf 128107668906181) (lf 828753598149492774) (lf 128107668906181) (lf 128107668906181)) (lf 16980549813) (lf 1135039058432458864)) (node (node (lf 56628540137479) (lf 7231952413996934955016) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132995625029) (lf 134148204101712) (lf 51132995625029) (lf 51132995625029)) (lf 8658067569) (lf 14630469672))) (node (node (node (lf 1335435) (lf 900819985864507432) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 81369229508628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 3244363)) (node (node (lf 13892722831) (lf 131955086458964) (lf 13892722831) (lf 13892722831)) (node (lf 125907840311429) (lf 12348686392) (lf 125907840311429) (lf 125907840311429)) (lf 1639378441600868452) (lf 3416479)) (node (node (lf 14698373275) (lf 945863680263340100) (lf 14698373275) (lf 14698373275)) (node (lf 113813212455051) (lf 891813886658396216) (lf 113813212455051) (lf 113813212455051)) (lf 16577896633) (lf 7084252365015470014480)) (node (node (lf 1333122667058085896) (lf 891787500258377736) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 1761367) (lf 3227913) (lf 138550545711156))) (node (node (node (lf 1543577607) (lf 981897974504865832) (lf 1543577607) (lf 1543577607)) (node (lf 11585104751532957843482) (lf 7969885233938512265236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7852630117) (lf 3342675)) (node (node (lf 87970662170760) (lf 81370235961356) (lf 87970662170760) (lf 87970662170760)) (node (lf 8486466157489772093634) (lf 13288210502) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8855513644349823500462) (lf 11677491246)) (node (node (lf 270363) (lf 666607512983797768) (lf 270363) (lf 270363)) (node (lf 113813078204559) (lf 8560181070686570725444) (lf 113813078204559) (lf 113813078204559)) (lf 8389615675) (lf 7600923328666862616592)) (node (node (lf 1974465) (lf 11140382732) (lf 1974465) (lf 1974465)) (lf 189121973354568) (lf 3522845) (lf 117660629778496))) (node (node (node (lf 40133315338247) (lf 9298059832039456702516) (lf 40133315338247) (lf 40133315338247)) (node (lf 1135012671697354908) (lf 107763280150566) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16040911015) (lf 3195235)) (node (node (lf 1220629) (lf 11140849702) (lf 1220629) (lf 1220629)) (node (lf 48933703852101) (lf 118761349382226) (lf 48933703852101) (lf 48933703852101)) (lf 16443662515) (lf 105564055535656)) (node (node (lf 4362346525) (lf 91268592222216) (lf 4362346525) (lf 4362346525)) (node (lf 63228026216531) (lf 972886377069412422) (lf 63228026216531) (lf 63228026216531)) (lf 14020102025499227619420) (lf 105563585773596)) (node (node (lf 1482805) (lf 882806686598234124) (lf 1482805) (lf 1482805)) (lf 1126020867820241050) (lf 3506479) (lf 16913105020)))) (node (node (node (node (lf 155659) (lf 9298239962830412316700) (lf 155659) (lf 155659)) (node (lf 65424633258007) (lf 115458653700116) (lf 65424633258007) (lf 65424633258007)) (lf 778327) (lf 3178821)) (node (node (lf 15944059559941) (lf 927853686846767176) (lf 15944059559941) (lf 15944059559941)) (node (lf 1630403) (lf 101167015591986) (lf 1630403) (lf 1630403)) (lf 7315742795) (lf 3506545)) (node (node (lf 14429642887) (lf 14764728412) (lf 14429642887) (lf 14429642887)) (node (lf 1044953874296258756) (lf 891803991053746214) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7986667575) (lf 98965710602256)) (node (node (lf 127005875364007) (lf 8560117987306438590472) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 9003056058540317540434) (lf 46734814781461) (lf 46734814781461)) (lf 3187075) (lf 109962840309806))) (node (node (node (lf 7158066364012550996100) (lf 927847081589604392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558581) (lf 7748461254658811691028) (lf 35737953558581) (lf 35737953558581)) (lf 1876131) (lf 3359055)) (node (node (lf 13892706439) (lf 1135026961187029076) (lf 13892706439) (lf 13892706439)) (node (lf 1026932878448541828) (lf 127555697705016) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584211023) (lf 3473791)) (node (node (lf 51129237020685) (lf 107759388057668) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634004080183119200394) (lf 945857082321141816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443580633) (lf 864770297587630096)) (node (node (lf 1433647) (lf 1044909887320621064) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 3244301) (lf 12214501430))) (node (node (node (lf 9597689991) (lf 7379562416274619760686) (lf 9597689991) (lf 9597689991)) (node (lf 138001260109979) (lf 7969939277134040809492) (lf 138001260109979) (lf 138001260109979)) (lf 15638241477) (lf 3277145)) (node (node (lf 5570207763) (lf 115455096930316) (lf 5570207763) (lf 5570207763)) (node (lf 8486466157489704943750) (lf 134153707094086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577380161132323242064) (lf 12886237248)) (node (node (lf 1319063) (lf 891787497707765768) (lf 1319063) (lf 1319063)) (node (lf 130855776862350) (lf 1098986069003206724) (lf 130855776862350) (lf 130855776862350)) (lf 16980599019) (lf 918844284810625040)) (node (node (lf 32439284441139) (lf 13153894412) (lf 32439284441139) (lf 32439284441139)) (lf 1777865) (lf 3162407) (lf 13691846728))) (node (node (node (lf 9740205152083120300038) (lf 8855364995867386429492) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 516143) (lf 115459861659686) (lf 516143) (lf 516143)) (lf 9076870068535266164902) (lf 3342691)) (node (node (lf 10182836931262867980292) (lf 11946156082) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 48933166948361) (lf 134154512400466) (lf 48933166948361) (lf 48933166948361)) (lf 16846315699) (lf 112163608395811)) (node (node (lf 1319057) (lf 107761266884616) (lf 1319057) (lf 1319057)) (node (lf 102158438002440724053245970) (lf 7969939304621831503942) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599005) (lf 117658213859356)) (node (node (lf 64325255864341) (lf 107757508788236) (lf 64325255864341) (lf 64325255864341)) (lf 68725718605909) (lf 3424565) (lf 138552290541646)))) (node (node (node (node (lf 1204357) (lf 900818886352863272) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 9932996628) (lf 101717107957911) (lf 101717107957911)) (lf 14765719712) (lf 3293509)) (node (node (lf 1206980094371930116) (lf 927851480038883400) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11953940565910847266882) (lf 118759201898546) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16846250187) (lf 3309941)) (node (node (lf 3959660571) (lf 884831) (lf 3959660571) (lf 3959660571)) (node (lf 1044953874296242312) (lf 101162317971498) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023607) (lf 13691387920)) (node (node (lf 1035927981061849222) (lf 7748515291257270468616) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 51133264076821) (lf 3260675) (lf 105565196386356))) (node (node (node (lf 4630585349) (lf 109956800512040) (lf 4630585349) (lf 4630585349)) (node (lf 1405154423445291048) (lf 882786896194338836) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1990891) (lf 3211601)) (node (node (lf 44531361898509) (lf 12818907144) (lf 44531361898509) (lf 44531361898509)) (node (lf 56630687883271) (lf 13153992772) (lf 56630687883271) (lf 56630687883271)) (lf 16175194343) (lf 702640711203520528)) (node (node (lf 10478164982626875768844) (lf 972892974609006674) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13758972100) (lf 7969939296925250109496) (lf 13758972100) (lf 13758972100)) (lf 135256306680024) (lf 7379481334988652527632)) (node (node (lf 11745419407) (lf 8560235080896750436360) (lf 11745419407) (lf 11745419407)) (lf 972895731106496662) (lf 3490065) (lf 109963645616186))) (node (node (node (lf 11208351879) (lf 864790090139303988) (lf 11208351879) (lf 11208351879)) (node (lf 1532061) (lf 8560262109091584475156) (lf 1532061) (lf 1532061)) (lf 7047274567) (lf 3473755)) (node (node (lf 12013707411) (lf 9932890132) (lf 12013707411) (lf 12013707411)) (node (lf 57729259987013) (lf 127556905664586) (lf 57729259987013) (lf 57729259987013)) (lf 1990771) (lf 13825761358)) (node (node (lf 1269903) (lf 81372987424776) (lf 1269903) (lf 1269903)) (node (lf 62127843385361) (lf 9002956971651933814852) (lf 62127843385361) (lf 62127843385361)) (lf 16846315707) (lf 112159850397712)) (node (node (lf 100617462112403) (lf 14093533196) (lf 100617462112403) (lf 100617462112403)) (lf 104576584825608357357895706) (lf 3457321) (lf 119860189937736))) (node (node (node (lf 79174032212100) (lf 900819986669961270) (lf 79174032212100) (lf 79174032212100)) (node (lf 1564847) (lf 134151559610406) (lf 1564847) (lf 1564847)) (lf 62129453998121) (lf 3260777)) (node (node (lf 83418980840616371454885892) (lf 13154115652) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 57729796874249) (lf 127558113624156) (lf 57729796874249) (lf 57729796874249)) (lf 68727329415253) (lf 981894680869027912)) (node (node (lf 417827) (lf 115457848393736) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 9002983994349209714758) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 115457138689183988937637950) (lf 12214255656)) (node (node (lf 12416622771) (lf 108857020432396) (lf 12416622771) (lf 12416622771)) (lf 1567320846287716436) (lf 3309881) (lf 119861129461846)))) (node (node (node (node (lf 1204359) (lf 963869282075574312) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 7969741118750436147220) (lf 135801968418983) (lf 135801968418983)) (lf 876645) (lf 3227975)) (node (node (lf 5301985295) (lf 8043744296414825070664) (lf 5301985295) (lf 5301985295)) (node (lf 11953940565910645915652) (lf 134152364916786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429788193594314408036) (lf 3187075)) (node (node (lf 14698127515) (lf 105015709139000) (lf 14698127515) (lf 14698127515)) (node (lf 12175328513094792527882) (lf 7748515317645549535288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577781943) (lf 119856431841296)) (node (node (lf 57727112241161) (lf 891787498379329544) (lf 57727112241161) (lf 57727112241161)) (lf 64327672045637) (lf 3326211) (lf 12080283700))) (node (node (node (lf 10000343173) (lf 1135017065582231592) (lf 10000343173) (lf 10000343173)) (node (lf 105565532897460) (lf 8560172037099036901396) (lf 105565532897460) (lf 105565532897460)) (lf 1876069) (lf 3162451)) (node (node (lf 10035389081661512728588) (lf 891787499385962504) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 98531217821732469624815622) (lf 127556503011396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791) (lf 112161125957648)) (node (node (lf 10805813397) (lf 1044953867785855064) (lf 10805813397) (lf 10805813397)) (node (lf 44535523139655) (lf 9003002001051137835064) (lf 44535523139655) (lf 44535523139655)) (lf 134155989614776) (lf 8855247882485865283600)) (node (node (lf 1581231) (lf 1044909887589253128) (lf 1581231) (lf 1581231)) (lf 1777753) (lf 3293461) (lf 109964048269376))) (node (node (node (lf 13356032135) (lf 918844287226544180) (lf 13356032135) (lf 13356032135)) (node (lf 2072769) (lf 9003056024455457079316) (lf 2072769) (lf 2072769)) (lf 16577798375) (lf 3277149)) (node (node (lf 12013756563) (lf 990873288258060308) (lf 12013756563) (lf 12013756563)) (node (lf 44535120453641) (lf 14764703824) (lf 44535120453641) (lf 44535120453641)) (lf 7718199347) (lf 14631067738)) (node (node (lf 1564815) (lf 7748299118475156291592) (lf 1564815) (lf 1564815)) (node (lf 1513271052884049936) (lf 8560280149878373056580) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 9298289549712696230074) (lf 10469310492)) (node (node (lf 8929061901273753084066) (lf 884748) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 138003542139083) (lf 3309867) (lf 1671252))) (node (node (node (lf 109960827576454) (lf 112163071623232) (lf 109960827576454) (lf 109960827576454)) (node (lf 11806492703664705568800) (lf 13556596778) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13282160193960214593576) (lf 3244397)) (node (node (lf 98966516703378) (lf 655423) (lf 98966516703378) (lf 98966516703378)) (node (lf 110514274869385) (lf 16375513196) (lf 110514274869385) (lf 110514274869385)) (lf 112434676543674628493180980) (lf 13691805780)) (node (node (lf 30239724216359) (lf 9127690248) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 1044953867785797712) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023663) (lf 1671208)) (node (node (lf 134702322573461) (lf 91269397528596) (lf 134702322573461) (lf 134702322573461)) (lf 14832853149) (lf 3350935) (lf 7084360458003596869660))))))
set_option maxRecDepth 524288 in
private def p19789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e630685b88297198c0a545c58cc61712318c6630c6117fe33186588b6f198c2db40118bfe00422dac5ff0b6917b62ff85ec8b3719842cd46518cc2194231ec6610c7916ce33085b28c8b198432246878d1a1a2a2f2c68d0bc9175e34685d68bdf1a742f7466f8d4e1a9232ac6a70ca917ee35385fa8cd71ab4335459f8d5a167a329c6ad0ca517e635685f88cdb1a1c34a465f8d0e197a327c6870c9d197634d865c8c731a6c31c46278d36189a2d7c69b0b5d1936350864c8c6f1a8431b46658d3e19922c6c69f0b1918fe34f863e8aef1abc2bb466b8d5615da212c66b084919a633484248ccf199c21246658cca10922e6c66f0849172e33684248297172c0a545c98b9a052a2cfc5c9029500462cf80108b37166c00845978b2e00422cac595002116462c880108b1b16340084c5786760cc262ac043055d09161358244848f09ac12343d5881a0f521d5c40f07550d0e2088342863b0a2418e432185120c8218dc28906350dc61458370855b0a341564c3982f230e2620c29318812fa62368be8982b124c60a4bbd850a2ef25eec26b17b92f561438bd498a7113c2e941bd84ee06f2154c28d05510cce1488332865b0a44196422584ea0892114c275045108ae13a822a86ef0a4c1bb425184e609420cbc179032d064e0bc8192833305e40cc41dd82f607720f0c17b03c10dfe149837e86f30a4c1bc419182f20642166c28f0599088e13a8222844f09d411341e582f607920efc17b03bd078e0bd81e2859f0a3c16742cb851e0b2a163c28f058d0b2614782c8865f0a44197433185220cc21bec29306f92c261478b0897af05ec5eb44a382f2128a628c0431749313e34984fc989b050c0404c4b954231261d28ab298631334553419588da06522eac69d0ba917ce34e85f2961b13f414e86170d2d28860668b0c943b28745104b518b7e1a5a585c46b08c614e2584c05f08da0b3a054c0ad015200ba14ec2850539293e44584d49473293c1c1839d073228e2527ca4f07220e3451d4a4f949e0e945a84a1f98621df21bdc29306f5286e50d8b0b074a287a50dc39d0732286a50ecc49143a0e945844c4987220e3450d4c4782ce311608b813096a70e941c88b528b8f18342e3488d8236152c1b183d4855b0104156488b896e12d421e4887910e222c1b1888c981f00fc03b4b578bd2183a588ca4316ba0e145ab4b0d850a00f407a8c0f05390dee278837a94432884588838f16190dee071837a988712440418425035619bc2f0c5ff0bc1310606c837c987f30dc61c4c3d807e03f461dc01f00ed30e60298196986f11ac233858483a305dc0e84c35852603641bd4c3385260dea618c7ab04661efa617c6790b5319842d44c2d82f2118c0c94c2b813606d2614c425031616843374c27983e06b2612c4c3097e10f2611c3a907850a661428298835b05d404181ac984312440ba8083180206b460fcbb50b5530762bc853c9837161c2b34c1984e6138c2738250982f00ec6094c1582ea021c0d64c1388920a7a2ecc44909220a140ba8083007606b42ec829e8c2f198430b45bf8cc216fa608c4d30b09303e30c85c18bfe1702606c4310866157a5ccc46d1731302e0768130981315f42bd8579031e08ac0ad81bc980f029c1a64c058b1209fa601c28508920a6a600c08317a12ffe26d839d019a03d40e885e90b752ff62a6858497f714ac2c24bf9873a03d25fbc087035517a634f85e897eb05c420e4bf3814e031a5f8caa10336299a5c3cac1088e2b0a5a6cbf1169a112c5c34bf1888e11245a7421184da08425f7c5a50c212fb601b829a97d70a3c02c80b1059d06560bc805f037206525f4c21517312f9e30085e38d5a178a5f2c15302be031a2e1c6a70b851a26268862f8d1218ba2a6c54f0a9a10f25f1c17903292e660bc8b988657125c197832b004e155421e40bf829202fa5f0c11907ad2f7e258817f03690aae05882aa97bb152c08d824497b709cc2ad84b50b092f66139855d0b092f5e27880e303c12f3e2128bcf09492f5622d804d057d169635085a4884310842504bd38aca12925e8c0330176024a5e7c67b0d3e19925e6c565074613fa5e5c4cd1793123c2504bc7892212825e2c29b094a2f06309867f8d3619fa2eccbc10bb12f0e33d84a08c47188c5e0c69f0c1d2efe00e801500f52ef6225803d074a0a7a07bc391019e03da5ddc52102220ee22dec6870b792ee6311869f0b552ede2918584812f04bc04b4105861a01fa07fc55107cd0206082801701fd01fe040801300fd129e29485848947118c10c805b032d107e253841f094503ee5d880fa8ba70a3418382ac800f001c00285d2976303540698160855713141a64009851a0aaa001c00900062ec22e9c4db03a116862d085d297532ea42ec46898d5a1a2230dc69f0c450abe14682ae8b1f163c30d4ba5851a2e925dac69f0bb1190e30e86248b3316643214bb380120004339c4570579164e2c986728bd716642f549ef806600dc4f7461d8b2618725d8c48f063d2ebe14682ac975b16742ef4bab8c462ea634f867a974f161c26845d18d4217425d2c451055d18ae01989d48b3b16743154ba3939e113c4ee45cf8d3e173a5d0c45908f92e7e0b58144973b042c087802e97370434084802e9733017c0cb428184d20a025cbcb95172e00cc4e14b9792ae2e5601a80391291) (ReplayFast.packedGroup 6 0x10a41458d0503ce07bc0f081e30b42191c1b78371074e0f441668331189e17861208aa3158a08545348a7d0df611646a045a1848208242f085a1185235a410a8ab119f229ea6b4c24114ea33e45304d6586de0e9c1668ac69a0b033c6b28d050d2d359621f8d6389b213f2627c2e511212726627828b09b227246b18d649acf08540cb4d6589b21a6427e4d63851613644e480cf0b8133060fb81e09853116466049c983ce07bc0f089df139a082410a89c7139205cc22c819f009212446144c4f989e35860f689ca989f13640678d61033e271c4e58197041207442f48c4e9ac320dc17b89d49abf26045728d5d85ee22426adc21503c12e8e21584270062005c0098a151ab62bf45788031002e004c57d842b084e2e8c067828b12fa35740f381ed03de2a6c55781e103c608541208a73151205cc0248491010632d40d64d5d92fa13640678d5f06de18fc349869b15ee104c57080bb1aba1d5c5668bf30595357e1d382cd159a357457045c18b8203d26aec2df1121356e1df83611ab60b341d38bbb15fa033c26c836f0c8e170407a81e703da078454d4d5b959a2244171897c81c314840704d59858e0b3c02a8316830b08141398271028635620c1c173030606145f0459f98f2167c3004ca582ce32926abc0d11aad35662b882669aaf137c1b84d55892212926a9c2d100fd354614f8bc1094132fe139827503f632fa6a7c38d09f9353613b827103952ece24886948c8701ac617847a80070cfc00186431765352e22b847a9a63190c18f48e591ca34c466f85831a9309dc1388be509aa072a6a3c27704e22f940e54d4589ca30ca684c0cd019e23b468489049a870e9c6194d4189262fdc60a4d3f9222111447a4d3d828603f269dc0d10b193386670881094430e945104d398026007c0804d3784e609d413b8191003e079421981929a6b040c699c2650a151676041809288fb167423e4d319a4a2392697c03511a934b606681ed1a1e2d4434e4d0f888607b46874d2b86de18862cc86209a53104404f814a9a4f18742c84d0f89b6343a692c27504ee30b2691c4890a6d348617f82ac9a3f328c0984d1d889e315215cc4570571346e26684a09a330eb468bc0550599345604384930641344e0428bd09a23021404a4d0f873a13f2686c3071a17113c1544d0984e609d4683c0e309e20792629c04318a534162df80f49a0703d4680cb5109f933fe27381de99fb327404a4cfb8106025267cc491035933de22882ac99eb0eb461a4cf388c20b32678c4df01a20dba677c0d9020133b62288ceb86120ab2674c5610256099a672c30b19c9339e26d84fc99cb113c1564ce389ca3102670c77504661e5a66fc27504ee3376029819099b709ac2a3866a89d713bc27545698a8e15a266cc58d0b7603d266bc15507d5326e04f8c9a99ab0284051802e98b7316c13f4cd3822e151c1224cd182e2106a667c51f045533360b68418999705bc20e42138a1e041c10941d7973600bc0eb822681c304441de40dd81c203740b04cc98a8a0fbc60d4cc7898a02c41a74211820e0842662c13f1761330e02181008bf717ec3014cb399660a6a605c11907e2302a05fc1650b6e171405f4cc18092062a65fc0d703b932f608883ba8423143c1084cbb8b8a17f21ebc3d70bfe17f2333c11907a916762c9866686830d0c1a084570b3a0c8265cc093196f16d430c4cb58b36177a659c47d1963164c3084caf807e0402656c03f17da00ba655c041001132a65d88100994f101420d43d386c60f4a652c2810266328e2e2860899430c641554c9f89ca30d22dcc47700d216e264ec5b50d09326e259834089d713ac2c241b3896606ca2cec59d0b95326602a8078992f11445d74c958b120a042b48c938cde180a648c5930cf9323e18c8340991b101462e4c8b973608a2644c09f0685321e04e834305ca1342642c4b118ce317c2674c838b8e1aa208dc11b0a96091a640c46318ff014c5f140bf817e04ca63ec4bb09a931ee2318be298f316241404c77895e0d0263ac069018131ce14a833a98e311b41664c6f82ae031a636c11907e615141eb4c6b86460aaa634c16d080e106a633c16718cb162c1404c6387fe106a62dc5b70c1110262048c5a98c31a1c2684c5f8c161a4262ec16f0835316e0b6841a98b304642a28c4386c60f5261fc1c500fd30ae25981b49827118c61c45b9818216e42684c058a8a0f525ffc16d08392fe624881ad17ef17842e64bed809e01440b04be18b36172a2dcc5b90d212f4e25c834e961b112c5864bcd897213525e2c2c107752c464ab83911301223607184f103c51abe009801f02051ab62b384470ad11aae0ba8c428d4f0a145e246a582f230fa350c17717fd1a7e51c8b108d3b00d45fc40978072025a34dc44717991a562238bd28d1b1034446468b84de30aa339c2691809198e1428c128cc30a145f6465989262fda306c40d17c10cae1438672857f0a4419541b384de06ca0d5c17503550ae614382b884db0a1c15f421384da084a0c5c173031506260b98188836b09bc0da431f85120c7a0e9c17703a509fe134827e84fb09a413e427b84d209ea14dc28505350a5e1428296853f0a1414f436f85160dba15dc28705750af614382bc86db0a2c1b6437385160dca1ebc40d07ad0d06208834087a710341e945c98c1a1722305c60d0c15)) (q (ReplayFast.packedGroup 6 0x1f209ac135028e04da6dac05b032d36ce550896d05d62a9a567c1ed14012a4e5678a0903da2a4a6d8c88d0455100620085729b5f36bc6d882f505ce25ba6d8cab705de25d26d7c97915ba0bac55d4dad824e09426d5c05f17c50dc61b889809b2f25d46cb8ab6876301741d882cc9b5309240f14da58af636926d3ca3f16d2297a6d2c4050ae5368e00a801d00f9368602980510455367e57281eb152936565508d9512d936760f68a629b370b545634d99828633326cbc2d9158d365616c8aa29b27035c0f04d2981ba0dfa5f7cbef0cc1346e02a82ca8b7716ec14d4c8786ae321a07bc39101ed1a9e22486a68d1705a434544fb888e13ea66fc4411a3532162c58c848d4b337c35246a183da1a825e5c441179531e61378d2898b30fc462c4bdf84de2f7a631c16d18c5305e0b38c78850b0a1460b465982ea1962587c45708b22c3a6c8c2dd05d22ad26c7ca7713fe0e945334d8d810612440d54d8b87b20cc26c4c32701560d2a65ec5211979361e22e845f0b09047e08f83e696e32dc417b82dd13412dc65b882df136d2d166c382eb05be2d126c3c9a305a626626bfc49506652f9e02c81608d1709ec5f3868a96d30e7c1d28a5c968f361c6bf8b6905ca2d1a6bfcd871afe265416e899a9b0f36245b48d87168d36266bf89929b0f2da417b8b429b0b08e40c94d8395c20b7c5664b47968e2d2a5b4c2eb16d1360616b82e9158d2da617882d916d12d1e17b82df168d35fe6bf89af05ae267a6bfc2e905a6269236ec4eb03c51b6e36d86dd087919760b381690e11190632e86409afb1d9c3e280ed0f2d321e257809d0c12181c2db86310d0e321c0604d7b897a10f26bcc3fb0646106c0a6815107d215ec1a64343813a0d542578342811302241f083309aef15ec2b94d7582d62fca6b9c4db03a135c600b8bae9adf0b4403e4d6d872213f26b3c21503c2007c6b34d6b8082324a6b4c283047d3596338847889f7159427d4d638c3216d42ce4d5f8506072a6aec1e7010132de19f82bc812b32dc04a4d51867e19ec30d85e09a8300fc61d81009a4f050c682c2010101062622c8049033e0622001c2dd000531c66388094996300fc649c05300f92e8e06b81e28b27164c23c466389ce035c0ff81e288b733ec65b8662857b013422d82bc81ef13645d180f698e304ac0404c6f802e0de22e0c5c10c3130a627381e297f303d45d1cb5109fd06ce04f81b2962308a40ef464d8c9a184256cc0cf09b22f82562c5af0b4d29f62c584af02d20d544e4c6ef04fd1bd62c5827c8ddf318430346ab9926159a34dc215047d1a5e06c83788d270154164466988923542313c05f18e116ee658847a884b053463743a7891612e45fd437192d607b44ab40f1808203c44c042a788c20b2a078c3710722136406782a70082005c14580f1086611544bf84470cd20e9c1b786410b3218fc31386930d3625ec19a897512e6123c2f08425067e05cc4b8846d12cd0e9e1c884d9019e0a8c020803100260e9c2dd86930d2e186c2df80f7025e25ec19a86aa8b770e9c15180410062004c34d80f512f616ec19a861b0d5725d44b985e1067a0cfc16489708cd3111c0f381ed12d6078c120896902ea2fe2078c04101e225fa15bc681083d03c622383710722136406782a705460104018801305161aac078897b066a25d44b980850dde178431686290c36189c2da85990cf6024c1b784a1074e0d5c16686f512e2004415b866881e30e44067812f0d2a1a0c2df80f08ddf0cf419f82cb12e11aae020849112d10a9e15383708b4314dc23fc57f09a90dc6020804312ad0cb61e7841c854f003c1548041054e0c1c19689bd070a1f7a196c3910fbd0a9e06782a707220cb4320867f008225fc4be8371099a25d21b8c041002a229c4be844312fe25d426a84b9096a0cbc5e58972865b01044bf897d09b20054009836f06e20e9c1e88975099a229c26a84b908fe0cb44b9447f897212dc16788a3067e25c2153c04113010a9626f86aa801f0104021829508a20a9c152844f0b422c4400980150062003c23f839113c111fe00980150062003c1c5839115fa2bfc57c8919085210fc213847f15b20cc41ef89c90342067c55986ef14ed272657282f7106511fe23f85b50d0a2f2c572447f810a2f445724365810a024a007ca1512ae10fc21389c306ca285c50c8429084e0e245058a1306620cbc1ef83d113921364213800f08fd272646a81a1033e28144ff86ef832e2f8c323c1b904361612007c33d0ce219e42c7863f0b661bec50482cd074e28341b9800f17a111fe21f8a0d05ee133423f4365942e0d9430d867b179628321b2c48f010a0a2c2f08321067a0d8c1b282cb1412115c172804b04da1bbc69345a1974616844ab8d5d1419178604286468b43109c0188017002a004c6af85a112fe25d42668891114e0b7426a897109720b2a2d0c42b087e109c4e485a109b2033c21f84271aba29f40f685e10c8a313c6b24a7d9aba2a5237dc45705ca012c15e4647891e0c7a2f0c6971ac5168621385a10342067c2f08ab11ace29d22f0c19f03421364067842b085210fc2138d5d0df617840f18647042a2a9a37dc42b084e07840cb864783ee29922f0c19f0342313c14586470bbe19141b78371074e0f4416683310bc1191e1208cf91ad2085453d45a1884e10fc26c80cf0856) (q (ReplayFast.packedGroup 6 0x18dc208835b0176232a463c8cf118e233467a88d091cf10fc33088b88577246c32088e700aa011448b8411081e23ac307858f057623ea475cc030076232a473c9171d06239c3078c03006201da473c63f11ce0e341b648e79d06303c48b8e830822241c46b8bbd0c2218dc1ac88cb099217a45da842711d6363467c81af0482072c63f825b0506239c44688f311de07bc066820b1ae53a162068e849d0702cc2158411081e3a0c1cc83a5071a245c1ad86350c6e163c3088c0300020aec47d88d7120e3a2e67a890a9d0702cc21f8e8286db103420784d906d93a0e208835b1cca0a5a320ce8311ed0fde206840f09b20e241fb864106d93a2672480fc87ef10342b2838907ed3a0e16882eb05ce0b4c48b890b1d0622e2743c01f18653a0e74188fa9d0b15941fb4e83884e345c1d68907081a103c1c684d906da166430a82851195192e31f864a86371044206848f06353a0617f807c8573104420782b8863b021418e435d882218ec1ae80b300f5223e44a8bcd111d074626f81d09cff123c190406b806601aa079c09f01e525560ba89549cfb14042828a529cf709d428b85849cf31214240843c81ef04bc07b4e7780d21c3a28ec51d077539d61718a929ce7281c0f68a909ce313ac0ef44e989da13a42c24e6f87122ae2736c38d15d139ae1cf83a5142539a62318196839f073c65d4e6782ca1c5a732c6390c25398e27184e10b0931d60b4835318e930ae04f8c2a8b87170c301827a9cc3144c288843c98b705a462d4bb986ca2ee42f04c5b98b6030272fc483090e15326b0cd6113852b3e5678a789cbb140429b40718a2a0eea037c071000201ba72dc3cf08293966258809b0b71395e2278bae9cab10c421b837d003e0b2a729c2c71bf2394623485849c9f05e40de486186ae0d544304e4d880e3332725c0590591321e0b48280836b05a42c58c87050103ce2598c9b01e606d252fca5f16c537be21a8dee9c2b010c0044db1895e0d4426848718af61352436c111197a2eec2368db081f31214240854c81e718c42f3400581f20014079473d90e2215c39e8a7d10d9376e230830509150a3e1478e4a964f2c9c70a8b2305a62ca26ddc51b1bb532262598c889b5714846dd446d88da36aa69ac2051a6916e61ab85b89c97119421e4d639ac60a6a724c017003e01f2723c45d089e122a722c1a90baa1812721c019004201f2720c45d098d38fe34f8a3907360e0452a4e2d88ca0d1468d4b8f80a6259252fcb8f071e297a5fbcbf71c5a28625fbc38d074a283a5f9c03d14192df600482a9002e10ac0078c3316e32dc45be8b6505ca26aa538c16f17e525ee538897a88cf119c0c9495589262fdc32c494b92aa06744a54e3d956225fc0cd8a749c67300460f8d8c98bf38cc4bf40a5814a031a267c4cf18c90a7e1cf829e899f317c2674e3b833629da71cc9dd033e271a538caf7033e29c271bcae914260e4457c4e3587022bba535cad7033e29aa719ca75033e2bea51aca2d146a0e345174e318cda1772717ce2f12fa259c0ce896c9c5f38bc0d0819b14e538be532819f155d26e6224844515f525962338be292bf257c1d2838f1675257e5928391163d25664dc895912be0e344b249b99c5e0e941c789b89c5f26741c889969c5b0e3c5774e2b957e299c0cf896e9c5319b426c84fe9c4f2ae45038391158538965538e2392ea066c5364e1d96662c140cf898a908738744ba484190860d444204e21963a262c1788b32943b21d44488a1d10a1387e544819f14c13876570819f14d9386e1c083991371386601e83a51619380e2788e0298cf11245c346ef8b161bbc6334e17822e329270acb2705d20b7458d4e1381ba0de2708c1670ed1133e2c584ce9c1f035c07e4e0d86460d2a705cc5f18c938260a7815b018d381e2a2811907e60f5265dcbdd1976302a702c4050675380e071837c9c030ff42b94dff81ce081a6e5c2551b9536e66dc841c9bfb25e416f8aca96ff162c13f4b7588ca0b3a5b3ca1703da2a724ddc0a7069526b64d689bb05ee0b744d149bb93760b7c5ba49ad935a2d9c1728b7e9bf72d144d68b4905b22d9a6fcc465058d37de0b784189beb109c21484c69be712541974ddd80b20b2a434c02501f9130e1a8886881c315fc08884c301c20a3c612817902f608aa261c4bf098615fc1498ddd184a05e41154d599ab20c3a6f8c45d091537be01082ca9bdb37341b882df152537ae2198437098d37a60a783b89bcb089c112810d17c5076e2bd857f03b637941154c8387ea320a6f3c3cf199537960aa82509af705e40bd822494a713046bd4a4194a60e045204de3880e31726f0c3b9076a043c1654ddf85260a3c1da4ddd82f60a4c278843c9bb707641134a9783da2a5a50ec17f143936f61dd8dbd0769376661983ea9baf151408c8c838ace320c0984b2796662c9c16b8b1c9bab04441154dd382e2329a6e8cdc715260b941b843ab820e0eaa6dfc57f1b7d373e11d85389b8f28546e38afc9b9b2b9450681ed1529372e0f282069b9301541a54dc783da2a6a6e2c2d3157d370e0a683e69b8336045704dbf879e14da6dec10b06f936066c08ab68cd7037c0b045638ac619aa6ddc11104512e0e1e5853c96d7007c03c49b193622e0c1728b6a90df0d4c4374db9829e0eea339c1670ce536de32a8602828f03741be4137861a) (ReplayFast.packedGroup 6 0x1fc46bc87de85771aa4305828080f30aec6bc807906b50b0e2308d16857701e41ae4297861e127c18a407980f205441e5841c852719ec5e3428f88a20aa203cc3cb05260a5c161857f00f2139431e40798afe377c25e82931b7a0b04162834500f211445d78019051d01e625c8293081a01e4529844d05760dd418d837311410b0e14b8293069a0d3c1e082c105860b1418e8079078a113431d837586ea24a4179892c878b0a4c148840d087a125c1928ccb083a18e40a98bb709a901e6206801900f21bda18ec29108a22ebc15480190b310aee497894107360e044718c4112750a5e14b834d069e0c8c16082bb05520c721e0ce6309ca0f1218ec34f058a0b0c160834d06520c8c148829307820c7421e8869078b13840ae83b8863b00643788079999601e433e42bb8526114422684d505760c74494892d05e613343ec431d8526114415d844d06ea223c2668415127e0f641c08938857724bc4a08381072624ec1ec8942852f0aec14b831d07830f6420a4373899a24b214bc293057613942bf8ddf097a130414b843c863b0a4c228844d063a0c6c4928929125a0bcc2668e8286370dd41b9831b11f90dd617482e7127d0dce31286370782244a18ec293089a114421f8935125e2514174831d11a50aee2bf86790cbd0a5e31a84b90afe2f146bc87030de2332c1ab86be8527246c15d8297083e0a4c1e28415083a0fec0a887f906ea1fac1b9834d0696188c160870086eb1fe420f841d02a605440a78293082a0fec1e282bb0dfe1bf43ac88690afe294c1ba83b890d315542c2834d0a320ca421e47f9883e0a4c20a87ed87f610443ee4759886610d41618758878b107c149841507f60d6a1b9cc5505520dcc1e282fd06951fae1b987ea878b24fc1ce88e086e70c8c157804306e60f141ec87ed073a0e4449b47ed91ba0e0c46d4121824200ba3f5c7eb07320e541c1892b07b2249a3f5c929071a0e7c49b83d91279188e311893e8eb3294c1a4834f0652056c28e843c8e0312e46f8467d8cfa24a417588c08cfb0bd417388bc8cf315ec1a28cd70771197e1db83b502b615fc1a7429385260d72320c41d0a2a37a2149c515083e0a4c31ec3b90c6b053c20e440f994609fa149c35d083e0a4c208840d081e0b043f6440f8822103420e814f02a20eec2bf834f0fd90a4e20f840f17fe0a4c205841485271034207841f0c6a332c31c841d02a60aec1498411081a2292149c293081a12e4274834f06ee0ecc161870117f918ee20687d68c73224c3ac83571155103e20f8ccb0c6a107c15d8411081a10740a9840f0fda12e431c440f883e18d415d840d081e18ec3fc440f883a054c0a78411081a103c44f88990a2a01c431c853b0a6e0b0c2bd83a68c7710341ab871e8c730a4c274834f069a0ddc1be82c3064a00ac21e4635883e18a60a8841c8c470e644964599864a10f220fc41f07961664208840f0c4605340a8841307d215ec1a687ea8c47107c1e5840f08360fec3f04559881a1fb22aac5550ab210f230fc4b9069916661e585988c23098c3cd459986b6107c19183cb085b103c20887ea8843029c1a7441f87960d721fbc043175d0d76206840f0fed0d6e20787e086b3005443442b788be146421e4297856e246c48b829711ed0c9e0e0846c856f0adc1ae835b122e0aec17d8d2105520cd419382f711710c9e2668e8311f90ade193890f06ba0d6c17d8917099a246c15d8411056e0bdc1ac863b0cbe3a141d18baf0086235a15bc35d06b60bec15d891b056e0e8c6908baf008622d215bc91b122e13342b28e850cbe0ada193c35d06b6246c48b8297099a110c238840f12560fdc2b28927085a0eb4492841f05a20bdc45e83271c5a10cc320859909aa22a220fc91b1d02245a1aec35b1236245c14b82bb06ba0b7417b892319d622fa1aec8fb122e1334208861e86b7246c48b84cd0886104448582f306b218dc31e867d0cf2108423c42b98aca107a14bc44305d20f041ad86350c6e163c30882b9177a0a5c6018661071a00ec1ae42b985ba0ae22ccc303081a103c1d68693064622b224fc041055d0f1646f839d12790dce1ca83a311b90c7601d831d0c460a6a1b6ce6505350d7646788c7119a22cc21988d1064f0c0c68c42bb92360aec22783c5064e251416e82f71266231402a80411add0c9e227891305a20b7417b82f3064e0d7400783f711fa1364206840f063618a42cc836d06e60e44064890f1a7a235a216c48f06362eac24f432785e60bdc16e82d1064e0d7621388b911f6242c68c8906864f133417b82dd05a210bc2168427081a103c26c800f07ee239c19a88c31262015468d835d064e166431c802e91cf0b4400443c58576246c1e288e69d07104418d83590c6e1892740c4cd082215941ac86370cfa107a6eec5150a6d18e606483728c3f0ae430f863906b1359602a8e809197007c07e43f9861201fa1e2c44f085610442068917119613341ac86350c76163c30d864f0cbe0ae418e88fb11fa0f144478335121e0fdc2b283f91d0a241c09783951d16235a1e2c40f05f60f14485488f8822223a479c58f1ac923be02082ff193123ae1a38ddc91cf0aec227891291b3005403b42bb857623da320c3890746249c67a88d887831044266835886b7103c1cc82970c9a0f0218ec411081a0c7215dc91b0c820aec47388b90c22)))) (q (q (ReplayFast.packedGroup 6 0xdfc2ee8a6f0bd6074a287c43b085e34ca137c32d00560064287810104dd143e0bc8a7702f605e46ce426f82f227fa121c02b00320402107c6d10d9102f60bc89c680f7300464e84a080f305ec0bc89270d960cb40bc8a6500f208c4119807b038a1b3a03dc6b904b61aea03cc0b3118601e40bc850f1c4501e61968179138e01e4013809b01660cb4137817b004205e400c80bb017a1c1c01d8903089229845318967092201ec16888c70d4e183c3098bb50cfe33e45e38547048612c42c3820f17bd240e0bc8a748e0f0cb40bc89030e0e29d2481c17914c11c1e196802102f20064248896714ce01ec17f830b05a229a453984cd08821c1a461c32d02f22992383c45719be324423c432d804e0cb40bf86d18da21b2a37ecd8312f91b460bd81790472249a196c17b004210bc0bc843500321bf438388ab1186143c375814f065a0b3420e8535175e2d1c36848c38e0e1bac6f38e431c111c1e6b486fd804e05fc365817b02f2249a09bc021003204da37cce1f12d1100e201833683a7137c0e946ed91ca24440ce88f08dd705ec0bc88c28ad316242b446e7896224c2372c09d18e91aa61028c4c89db13b435446e381be1bf2320c3cb0c811b162888e5c8d7b01e448140a9803606bc01380a88d670fcc6eb45e59b2236022bbc1671815100e19d84030665083e2f385e50296083c2bb435b813a316a123ca95154e07a450640278d8a070412380270d8a1af428783cf06b610ec0158021086a105420e831507f6053c0a882cf06fa393c2bf83b8848f009c36286bd18d20d6c0bd84710df2339418388bd17ea105420e83ed02c605340a88e4f095215ec12882470dae1acc1aa86e3045a24dc36742478d8a070c37686e50e0e091c37546e382f20d5471286e70dde1b8a37cc6bd06b610ec0158021086a00641e788b5082a0c441fd82cf06fa190235ec1c3085e10d424586bc8de70fec19946e9803210bc5d746bd86b637bc0e1842f02f200645d7850f168e1bcc37486bd0df20d54421493b9c72252231ec15b0379143e010801900ed0d6e05884c51c9d009e013802b0042006431e4125824a1a32149c50f06b5091e2a381170b12059c60b8e17192a180430185f90cde091c35682931b19049e093893a92bf12fc0de49459a4614fc28b823e9287006c07c8c10922f12bc49b46ab80361224527469f8a4a1612289c57f0a6d11be289846e852328e434f8291122d09f62c486ab04f924fe6fd893d927e24f417382d5133d250600d85570ab639e249fc93d13260b6c4ca493d85c60bd41778b42927705ec2ae82509273197413d49378b16272249acaa3154a0cfc553493385ca2c6a491c2d315250b5e4c482d7131d234616c82f116510da628783688b3f26a41c689a087570cfc56b428d84d204642cf402d8a2e08a2014c4f906c62952011c0371245006e01680230052006c146863c86b70da4092835a86d30d8c1d542b385660da45f0464b91a20e641c08b3a86df308c1d480d109be192c1b7464d8c9a0a62498c58b09a124be68f8c86925b145c29d492b82ce046409849298a8a16242b345fb8bf6334a34cc8cf13e517b622584db03a217b434c8d4e924f145c11249259c521a02149cbb50525198622484a117821982491cbef00d9246e2bc853a922f296c1c78b8a85230efc71f428d851a0a4419b491395f22a640f58aac921f03b427c8c8292170f3c45e4907971a0e3c52e48fd9852223406f80fe91f713b41bb43d799a6045c2a383d691ef005c00a813d0251239e284853e91c72d245c083a51495238623485151a2d237e7398ac291bb139428548db8ee603b43d244538a12114a46ccabb15ce0e3c50848d78afe14f2469c9b91582110455f48d1963e0e0c592439594860e5451e48cf86da27e41c689fc919b11a428a82ce918f00ec14d48c5850a00ec65c48c38a2e08aa460c03d053522fe01d844508b216ea45ec40508291f1636a87c4917327740978a14916b379c03b48b389722dd2007c009001e0aa2456c3cb199518362ff860c915714846ea48a987b2380a452c55b04a12286024819b00d9227e24b83df066122662428e60911f13a41be486988a2142a3fcc4e50fe30f641be47ed885210dc28541878bd205cc26d80cd0cca16340c38d728fd718243188355095e027464783388eb313ac0f2470389b2033c6814701836e2f8a37ec24903c91bde2c4811907e6329236ac6f70f061b540e2871b04ba1db40b2825f0fea161c72c86fc8dff0f3c5fa46fd97ea0f3c3e946f7838e1fca378c4270866142a36ac1bf0f25051e05884e9028d141e283853e8d7f145c29e46a987b60dda33ec95f146919e650e88328ccf130468b4655886210dc0f18de48c930c24655463d8daa1b4c01741d181a2074231dc57f171e08a231cc03b18050db61c0839913f50d7e01d836d06bd18de5908b37071e28c2311ccbd08da36aa2ccc275021219ac2acc517044d13861058810893f05cc0248cd8885b116423d441f883e29645ad838f1711107e520839b070a2d52208cc9d19f50f160ba80830b190f0619f883486e70dcc3094375803a23621b9c67f178d0d7665c866086b70fbc346434587e2199a18dc5150769049632a864880f304941e5807908590b1623082c6824b0b140928414858b104403c8558824b01e43f64121824a048203cc079081a) (ReplayFast.packedGroup 6 0x2d645ae83a3147528be5178a2d070a2c7a379c6f3066d156e361855a945f0e041cd8a2e949f293c55343e187c20cda371c6e3040d30966128adc9acb15542054b9f9b422e7a6b0c55d04cd2fbe5f781790445143e6bd850e9ab713a41dc4d4f8f3208bc3d54d3d86ca32745e446eb8902006c37548738f8208cc3d647af84661eba2adc26f0ab5213e416884f02fe21ca699c0f917f5119e25d846695272a4c16a88de9a63092c0ef4d2b94422f8a694c24b03ee1b72690c2dd1351347e25a84b7171d346647288f1033622da681cd9705d62ad616f8ab499f32fc44c34cef807e3a2266cc4b5096e1b8434a4cd782fa064c61bc8e5186d33562d085050d5532e626a8bcd1afd32de269852b1281146628c88aa995b20a4413883b1072049441b4ca58886190a581cb03033e261a651c2e512e9031e0b780c6811705540458126993f0dec148424f849e037c0f24b9f84ea049c017816101be08aa470c8e10a712a662128b9e94a71b8c529487597da2a62428c83310ea2142647c03d1385322e0208d6494cf06745334c838a9a250263ac27302c1319e29b820311ad309e2c184d496f338845bc82f705d62c8a5bcc98705d2263a535c53919da14f2321c19f0c8525ce535897287c30ccc1f0833a937f0bdc4b849b185ba0b7c4be49a7936226fc5bc82f7134d26fe16e82df137d0ede01a83b696af309c5638add05c625d20e8cb5703a1124e5838b2b165a124c043833f1a6232da62dc3ad16b521d60bf8874984f37f417a82db12e12b2e56582db05ce2ad2612cd9b156d308e13a80bd0a3e13ac6f24bfd89b62b9237bc7db0f7e1da437b87d697df147c1134be78a3e08aa2e0c3a50b810ece1d985848ab7126405e45578ab6155c36447618ec203b43c64bdb8896319c57f49c7938e16125ebc57f0a752f56230851c971309cc2c28bdb17112f3e5e7898705ce262a5e7c2ef05ea2c72585c579179d2b2e55d82d3159523de2a68536849b09341f188f683332c2c29c851703312f3e24c851e8abb15746d645e58bca37046e28acc978b13a461948db91b61fca5d5c05d05992e8651081908adf15bc2c24b9d80ae065a5cdcab3151e07b45024b8f8a26235c370823e971b30dc0cb410b97ae042a5c5c3a1074a2be25c4c55701792a5e5088a9715e92e066e388df05d237325b0c27706d22faa5adc0dd18650e5e1cd839d072e2d825aac3690595147e28f851b01792d2624b85849687149c2c24b3b92f22bc41788aba966f331409f813915312ca62968584964b13bc2af4a5394a6058258dc5170a712b5e2bc8538949f293c5064a99822605822ddc4450b75190e02484590c8529ce0278dc891bb114446e4a698e361c3c076870894b7309c2ce4a5993aa2a0401c859c94ab042401641d383a615ca1f3c5551479040e08183bc824304841f34a5381b6044a527c1ef15c9292e2ce83c50b55290e27581e08d7305cc5364021803e008400e84810d710f961f28a3c9483134c6f84a3d892e0cca51cce4504fd0fa62aa83e8938f15544e3494184e625042c2488b8752033c26c8d2b111528d656f812f13a910e621c80c694630bac5f84a2180b6015c0b04a1d81c613c46ad435d806e0d7250dc443174127f66d5837a93f7009408049f9879a327a07dc03f01f527ce28b8dce939307ec62645b9813a12bc2dc440f82ce103c62345c382ce170c2bb49c789d234a24cfc54d0a75264e1e58ddc928b00e4502493780762c32498c4330856122a491c44b124518861718620924707b4510490388c20b3a310c3a91116188467848c38efa08d43df425184a2099a44cc4630915222e1d48bd486bb02ec1ae470789222f3a2e0cbbd007a17020a3c4c504ee051a1fec3fd18b91bae29d86e18a12140c05e451988da32f20ffc0d703fe04021dbc1ef0e05042e28c810b076d1b7e2a884008db7145429d46b38b0e1aca339c3f30ce51b661a6834902a210741e783cb05991b5e49188de8da3101419c46cf84be072a361c0190d851b3625889368d971134285405d80ba2f9a364c487090602f2333ca710cce26ec1818cca8ccf029c5388c070cce0d2a360c48912891aee057802e8ce704646028db70ce514661da8cbd0a32078207ac001001a03d235cc4851282155409446a7849a099a34ac57f0a7117ae0218cee80db00d4036436988ca3942092c12506d1006e00d88988aab006c2aa42b780360ada090c01b024116c600d8e5e81f3006c07c454d80363982287c01b191513fe00d8e7c887b006c73c443b8036294a21cc01b19a9075e00d81d68847006c612432d803632b2137c01b1115083e00d8bfc83a7006c2a6412780362e6a081c01b173900be00d802e817b006c21e40799ac22782015c0970aca16c42da866d0d0a13fc2118694803302f41048079065a049c0158d69050608b413182550d9e1b040738027087610bc21c8179086a00640b3827b0c0a182430085f30bfe178c1098c2b0db61b6436686e10dae151c1fa827d07220d1436f83cb1af20abc50d402b824e01e41968179005608044ff402b805605e400c810313fd049e03c80bd041209846b440bd865a05e453a8127065a02f2093c079065a1b446b486eb02f205ec4558283041e09bc2998243029e05ec0bc8a6313fe0334287812704ce15c420c412782f205ec5318a61087600ac120812719f2)) (q (ReplayFast.packedGroup 6 0x8fc28b824d01c214d41e5823f00ee01fc06280c318ba0a94205813d1ac10a9603b807f18ba08fc12680c501860ffc709813d054a2e0415fc60d0f3d0a9630687d2849b01fc06280c31c92368c7218041055a00bc6498b9f085636a45f640e180ee01fc0708cca842f1f4c549879e81c301dc03f8c8d079601dc03f83370a6a030c0628089047e085c19d820903923924116886b07f604f40708b81049a1e7a070c7d301c22fdc46f424d849a297c5a98a2b147e17b4528424d8eea11dc3d240e181c21f4a10bc4070675022603b8089199601fa044c20104c601dc10b823900fe03140618e4904c209341528c5d0796199c0448874854b0f2c349424d80ee093462e807e849b01dc655853500fe070466e80c50186392420583cb10ea0f742f28678842f08e403b807f018a030c724821700aa322c03e8337067638b459483cb049a21d210bc07700fe070406280c3039239246d18e43042e0104156802f084e10a42158bed054a0d2c19a8c5c854b131c59483e5067209541f1855e842f14b429a807700fe070411c8cdd1b46390c229833714b60f9c2bd807f06760cdc22980c5018639246d18e43042e0c8c21d83cb1bc621d44358129049213ca10bc33b1b461bca070c86510ce2154431880101530d8c3394077842e038405481c90d8614cc2988527061e0104228807709aa1aac68f84e71b4102a66f3821701c2072c29985310a4e0c3c020845100ee02a428184e71b2102a603b805316b202a436182be842f085c15283cf0d810a966f38b59042e08fc0e583cf083a053c6338487061635040708cc70a320dd436180630d4a0f3c20a822d06b6125437982a486b70cdc1ad46a58a2e327c148822b0d4a0de2359c1db04cd1a9602981b9031e15546ce45f187060e74507432f9b8a102a15fc4230379085e1e782bf04c6085a15fc4890b41085e10b80e11bce08e40e5832f0a56120c6638375090e0afc1858471079e10740a6841517fe079c36182d1045a30f4205855507d6095468387e50be21a943a2835510f91a9638b8a7d0fb90cbe1e7841d02a236fc6b786a503790a96197842914b6125414b42178472379c1ba86c301c20f3c20e841502a2085c0e58cc7054a1bcc67282a111ed085e2448217061d18365fb8e268be30c0c6cd421789120c242d0413d842e04f40b0457797ee2afa28cc3cd1979107e5738a1107222bd21e9c3cd00e10c0e5fe8a94854b10c461c895e82c72b6c1c68ae481c30c0c5ff8de71a1e058c101823f16b213d418283030562018c1608bbb09ca0a941e98dad0a0a03845a143d398fa2eec272820309ea08b4133837d0aba073420a83fb06b61e6c0d481f30be217bc318860512721d14440834310f90a9611f8303191608b428c81cd1ac61f7c3cd81a903e617bc30289390f8106a6076876a82c7343c101823f00aa379c6078b5906ea149c27a8c8b060a234c181822d1b9e072c0d78b751686398c2a08dad0d4e34a41338c0917b222945f58d5906fe06f4155817d04320c6462b816107da058c0d4860d083e1acc56e82a51afa29241c08a36854b24e413e86090b8a17fc40483d301da15dc1528a4d08ea21321e9c80d07a6202a152c0ed0aee04d45138a2914921c1415246b39baa216c42c87ff10ba35f435941a99bae183420f81a91afa1f2c2668af114a20e0451f41a980c624e413e86050c1217542e28809099a06a43fe8577109920264078577116118363e2893904fa1824404860d115d375e3cb8dd584fa1e9a6e7c8b309a9343e182830318ce0c0c18285130b4208e45cc8de7039627c631481bc914f343c7188d8c8eaf1d5c56148a3870627c23abcabb07062ae21adc35b11461d5c1aa88a69b9330341b44b75898a2dd26b1cbbb1c06358c19b408994b60222585c5810a6d19ae2bf8b0a81b7036c3354dc58aaa16126e0c23f0a2e14da117c777045e1dea567cacf151904f6124813d04cd2a4e5498a969b1737043cd4c759b1610dc3f840df81be036c63a81de86632d24198435b8eae229c43f88a30b160d6a6d3c23504621ea224ac495092e2fea5b1c3fb18b90e866d383a116c5108629f8bd70841370611a87c09b63142c6f58e62969312545a442bf9be60afa6bfca3d1afe39ea603c335174900ae1d1802a94b7125424b8b2890d70f641bc48418922296a419c8411065130e42f84c310d5230e461879889831a4c68b84c1180d36b62b68d6e9b3b39ec5c64d9b941a2b9470c8ab69b23368411f4c679b7e14fc6b78b939cf608fa5b4c57f18cd0e866d38b6907422e4a6c1c57519291ece11987b2857f0afc2c2489f913e16120ebc51703ad360621884290915323e3708bd688430c14210446f8076323a1f3cb2908de10841f34d6f8af214da6b1c3d9067534c6379833a8f5f1e0c3d787c4971700b4439c8730efd0e561ca8e6b1716286261dc43b069d30de01d8d6296c72d8c1d18b5e975b30344974b5d9776380c28c4b59802e30ea58fca110072276232cc659175a34521aec2eb06b90ede1c883b6851b059c14645218b16148222dc03b08b528ee2778d30849f13bc12742c3860a0b0a4aac3d9066a10a4198802508560df2497c17d186d127e0b2892e881b00d424f428d881a0a32330c4910cc11c0e1c8870290db0a244aa452188ee36c21cbc52110d9075e6bd81d6872b28ec1cb83949477) (q (ReplayFast.packedGroup 6 0xbd417382f3133504ee0a0813b02c10f6e00a89fa876731041ed83b30cf11aae05d88b68cab154447d464b975a2f8a1c3c64b070e1952352c3cf07960b22349c845036a1cd233cc4e9186919567378ac28c972be47368abc824b1ea43da87c9024a1f1a127cd3703262e84127892e873f260457e819f14ed0e1e1cf838715dd167e1bb8deb0ce5147661f807689df08f403b44c7810a29fa24bc03b13a9037e06f81e0892b331c5cc84e286e70dcc25043e38aaa0faa1adc4d312810386070801d003e0d6a175c2eb156a25ba175c2d305d625c21cbc5151705085e1e7831680b3005c5e24021842e008402c83cb072e0f3c36181c709de230a1cbc2d110e22f346138e53168d0b5e2738926842f085c0108e2f0efd0ade1f188d105ad085e01084c916f20adc10b8396856f008426a84b5179a0c5c18983c9116600746984021892a01640e38021056e09d443942b7856e120429484d3092e121413186c304c20cba15bc41b029e2e2a010c1c700b2125419d83fb0a521b0c2698941092e098c1e583bf004209d468c864b0f5d008602c81c7092a0cec20983fb0a521b0c2698941066e31a424084890a5e125c242826303860f2c1df8c11169219cc61187af143e008415b864a886f10dc1c689ab05a6268221bc43713650ade7128a31056e0b4c2cf40218912120416680210a39125e1178275124e00b408484b2892b070c02c85290d86134c4a083cb0902122424284c9092a304433c86c30aaa134c02c83bf09920cdc19d849707da308c3498db3098e195441446939b66131c41b46799b661f3a32ac8271072049441d464b8f161ddc3bc878705261e12310cd4f0f7d16ee619867c8ab715b434f451f8d8613be66c84d489671b0c4a086dc892b23d448f88bb05d6195221bc2d313510f8e5918933130d0ed62488668872f07242648b790e6210dc1da437397820a6a10bc217072e12541f1844906e6231a045c15b011510de25984370176261c45f8982886f25344f38037086e278a259c98f017627b221bc45913da16ec4f343b59c3a2ccc58e8b05117e27a218dc0cf08190ade5f8896e8467070c236405980b2188210bc991160e067c5a04059891212142408217175e004c119805882bb249c1174059842e12242428baf0086005c0ae86c3038e10740a7802d045e287c37584371b960a3c02c8b56842f085c0ae84810912070c0e3846d185a24fc28b8de5118607f429d421782ba12240e3841d029e00b450f893f00b221ca0aec481090a12240ae8baf0026085c119c1c317c5085e0ae841d02a6053c20a84d309121204242802d065a2ebc6858017066a0fec02c888f1556085c2ad853a842f1b0c29189410eb22aa45028385042d057624086c30386134c20e814f02ba2f8c616801f0a2e39ec2ac853b128213bc0fe81e282bb12240ae83b50f9d057620e814f005a10540a9815109a6071c0e1848903921b0c1fd831b179e05743398059069e08cc7318bb7087a125c19b42338c96225c41b887710a61d4443d84b30cf1016620a83fb02ba10740a984d30902121424486c300b208cc375851e82bb10740a98151029e134c24284890d861454320815d056e2d241a68e54898f33e471e8e25139a1124263835e8cf305fc34542b797aa02f415b8d5a8ce713a41bb43b585a22f3c1da4667952207ac56145ed802e372a1f4c01305990ed6590898d16620bac3e7431b9212134c36184c91642263459e8b31089200dc1758c030c2619fc250848d0bd90576240848509a61b0c0ae83b484671204361851500b2006a0aec07102ba10dc24086c30a2a01c46de8233169205541f442338a2a0c6c6de83db1821016616682c500b20c941a6422f846608bc670407b892201ea1dac0bd056e13a41da465591ea247449086611175192e3258aaa836308140d88bb68c9b1f343d9878a8c471f9438b83550fb902960b780a48c43235c26a455b8af214442ad45ed8dd61214240801b0a3f04f429d451d88c22eaa10bca6512da085c547451996122d844af44f3869e02bc63d44e3898a02c40de4397872e252c0d0819b13c9131e05d896c892b2c0c59144538026232a21dc51f04490f0e32683c287ff379461643e793fa341a1f2c51904610f8e58a8985033e2c021cbc9ed129a067c4f1435b82520172196c0431cad08ce6d3879704661e52191ca2118f50a9663d801f0ca908c65cc8db500e104f6291813c842f2a8c3108aa88363138c2b586ca83231e643be82310f5504f61078e630d95043e311819108da064c087851c81b7036c0f1407780ee09d411f820300ee09d411f8261042e02cc03b81b112122c2c4808ce511ea0b9c09e41b1839202cc03b822d0a6a0a9464583090362240448882dd11f106c6472827504ee213c708827511ca09dc427827b0c02178c3be878f0f561f6447481b117bd0a9647a813d122209361748900842f160c2c0827700fe072c691830d09a904f647a813d0896246209ec8f5119230dc474408986760cdc1ef8a3c80ef01dc03f80890a66332a070cdc90599022603b807f018a030c7248da31c86022407080fb02720cb2070c089047e145c03b807f03820724724824d027a096407083970a6e24c41618c3303c60a4410b40e1879601dc044823f0a2e093409e807f01c2031406183fd1c2618343ef413d80ee01fc66580770112) (ReplayFast.packedGroup 6 0xad40f6413d889a04f2152c2a518591db613a880a811735ec0454101848604021b9c44906e51c1616887b487cb386c38243cd879a0f923abc5511c011bf60b281670e250b963ab82e487471bf41d189b1137d0e8e6518ac6871338dc1c48a1907162bba1c4c3890746283a054c7850f061e1c3c5875f01521dea370c48f0bc22ee430d83571785089611e8224851b226c44e887b051a201a36bcae1088a2ada34ccc1d11ae12622c9c4570b2501c61e580708cfb02ec652465f91722bda113c15b044e2e7231dc62709c6392c42d449382ee34ea111cb3509262c5a086c10d044518de2bc857f0d3d042e085837a800b00145a88ce6857b0af446c46299792021467e435b8a520d6a307ca67154117ee2668ab080eb2ac46188aae80e701d403988b483b3076428d45d9847624b22e0c4d91ad9156660e88d71b39016602c82ae8a1f07bc2e044c3889e0bf41fb430580520c1464c44bd85de2282035c04b05b201aa23dc1bf00ed108611c855887fb02ec6008ac500d50416014810487d3110423d8c91178d0f5e00b80088703070c63d436d8552002421383e88663113c44c430d95ae15ca099ccfb193a355205bc149016e04ca160c36d0d310afe21584271acd0af615e839b07010af655c8385140d04de14b82a88227044c09b4299879e20ec473854c844b12540e541e58232310a0eac1c900fd04de1e482c10c520d3a089c2c10afe0f246dc4103909e0c5a014c029115a0b0a014c0c500521072074cd7b044a139c05e402983920c3401480e90a5e33940e08c81038a14a429a89311b46392409b811304c2095408188731b5600b40938225007e0734619860d07ae21fa081c1c9061a00a408982610a5e14d44988e4919ca33bc081411383920c34014852f19ca071429a89311c9203f462e8c4d020722b42dd87de81fb362c3bf40e9861a14a46d18029018603a41a789bb0b060ff419840e983920c342948d81018a070472080e90ade106a074c1c1038a33940e4830d005214bc29a89311c9209d413988e503ca21cc1318851123e32bc36b84c2805303a40e4830d1b02368c0148ce51a6103ee141807681d3031420e40df84c203f2017c6a9067500a667280c501860cf4663834f1c1a3624640857f0b06117425e802905a20c3403a8073009a143c06f80dd005e03ec671865f166d037636186e0805f0374361802e81bb15fc287858301ba10d431b8a0514ca03a401c803d13cd03a655082990c1e163c15e8aa281bf0c34210404d838a01da014c51d020600fc67280c3069e07246f8844d126239244dd8583198e320470680c501be36ac493811301b6323412b802904820dfc05982bf0bb208d433e81d50eda03a402645d98f061e2c3c3875f0b1215140b385fa805338340e2837f1afa17643e387c90f8a00a43e645fb8232243a2ecc60d10ad075633e8a23146627142ec8a2c8227249c0e68dab06fe0cec1f6831904c607540e282610c1a044c1ebc7f50eda1eec1dec5fb182d044e1bf860d10f2222440183d71109037e081803f01860d3c0e48df1089a24c47248dcb01860d3c0e48df1089a040c01f801319ca24c472480c501be0d3c1de88ad022510d60e2822e877b0cec4dd87f10afe0ef4406410399ca030c1a7833b039237c422689311c9210d42c18cc71b1226ec062807d00a22fb43f886bb0206147431d86e301be20360e2822f0b761e7c3e986d78dae293a373ce0b0dcd01364e68a65154629ec4a28287009a292a081c51502051fe606e87f886db0db444889f487570eac56642cf85960f2416747578eae0bdc690475796f60b7c4e042e593662e141728b6c8c87133432141078faa041c3d5418b88b2062a33cc80d0cf21d5a31bca2f0c6d224646788a2901b20343ab48818706265a0c3c287030d21f61bd8206886b10d4217848a90ef2d9c57f487597b62e1a437c45107ed21ae6fa8df090cf35545d48d8c90cb24ec42086f890c70504679893e90bb23d448482ef116d216e31381bd09c637e22b1c44315f6111c57e44438886110457f402b888e00aa265c4cb0ac511a623482ce821732f4085485982d21c6a0eec1dd148521562bf88ab04560434459465d8cba1d9a429c0f113691b2628186c887030e04507484f92060c42426c3850f05025604a88c6907f0674570483b879e14f20d0caa712ea06845704839879e14ea175c48519050ace1758d96842f122410b41d78472075a0f6c28b0565061e0f6818690532b2c61248278af634a2407c08319f6307c0d5408b8116089a406c3991c69202e701837706fa22ac0db80dc8a3710cc28d8de4812b00ec04a4809861e0c5c02a8c0e900b01040788976900301044b947ff879e2ffa2f8c5f115de0e1450c47fd86e239d454b42ed855611b417647b58f6a218443747b58e760d4439f47b39b8e373417b83708f53283401c89d48f2b283456d839115c91e3e09f813917d91de600b8b6a8eef243409788d48ea302ac1a741dd84e60772353c26704e61a9a3a2c4651a2d1cd602e86a48d4f058435385848e0b26f41c689b48de7201444883f111251b2e27c883e876713a41d946c1879e370235dc13b08a50bb61a58349015e2592080c3db0202049c06b822a82832cec0a086bb05da0be44ca46bb82822d2c17789ae815702ac35d467995ce0e3457a42e79536298c0cf896a8283))))) (q (q (q (ReplayFast.packedGroup 6 0x97c012857103be23f407e83cf0ae214bc5bc86f31559153e05d8aa6899707f412c8cfe83bf00942b8833a804b07f42b884e702f609640f181df11fa005c0128ba509960ce227fc92f17c5132e2b68e7b09fe35fa235c21f08d6065c00f865c88c31b0c137443b974a005c6a24419835e009c21144058d7a132a1e4c6bd19b5052e35e814a869f1af42e4430d8ada1112165c44d0bf602f215fc3cb0db50ab612e81ca854307146f1826101f9074e0dc84f2836b2d1c0c78c6f0011063e5a3800f16e1017602e82c70b5a0474606405d80ba0b220c6c4890d8a335207fc2350f3d008e45e818f0a5e063c0c686c3080a242c5d78015002e06d41cb8d45117a008c36887590836053407f833309fe156a0dac18f0a6622f20c7c263080a074c20a83c9031e19542b9418f8812063c20281b483a71014204818f010206345d780170eae0e246d28668836b02041c4418f84c6242c3e9818d191a1b0c2028dd305a206d45d780170ae635dc0e9854f0aa6190c1508871194e053c667818f03950a862318be70876053c29a8418848b045c12241b5831a1b0c202857303a628ec0da8ce508c21e7c20a8c531bd906d63cf84050ae628ec168818d0812020415687b2831b11440c6844f080a098c6b4830c831b1144131844f105e20b415088310a3a08b4202857310e235dc215843f084e10246e98c8d03961a4c15f8701031a06d41a78415079618ea0dac2cb1ba21c140da897500d21ce4392873f0e76059c23b8916836b206c40a8823036a1cb2349cc8d1ba610142b98871039606bc6bb86df0ac206f427181510eda20fc1c48692909704bc3af483f9276317c43386f8906311442278405061920be416840508a235dc36f82a1089e264c33983890fa520b6204826301011a4e42588310d2620da414c1b51035209e4138aa68c1f183c55f4827907e29b231bcafb033a29d2011c0230c6d1e3e011878e80b3008c02c473580461cd22acc0230ab11fe601187f88b3f008c2cf46478046191a406c0231a551aee01186ba900f008c44f43b380460eca09dc0230275156e011855a8ce7008c33940e18046038209ec02302791ed60118bc481b7008c06d432f80460cba3bbc02316b51d660118b488e83008c6ce4737804634ca397c02314a515be011856e8dfb008c4e346ed80462d5236ec02317191ade0118ba080bb008c02e436980460da2355c02312851a7e011869e8cfb008c73846698046223a331c0231951129e01184a68cbb008c3ac464380461b72274c02309d117ee0118e628b5b008c72945a58046361a2c2c02318210e9e01183a689d7008c2754583804633122c0c02317d913ce0118bfa841f008c10744bd80462eda259c02317611116011858482c3008c0b043538e5e20b41a9882e87e330cc0118deb09d10e8601184d309650dce37f8de70499091e5278cff048d0b5609587df03521e6a157c0231b6109de0118b5f14ba0e84483839b09ca316c5c8427587320e6c50c42718972331c279415f8b0e31820a9c44f08c20bf42454145889e0aba011c583028a352401181530b020514535415384e2008c0a98cf7122a2324011827110de22dc69781451222110445b88e512021aac17b864282b302342c6415385aa232448c81451222239445b8915120200cc266867c828b054c5f28153028a24020a9cce5004505160af858304ea0d34011844f04e223940a9815907ee342c46486ab116e23a446a8b97066a012468481450eee1adc52542758046113c13888e504ea09dc6728baf11921aac45b801300920a9c47c82df0e6e1d040bf83fd11d109c6011858304e20bf417f8d4884e3160c011827106e60c1c6a4437384e20c542448d4684e3008c1858c2700e63532126c6fd0cb901ae19a84bc804701ac488802304e2093403b88b6849b01ac37688f5119200ec472845911ea09341aec4451965008e47a806b1a7e2444472819f05e20124011430583920084244807e85ab09c403b41e5819a03ba035c27503ca0b540358d691a310b5647a85fb119200ec13b8271005200fc08281cb060a20a426488e9122a09ce248837283cb17ec65f88ed119223d40f382050402246426d81e51a3201aa0f2c03f020a0c1448482d511f101ae2fd88f511921aac45b88e900d6020c225835d120101ae01d88e504e622dc47489190092020c2ce85310cc616ac2d688f111da16941f881e500d6241448488f909ca33d22fdc8f508de201c2fd8d4d099223d446a88e9122a1244334852f0f69201e47a846f100e00a46a684c911aa23a448a8919101712441d28668900f201c40546ab8d562402405c8e502fa00846a3480791ea09d46b481f70a6a217448c88d5124623b22fdc02917c90c8e692832287ff118c1ff435f82f209bc25d851b08cd0ba65508aa7139a201c1748445016617ec1af480780522aba1a5c053196201cc60740ab81560d2a3fac4e710d101b602487f505f201b23facc2f0fe9200e3e780690e2d1fd60cf8a1a8fe30f442054493873a00d424947bb899a02ec69e47b591ea0e6c484467d85ee19f216ac39905aa24da3c2ca0d006a25d2278c239005912f64aa82af002a005c63a4493819a136c5fc40e381c608542788cc087e30a2c24941e5806e12f20d8c3f103c906160c281b0898301cc260470180ae1c022bec57d104d0ad6014807e83db) (ReplayFast.packedGroup 6 0x32ec0e7808114321eb40f585d90b861f02007c5711cb500260e3818d0f9e016409b8bcd09aa003c25b800903a1003e4388077046605040078b4684671354438828f0a26264c0078b7c831b04dc36983cf031a11fc29e807707b9016609b822d001221cc28b883b00b104de24487c10da6121424082330a5204dc3f185550b0908ce68581c90cba01fc3698297084608cc13180fc852f120424287df1a16072432e87cf0efe11c438b87c102d21b4c3f38589052e09fc51c860902fa16dc18286e50fba0e9c20a8bff1ac90a5e2c4822d032603f4439876b0dd6145c60b83f5096a14ec301844509ea19bc2a08566826f0724244865d00fe1dfc238871702d21b4c1e585350fc2342c3ef802102fa04dc3f385890a8a28e40c9876b036205166db8c16826f14a435540598f9e072403f8b47028221c4007c3cb179a16b2004c009001e01641318483060e0bf472d841d0ffe1b0c0a6814f00e2347422781450816005c2aa81370afe2f5c6a28297191d04de25e8e7b088a14446e54059801e00241e78e5b10760e5c20e87ff0a7e307446b88e70a0e04dc20586c30a9a01640a68ba507d6004c19488cc852f10c43ac83e2801f00241e7800f001214fc2288297001e002418a877f1c5e017c2ac400f801e00241838bff1a3a1dac07e82a985aa2812007c6ff00130fe414782cd079632ac6858ad7001206d43e7400987f20f2c0048017055210ac6198d0b051e003c6558e15059a2b2457589770712313a1fccd0b051e14fa14bcc8b052d0ea6555839b14090d764cc888113390c2e2b686dd0c8e13fa17fc8730a2e20e2136c1eb139504862ff8e06823f125c55b40ab823e114c09040398d8602aa018c56b12de00cc4e74003810209943f640018bd209b45cb846f06ba000458f800319ca33b434a8ad700620c245d7842b0796104c73d803905fe081c371858101861cba17fcced15ae1a5473d843484db25144e64039972e11bc1ae800107f22c7a001c46f06ba2e5c0008b1f061233b42f4803119d63394324842b0d2a2b5c19c80030796317420d87791866370a001cceb085e10a41848c5d11de2efc3bc875106650006237835d172e09b418585a905fe142c3d482d10b9e00040018e5b00d6282c01c89d284db0efc2f4846f06ba2e5c171846f06ba33945cb4001800216a42dd85cf0a160ea422084cd08ae23cc13645f788a2139c23045e981f62e5a2e7c9df0072285a2ddca0f0072275a2d4ca1500722772285c9d1007228221aec9cf0072281a169c45706b908ce4a68021130e1324119898b13120b4c4c2803b04e6264220bcc7b12ca13521d8c1690577162415d8928870f014c18e418b97ea01da027c04f063900362f485cf041606746b9800d031500960fe84e7004a142a036c2f900d90e06019858d0b5631c2003c19b041608dc2fa85f70bd216a400388a0863b22d403e4301805a08ba110c081140a082618e87d283a30b445938d1b16f1049e00f8e6882231c6c3f987c514fa1fa2084c05b0702049c110879f00b639a425181d1057e082408481d10222128c49883310b7508860e8811100b6128c103821d1cd108260e8805b0946118c0cb8221107107460a781858a5e1072088c05b18f606e40a781110a5e061420b411188c6016c63d81c3032e087408882090696049c25183b10602314c43a83870cd230d46ca81d08cd3118c02d8197043a0884088820918f606e409384a302b6053c0bc842b12620b4437e81d08763016c23184a3032e088429d43878ad62a820e8caa115522a3c0e8829a86030c041d842439c662a9a093c46300b6065c10e8109022231ec0f384a302b6053c0dc813d173631343318aad00862a84093839304862aaa09ec46302f204f2121c52f0f6a0e1a093c1e708c634e473480810e0204e4626824307b6049c021833b0fbd04e609c813f02c11976401877e8cab122c321cc0d0b49189e73b877482b300e4075815883f3035c0fc8cc28c3f0e74445436d888a092c32142f7869e196a166c2f7059a2bb417d800e85ef0bec1d6836c859b0bec17b800f0552109c0048013059a0eb456d42f785f60aa4004800f1a1a19242138013059a0eb417b89d712ee2bac05d84cd112a07243a742f785f6002400982a9084e0b341d686491a1a003c4bb82f715d517b60fd8d928b930edc56d43dd89aa168418b831516d22e9446e80130c82373a0dac1b5168e063c00482a912aa0f7400b842b1bb110462088bc68af3148c3ac82ca8ad700ec01b8948863b0c743b4419389a61b0c1168481090a15ac4a08261038615e40c984d30d86250433e8a55074115e611681c703863794117456b8392122403f8485045a15e428b85110a46071c0e1822f19ae00845d7832d0bd9049609287c48ab715ac222455387ea1f7a265c62704e102be1a680af0db1112e07c84a68847134c39b43b99aa22f2a1bec19d14ed0c76076879880db067c036404f809e014435d419383260a94611426f8a722b5c28b8cd683bf11445d7801700261b0c1378481097a148c1538cf3063a15541be81de85c733dc29f429f853e254416d894e853f0bd417189f683c728441d28af483bf37841dc815b0c3d05ee225829e804b15c40bd80251bed05ee282856d099639ec273817b084609bc3674025804a15c462e40258a66139c0fe825903c62d640fe825904ca)) (q (ReplayFast.packedGroup 6 0x2b72079c6850c5a124414381750df6110422b8c2b01e617342f38d151a22137c2ff8e071aa9060e0d0802715c90066236817d003206841ff8207089e31ec616857f0cd6004c00f875106321e34079879c8303087c22783a1107222620bfc28303ee1a6a002ca0d1c4a1ae45718843004e1e1400c800503ce37344ea8ae5088e25d45408a6d0922020c024817f111a2b6c14580cf15b206040ef417f851e2a02002ce25108614d456e8ae30506009c3c2801912ea2a0457289d514da12440418447051e00140fb8a9506060a84066817f0d8e060a147c241196e21040598d5e800b00d456d839d111a2a541478ce900090a8650686a115c90a3e5068493152909d626a85f70b4108c6020838683fb00fc18e41df810632d46c641bb84ea281c1ce8ac2830b0bec150415d8db60e54148853f090e246c5eb853b0ce61b0c2a683d9093104f601f84530639049647183e3169e0e7451b41239c762aca08ec3dd0fb5005600e80150639022610282dc804f14bc22684f50a46009c0e4848909a6120407c85850d860ad42fd85790aaa071c08e8123051e077c19c826107da09345ab80888247009c08e84d30bf603e4434411d8a46009c24482b50d8611342698481171214c40e182cb060a10140fe82a481d32ffc040408b9a2233ec51240898fb61f5c15d87be804f009c226825f04b61bc437f848a804f009c0e5852f1995009e2918531089a02240458027113218f4114408b883206e416b40278112002424180270a4614c422680e90546009404540e989060cdc013c1af004e148c298844d0af21d640dc80e8811306bc013844d081e07040448557097a06ec20c81b9097e13140c284e5183204740918081037e08bc2058ce507c20022044c40f0382148c226812506ea33946ed80091826331c0df8089066e12f43ac81bb08060f841fc4125889a148c0d78027081e120c1f581c1037e057438081b9097a17ec2bc8555069a04f4734801f090614bc118837f0026113427a8d3504c2102c126864d0f5e108c5088ae7150a2b54092838b05761962211c42312ae0e144bb44238846270c5068a171c662802211c3851506275c5768e3315b506160d7802712be1b220aec40f0a5e06fc2268523035e009c24183eb0382138c0128185037a257c20c86c909ca099c0ae840b189a33320c2c1510309103e297844d148222644f8440b8a6214bc2388a05155625b4088838513d62cbc59c8e3316251016298802103860ffa1fcc5230912120c361844d03960fac0de844d0af61064273850304a10fae2808419041d027604e84af0d1231da1f2c0f1175d09c619d8008832731ec138801d011104260c9810883ab0b440ea40f98d8603e425e43ad8102236c50242a1875a0a820bbc17715290f8e13a88e280db2b744ba8a0d15ca2b840368a6c87bb1efc1de87b6849f085412743c188ee1b321d3c3cf0912147c26a82391a3d0df63e9878300d21c6a1b3c8350e620d5441e435d84aa0942149c8251026204440f882105262072194c8170d9620da17fc34b104d09c6236827085df351443e42dd807e0c743c786ae85ab0b741e042c992ae0e944c042c78342226471242a994e220ca150c2c7059210cc74340d781ae330a14bc3fb082909f657189d515022b7c5728d8d17522eca0e9c2151476074a0f6cd9f154d06a65cd81ed035109de3b0879284db305c6db8c6c824b1f143e483ef024909a61f2835c81ef159407b423398d20202006c1eb0019089624482b483e70b742c94035806a1c0a0b2c63715610576116815c816f059405b41d185a2218a0cec1d1033a0e9430741ed83d607bc50141e98f1e114a0e8cab306fa2bf20ceca05142a06744ff41a994322a7c0f48b9a81b7053c0ad80da826f273413689e081fb360c26740a78046381202cc6270f31003e2c0831c8013029c3e786ff001e1f9c09b876b0f82305c301866f03a2016411680a70f9e00243f2858705fe03f427a81a90acd074600787e7026e154c3b5405980b21f7a0e7c08f0e05016600787e7026e1dac1fa81d1039e1f0460b86030cde180413480a70f9e379c38b83cf00121f942c382550f72151c207856904fa0e7402c8aab14fa08e411287dc80b313d42c3805883a3003c3f381370ed6073c3e08c170c12171430285ef014e1f3c6f38e670f36099c3ef82d5181613e40f987e3039a15720e7c0a70dfe1f3a0d4c54704aa1ee20c6c36703d904de05387ff0f9d016623880590809029e00487e5031a1dfc23b81c10f2212c40b781370f821f7c168800f0fce06a43ee80a714e20ad46d1807719560ba415088730bca1dac67788ad0a2e1d1426083f5100e09da0d4c47706a2148437786910ed6182c15086f4834f14d4665418d826e1f0416880090fca003c3f385870e2e05a43bf865d039611dc2dc87dd190e18142ea84e302fa069a09bc1c504ba1c5c3b5816500121f9400787e70b0e06fc3bf8e590f2101662868536801f097c13180fd001e09943b580810551003e131877f00121f9400787cf08ee097c03b805904ca14c4299828f0ed6020416a8a3f14ae0bbc4b0405984be098c07e80090fca1f042c5826504b21dac3dc80591aee0fb416a840e80b3097c3e080fd047e1e6c73d85510fc6170c3ef400f8812003c12c87b8801f003c3ab87e30ed6379c73383cf0c221f7c3b581e70352) (q (ReplayFast.packedGroup 6 0x2814174802f989233e2007c041001d008e686802307f60242015c05500a200bc01581c1038a012c02d8ab70392018c0138e09084a05bc538841d115a0c8c39a886b094e13b40168aa7143e1ebc16c806a80b7015402d804b0056018c0e4802f1262009c70482950662000c0168a4f1cae005c6e5877480b7001414a802b00c602cc02d80551c4a0c9c06f8005052a018c6814055834e00ba028c051000a0a5413840518056018c028829500062a6456f89d510962832028c02b13de2adc01780270166275456f8ae502f618642da859d150100be0178ab700562b8417886d701c500be5708ae313aa012c14a80050efa110462e802b00c6072414a80050f12000c3c280b308e60be41d18add064e0b3435c8a6d066a012456882891772123c0428365067a16ac0c2861b0cca163456d836b1cfd00ae4ba8ae300522b84004802f156e00ac19a804b00061ea402080b3088227545688289091e0d942d981c5018a14741188c8b063a2a9c35c8b0f00a2160418085cb09e2135c64b86e280572b7c025802f00062adc02080b313aa28340e2851d04620c7455380510602079c0158c9715c900be4ba8029052a012c059802f0a3a209c36b834b064e28342f28097118100be4ba802f0052012c14a811f00de015403e803f01662b945068bbd012f18642da8a5880df0a542f28ae105a62b1a017c975052a002401780c501860a5419d8337141a1fe405989d515c62a0456d8083071e2312035cb65071a2db2025c0ed00e603643c280b313aa25d4506806f0b46169c2d78365012e2b4456f833500d62b6c14580cf01de2b1c02583c5150103be5068295000a0b344268adc80df01cc4ba8295000a0b44059806e81b30364076c05b156e0b44071c0b301bf275461b8a8081b30a5400140d7826204d408a8bd081a303440b784250e6a0502068c07714e102ae21984631621024e14885350aed0246227865480bf34b457f405b90ea009c46940538d7e145c013853a800f0f5c1f84003956e001c00183f7084e010c380805b08a602041ac805280b7010c09f82610cc5014e0eb819680070f3c55b800700062b72008c05300be0c52001c003077e00366cc8d0480070d2c1df8179001a21bc0138315183a08142f58c51008602043548003198602ac1ed83390b060d1c199400d877e2f5c48d874100b6015c09c8452800f001455b800d14da00441df80070122080429f409181220044221845902e617ac0498adb15c60a2c1c184d901a2286c23e8677091e19b456884fb15be0cd400440d181220b8417c8ac7191625d2049c01115c902460038ae0808b11045714011840a0efc04086a91999003655b800d14da00444378ae480232b74021830905f62b944ba820513f207fc56d8a9501a22b1c143804902e627541c080831501003655b800d040217ac27a800703f205dc693830315c229b456d8ae30ac62b7c22c828b0aca1c1c540400d956e00340fd80d6801b00140068a95154e249c53681eb09c1003655b8005000e079c5538ae114da2a54006820b0bea08da003c01103ce080410281fb18a6339457284c312ea2a9c5368a9516ae001a01ac5ed03d9004662980e8800b2adc0088004803308fc704822a8023004401a80190a56080402181011ad1006601a80110946118c1008701003100d600880fb002208046b480111086086400888430402341409c8701084e08cc62a401982720202008c01105fe0682008c043002217ac06c80de802333946298183004e00640d781c302a600440a1827c803333946298e2508c61c040c18c7b08da016c09c801180862b7456d8ac716ae0e0c1b78e0f1529001655b801100820e1c55b80050022339423d88268023001455b8011030606840138a0d0032081c0e18aa712ea2b8c22381a1089e389423182c702a60f341bd85c8803306fc0d08e250032070c1984019941a2a9c0d08027149e060c1838add0f2e0e7407f4011800a2adc1168a0d002211c4013801915b600d414180450a6a070c0e08153198e1cf40858dcc808b009c572839d0a6a2b7201ac011141a079c571802715ca111c4ba81f7152a0c0c066853515ba1a741ce8d00803300440138ae512ea283400c8ae3088e00d200cc011004e2b9450681e71b9a074c0e18a6d0a6a054c56e8ac716ae187a008c9750f0a06bc4218ae103720064540817515c628344ea80111b1a020c2ef86450b66024c56d828b019e166c022806500960244563812b01da28d45f48a951b9a0c2c3f88d568127079c50e8dcd0876237428a830c8033210c540817515c225d45718a0d0f0a06bc4ea8d8d0106177c2df801100322b6c0778093019a038c54a40938b6616fc049859a81df210c1438289158e2b445f4806b152a28d40f2409393aa01940778365146a01ac56840198b7e25d414580cf0b36012c07a8ac7070a0b3456e401193aa36345da867b0bbe16cc0418175088223fc5e3809319f611d405c8065016a04b40978a35066a2b44144865910da166c2a480cb019e0bdc1ea4005956e0014672823101f6209a002cab7000a28343c28975150200440d08183154e009c2278c7b185a07bc5718013003e006422381810ba6043c01a82ef15b500462368ac700960a1c0ba817d02fe2b8c4ea8a95010603342cb8591002216540ef85bd0c3a16bc0798ae1004e14d46e68ae50d3a) (ReplayFast.packedGroup 6 0x119c25d835f043a36ec69c8be2821305dc4e484850a520414629802108c60d7c113815d023a042409d417798a609c206cc1b901d9001e00380d8812f1b0c04b4059800e01620b7c6c3074d05ae0038d5e82cf001c1b341638d86267a088c00702210576361844a82b3001c156414b800e188a0a1c00706f904fe0038352827b001c12641398d860d6a09ac6c3053104b600388588247001c404411f800e197208ec6c3065d045e0038b58822b1b0c175410f8d86155a086c6c3171d042e0038a688203001c49c401b8d86006a07fc6c30aa903d636185b081e71b0c21e40ef8d86083a076c00703950396003871a81a3001c39040cd800e1ad2065c0070d61031e003870e818b001c38840c3800e1cca05cc0070e3102d600387468167001c39140a5800e1c52051c0070e550286003875c810b001c3ad407f800e1d2202ec0070e15015e003870c808f001c38e4045800e1c9a01bc0070e1100a600387128047001c3a54019800e1c7a007c74d000f001c6348019000e10240b58023001e379c66588ad083614d4631803700ba06d4276818e804b145c0804019804a001e00780a514e200646468ccb039200a468682cd1bce22b401b8007031d00a66658023005214d40224029801e031c0518a710032317466582cf005211942b74045801e179418980368033071400c4037839200da00cc16f0032106a01bc0450fb100ae1a887808033379c665800f018e028c21280a514e201fc015804506a205bc0118d270a6600241fd80a100321adc10a864b1bda09543ce401980fe0114007802300ae29c421285330012021405089a70dd20cd41fd8d27172e029411681c9132614b42cf801903ee099c12080a9001e02cc4324019801e05bc0118b97084a382400c842101ca00dc0238438814305bc39a408580ae008c00780d10bc901fe0048de700fe015c01181c90fb2003c6938b970fe60fec06380a3014a29c41f6822d0166332c45685330d4a167c4d385e505ca2dc42238335110e0e440b3827b0c12171409a8c471a7a2104512407f83921dca02bc1a70045011602b87db0012008c11688ad16c631a40228e1116fe18242ff87690fae1f4c62c87d480af32340044045838a1efa01dc957033627fa012c00f1ae9008e011816f001e07040638e09084a015c38086b7064606642138431004a2fba016c8c30441008e01181c5005a00de6f388ad008a00ec6468b6318d202a2016c51700fd008e0078e2f0392379c4988ccb02de106c0138e09006e395c19680231c7a005c1208085005a07146e58300810b003c01589cd12da308453d40378392003c7178de71b0229c406380a1006d01fe0078e09045101be135806e80e738bc01381231301013602682be80cf003c03f404d804e0e5a023c02b001e02cc62f893b1002158c4028bb90f760eaa022c1c90f1200ac0078a1f06a229c43c0403b8056003c0e482a880530ebc234400f805201cc01d804d001e011447085e4808b01cc026800f005200ec61f82e91636287a007c045001e0cd4062841a802b04743b4400f808a03140078073009a010418e8d6b1c92005461f803b005607245398339080e0fec09e81290492043410381a9045e0eb4502820906a21e72022c073195500ee0048073199600ec0238e2d008a0cec292869f0ab61d642fd83df0abe0f2c68b82550de1011e665804500e630fc01d80471c8600540e080c3009a00a42f28a1f118614940ec85090eb230ec6984047809a0ba4022c07319ed00ee67b8336806f34c400440338066132401b89d50076009c5718adf12ea2b9431582b90d0616cc30b817b008a04bc67d8a80808b000c5064037807601145068003052a00cc0138975006e2b8c2648a810cc20ed426982b30766058a022c03b15c600245ca8033004e0fb40228ab7066a2b942238b9513aa132447f897515a20a242478d3d179218a404280b9016a19ec0968bb50c3618fc2f08e7f150205d40d581ad0a96011c1a7814b0cb618cc2fe83d519122f741c8818d19e1011e02380cb0b190116019802709922a044058ae480672b8457180ef15a2123c4ea8085051200ec4ba80ed01e6000c5068033038601142648a81179234f431481750cf6019c05c812d02b22ed430d83c50f263054190831f0196033463c85fd17b903be238803b01da0e8c0798ab712ea0be456e82cd000628344ea803315c601142648335146a104454040ed81e600140e18ae3008a132407780ed0ce903ce01d897515c613241788661150103be6a5842d158e11b4536403b8392354c01d8ce5156e009c5a684c913aa2b8c31c861301db19fc5e38a80807707540e184c913aa03b401d80ee81db03b4077c00515022b8457183e908aa116463f8a6c81db26e414d86130cfe2a045e38ae2809f00ac03f403f807e013a071c3fb0671037e634885e81b31ca43a1875504da1d4a05ece470a25025e29384510ab617ec3f686f1017901f66e581dc80df045c0a5406b80d601bc522839d16e501be1c28383143101ae5238b7707222dba02dc5f1083d015618c833680a3014402580fb00aa067c02d8535157d016e02580fb02fa016c29a839e80b7012c07d8055033e0e9429a8a1480a3312c502404b8376078c55d402f833a0144017804b056a0156164896e8097066c6c7402f80a22814025807f005d01461e7815c8097)))) (q (q (ReplayFast.packedGroup 6 0xfc19d408980c6002c1e78aab01460e641c98089007e2cfa044c063079e022405140af83d207f2015c0a9005602ba06eccd3188a07346ff40d9824e078201ac035149d035e0d78020805b00b405983550fdd034629785350351000600080d8817b00043ec40bb800202f2048c001012102be0008166815300043c440a78002236a050c0010221026e0008158812700040a5408b8002054a042c001055d01ce000833080e30004498406b80023602030c0010915016e00080d080b300043d2403380021f2a016c0010ff5008600080ec803700040b5401389de14fa000c1c70002004c23f883b000201dc00984d502de36fc10b800100ee21c4299801b0629007e634800880372e4c11f85f7032a2152009c4890001001e66f897c800300240538c69000212e45e68027090202bc192801b01e6045422284eb038e001c48d8021040e099a003c009000212e45e68481015e0c9407984e90c82132c27181c709d6006c18c8225004e11c46bc8c69014e14d420a841d066a053c0a8822b17a633cc22980930f26021404d8daf020e0a32000c009005a004c00e805b08fe135425a8d31192e14e4000823d00c10006004802d003a016c26a84b51a62007c00383cb00262ebc2158c3300d6038c23f8c970a7208b463480a701520024033805b000e0f2c43885ad005a007426a84b51a6231a4229801f00262ebc2158c3318fa01ac19c8413096e0164406800112ee255c64b839f07220e8c3e940018012016c26a84b7096a31f4003802d003a34c400f83cb00262ebc2158c3300d60ce42098059101a038c23f8c970a7208b421f8c6908a600040338033014e1324054893b18be02ec69e897280c3002402d8007005a007426a84b51a62007c1e58013175e10ac619806b192e21c42d68c6908a6019c01980a700c228640388073028613e408487da80e725f44b1895b128e0ee44ae407180ce01c2030c067001231a41d1820880b3001c004802d003a016c26a84b51a62007c1e58013175e10ac619806b0672104c071847f192e14e46348453096e21c42d68c7d00ce05540ab812900c209040be8467049e361411d822d09aa12a463e8067006601641b88877159e308403c405980ce002463480590f2e255c085868b04ed01c602c895680d7002443883351972370c20d405b805a00740098007001214a472b83370eb234c2016c0070796002402d802d0a5e14d40108529040e0dec00081e718d2071c09e84850902019c01980a7027216142a080ff164a070c2468759082e0ce41f68071027e1e2c2648c950b120a0430486030b8a19bc2b386ad09421a0c34085b30cda01ac2e089571386035c0454071899201cc71e844709421a0c34085b30cda01ac2e0803b140901ae56989d71a2625da02dc007005a071c0048c69014e04e4133402d800e31f420b805b00d600b42998070805b002463481c7005901c60048c69010208240338033014e286419484c91276317c37c856300f6255a035c05b09aa12d425b8c7d082e001c35280670066037428f820103ee00043be8c5f0ac6132449d86f9073e0b9c5e38491010601ec33d895712e2061c4b3405b800e1a9403383a2800f019c003805b01e2004c074805b001200cc078801301420b7c0a18017082a0fec0338071054e07441bc832d004e01aa078c05b00ce001c01980f100e20b1472b8b4481e3050464b85a08143016c0338007014203a643886ed135902860048067000e254c02d841507f601c4269802703a219cc08e8e5680b7002420a83fb17ea019c003803318d2029c3be80e900e20b143b480a50fa21efc3ed87d70dee09b405d833f1345001e00380a10ef9001e0508009077e10541fd806717ea00cc63480a701d201c40788673004e1f4c02d833704d20b0418c80bb000d016e1df80e9065a009c02d40f1877e028426980e9801210740a6806717ea31a405384c910e211fc26a85a10a7a12dc25a80dd01d20824133835d04ea05fc62f80010df209cc50340a180120efc20a83fb00ce2fd401982f305ea0b6c078887118fa13544d283690b5a2d7405040f1801200cc16d82f5077e10541fd806700e20b1449e829f09a6009c72b867301e22682038c009083a053c20a83fb00e219041538e550026007472b8d3081eb055c12840a38752002a04cc099018100e605180f480172a844b68181154e00e44b6800b02ca2a9203ac53f180e1052005caab19ca123c03a8aaf0882322c1798319126a2a8c22b81f308f21894338831f0b1e002c195403992da00e40c0c30900cd00e64b68039165a05960208ce502ca14fc6038e5a82cb3394171403992da00e459a8c8b19ca2d0455582f3063208c4111403992da2cd418c8ce5168201041848e49191635ac01c8b2b02ca0b520bdc25d04b6020207ac57301ea36b207cc4010147097c2b680f90a021414051857108290416082800e81f31404282846101f213520bcc0a7001105de0b487be82bb00cc076413b8afe11aa08ec04110a504360f38246821302cc034878a820b0d8c01140c9856e0882051c69f083203b2050c4b50219013e01380fb020a339455b83e3154e2fcc5278ae5141a2b74287804f0192033c58683c315b6135c6a1404f85a2013a042c0a3014201fc1368084804314d42428529020a314c010846302120cdc3ac80f3023a129c0e18192823b) (q (ReplayFast.packedGroup 6 0x7342b08015009a014c3ea87ab0c42084200ac047039a005201dcd7106d900561308255002900ae019844f004e00aa019c52f00762784039852f0066079c1968535008e09541f3803b143233945cb898114ee2a3457781730092020c14580cf081a16542d78c010f2900ee019832d00e614d4297804704aa0f9c196803303ce01cc672803b12fe277c53a8a1715162bb4041828b07220c6a01dc52f19ca113c01d894907ca25da01dc447065a14d401d89cd13860edc4eb403b888e33941968b970a6a14bc01981e700e6010c502803b13fe28045078049008a284c1c48565124a2eca022cce5172e343419a8a0d009e282a021c447008601145548a8315d229bc68683350336012456d8ad3009f01ec1fe83510dc101161458391019e01141db8a650092153c525404594c22a1c2068d0d066a131a021c4470aca04bc07b8133150500ce22780610a6a0cb4297804708661174019824b094d00ce22f80db015500ae141806b02c500966268271004a0b3417d83f7084e31340408cc3067205b447584b2804b0f3c040806700660a5402183f718a6330c21380d501a605b412e8161004202c438080251c5e00ac0014025804a08fa019c03500ce04ac6268033008a14d45a380bd10ea08b4073825d04ca026c00787db035e1bd430285ef03ea019c018804f13b615944ef404f809e2a2c2b28a86809f020c407809509222b02022c033189a019c02782b300e2099443a812b006a1f6c02282571746015c4898137012a2ac404185651631013e0338265006600d45a387db008a25b455984f90285011612e88c28067313403380270a6609745a388c300ce25b419d811e8053076c20c402380d2006200ec0eb17c1003e00e800f0f7e1dec0348028803b008c0048c730039008e007806700120fec3bd8033004611dc00e8295004201144d7814106a20d5c20983cb00fe041405a8147136d011600780670012101c1fd8071008a0ddc013800f00ce008c00e82950066013c4ac843708a633ca027c07f06ae25d2022c023003a0a541e58dae8047003c3df401d801e1efc3bd800500660d5c00c400f806602440078113001235e43e2801d0f9215141f783cf18d2396c1b98767023206c432d86530b8e1a8c0118021098a0aac33983350522039c098402389ea332200ec00f02261f1a007c3cf0f86003c1aa8018801f028c0048e4d01221dec0028295003a011405a8023095e003c18b830f161201dc413400f88e22e9c19d868f07f617fc0078c5900fd0076004877b000a0a540518055003a0c44187804f004e0cec1fd86970cf2220a00ec0090ef6001414a815d16120274081801d015a257c698409d8ef6001414a82c315ba048c506839b11050156004877b000a0a54051809100aa0ac4584809f08e20c5c0c5882680ab161c187847100aa0272051c0a300320d543e140a38ef6002414b8e4d083a053c28a83bb05621f2432083611cb602440028295009a062c18b8471004e028c02280b51c0e12bc0af86568147001414a809f1106349c092409f895e0d0c3178ba6812305e43e6408984c200d2043c25500690176299856280b7080c10081f715fa28544918a9a80b30f3c35f40578cce2a82023c207035200d201bc263006900660238179016600bc014801f00b2015c00c803702320514602404781ca015c00c836106c61904023405980ae006400f803707e605e4059405780ae002402d83fb1af2396c05c83510149015e02d80910166161c02c805709620f4400f80370196033402e803504b600a409e8c17190a1b9c3048601093a126c31885e30bf200246bc80b9013e06cc64d808704aa0d04062854307921374122405d803e016c02c805700ba00bc014813d046a0f0404480a48133096c01a40918012154407c405980120fec72d805b001235e405c84af0122007c01b80a5005e00a402c86ee8123016c04480a506a2002463580b8811300241fd8e5a80b311dc02e4035806a00bc3cb403582f21e9c02c803501120f3c04880c702d21d8c60b8609001217142ff8e5b052e0fb43cf87a301fa02fc2a283b112560d1424e81ce81231ffc044c0af18d2026404880c7011220a405180af0122162c0638d790f3e1d8c3d183f5182e04641d8849f0c120e4409040af81122062051c08902f2209204cc089102d024605480898012031c0b4827902f201642c58089006a35e463487a70f4605743b18ca104d9022602c80c70f3216e43ce4085983a009c48d406580ca0262031c3cf00cd00f64b6800b00cd00d6063802f0f2e00243cf8035007a018c0b4835502f21e9c3b1879d0f46319408985450c121e842ff81b080c70d5c3ff80de807b0d5c3cc40359af20fec72d8860805f1bfc36a8bf502f600f4038852f006a33441418171009a018c276837b06ee1ddc2d280d1040e0fec380802f1031018e01a803d0a5e183201ec067050605c40268cd1006a05e40df809b04b6094c00483fb01c2179406481910a2e27cc378803d1bca1664614403597ea05ec668806707da0a0c0b8804d02f20efc12e825b037e094c00483fb066a0384048803508a2021443487f505da146c7178293195a02a4086835700b900d613785390d2a27cc717851106920a4c0158034807b056c38082288017018c0058089015e0f3c1688aab140a00f45588449053a185432783c6807f) (ReplayFast.packedGroup 5 0x2b3c03c8e331b99001600e80630506005c01081af001e007401a822d03ee0804101826100ba040430285d50be600cc11c803b02fa317c49d86f905ce0e7c2488d8d09b6177c2ee8bb50b6619b433d84fd00a20a540028c01000d00ee11681a300461eac10983cb0fa900ce1e7801d802e03ec01a81f70402080c00e81af008e00cc0218141009600fc01d80451b1a177c30b86510c720f1c55d4043806a07dc1008203003a06bc023822d04c2096c00781010c0a17540214047929226044bc897f12fa25ac4ab88a712d1010e019822d052a010c01d80451c660012022ca85151a28046968a7880872bec0d28a8902fa38cc036403f80b62afa01dcaf3153a017c50b4033938627844e589dd1a5a2762016c023002f00bc05481790f16161c00c800f02d200246438c690ebe00b43c380170f0500b6054801907f635e43f587808057151c06e84f5183500a60178020803b096c010401b88ee0d5c03481690b16305c24e849b07ea182430186ef017e17142db866f0aea12b4046808f00ca03042b3814909ee00740984015879e00540428027090e000c0178053009a00840b18311092a146200ac00900060cdc00a8009000600fa00ac027079e002c0018047002a0e544548290802b014c3d7400380060054183844f004e02145eb801b04aa096c010841d082a14ec0a88163037a126409d83351a3a011a00dc015060e006c0bc8bf50ffe099a00dc0270006094c12b8081008e00840018015060e009c5eb841d00a6054427580d90379000e1418015001e0a5400d80050152162c17e815d198e06bc2958483045a113c672847100061bd43c289d50c02181c2fc868709a212a425784ab09e603bc0618849021e03fc0b4882b108e046c40780171089006e1418015060e008400d823f005205e45ff826680530054227810f09e6191c014401b8036005417e830708e208e41318021198e08b412a8261082a00b4007813d0b1209fc30485ff07da028404983fb00561d943b7868d0ee100ae00c858904fe18242e286050be6005c05b87bd0f621fdc1de806f041a084a00dc01505fa0c1c31a83d2802f305c30485ff0b8a0fd42a282bb12560e441a24015804e00cc00a8bd712360cb40238e5709d639ec00b807c802b0054019832d19ca006c01a802b01161ff2015c44f00c216945d780170af9006e2278263003500562278179002a006e03082550c86006c019841480370fec6854015803600542958033089e02ec01d401b802a00ac227801b00c21694604823e802b00cc196804712362f5c00a87db04c6096473d867c802b02f4015832d00661efc2c5801902ee0a0430285f3008e))) (q (ReplayFast.packedGroup 4 0x5a002c005002a0a0c0058009003e3664682800b800a000c0148089025614c41168471001614d4025801d10ee237c03c845b159d007610a801c8053003c0028531000614d40258017045a11c408086050baa00960d2817d003b00740504005805e0012010c02b0069007e0f38024803b138c01440138c7600a2005c1e71ad100261008034800b0014000800b001200d4008c00f046a005a004c005079e002410280128013001400083cf0016016409a804d0d32002408b87af05de0af2004c3cf008201d2003ca7b04862732002c001079e005c71780110ab10006000851d003e00140f38081000a079c0038017005a25f44ab8477014d001e000800503ce082450a8a17041202f42668a0c80030a0c03b83cf0012393414180010a660072000c283004206bc003800105a200140f380171ad2317c49d86f91b1a177c30b86391c5600742b880970d6621a200ec00503ce1b02003c2830042003c000800503ce08b408086050bde001c07381f503e213d40e680390a2635bc07a81bc800f00840d78001172e005c62f897b12761be42488d8d101e176c32f812f0ba2255c0c489fe8003001472d80070506079c0008021047e06dc10d8219082615bc3534007800a357414180011cb600140f3869b000e025c18b4007804206bc002887706e2) (q (ReplayFast.packedGroup 2 0x19bc09e80bd0ed21edc3e983f50041000e0028067002e008c06b8969001e000400c804d002625c4143800900060e8a004c97f129236345da867b0bbe185c0ba8491006225bc4078449050a128400d84a48003000429a800d00020a0c00780270a6a000c238822d009600242eb8607025a09ea004c04b004a) (ReplayFast.packedGroup 1 0x2f0002000c008803d1562035c00340038132003c01b8001000a021c044813d000602f43ed8c650c12180430185c50bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19789 : (runProg 6 (evenMask 217) (s19789,get4 s19789 0) p19789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h112 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5105,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z1326 94),(R (R (R Z7038 u18 18) u82 82) u85 85),(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2382,Z3614⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z5722 u38 38),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R (R Z7195 u18 18) u82 82) u85 85) u104 104),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u124 Z2678 124),Z3814⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z6206 u18 18) u82 82) u104 104),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1852,(R Z7295 u85 85),Z1852,Z1852⟩,(R u124 Z2992 124),(R Z4602 u38 38)⟩,⟨⟨Z924,(R (R Z6763 u18 18) u82 82),Z924,Z924⟩,⟨Z2138,(R Z7826 u104 104),Z2138,Z2138⟩,(R u127 Z3259 127),(R (R (R Z4929 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5230 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1387,Z7067,Z1387,Z1387⟩,(R u49 Z2514 49),Z3647⟩,⟨⟨(R u79 Z328 79),Z5780,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1750,(R (R Z7228 u18 18) u82 82),Z1750,Z1750⟩,(R (R Z2776 u22 22) u38 38),Z3868⟩,⟨⟨(R u79 Z657 79),(R Z6486 u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),Z7647,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3063 127),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z990,Z6850,Z990,Z990⟩,Z2154,Z3328,(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5277 u38 38) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1447,(R Z7135 u118 118),Z1447,Z1447⟩,(R u49 Z2542 49),Z3701⟩,⟨⟨(R Z378 u24 24),Z6011,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1796,(R (R (R Z7255 u18 18) u82 82) u118 118),Z1796,Z1796⟩,(R u127 Z2849 127),(R (R Z4050 u12 12) u76 76)⟩,⟨⟨Z710,(R Z6683 u118 118),Z710,Z710⟩,⟨Z2001,(R Z7685 u118 118),Z2001,Z2001⟩,Z3124,Z4828⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6882,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R (R Z2263 u48 48) u60 60),Z3420,(R (R (R Z5003 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨Z139,Z5543,Z139,Z139⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R (R Z7173 u18 18) u82 82) u85 85),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u113 Z2623 113),Z3756⟩,⟨⟨(R u65 Z450 65),Z6159,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1826,(R (R (R Z7275 u18 18) u82 82) u104 104),Z1826,Z1826⟩,(R u113 Z2940 113),(R (R Z4118 u12 12) u76 76)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6745,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2083,Z7765,Z2083,Z2083⟩,Z3177,(R (R Z4906 u12 12) u76 76)⟩,⟨⟨Z1285,(R (R (R Z6916 u18 18) u70 70) u82 82),Z1285,Z1285⟩,Z2330,Z3525,(R (R (R Z5023 u12 12) u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5177 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,(R (R Z7044 u18 18) u82 82),Z1341,Z1341⟩,(R u112 Z2390 112),Z3618⟩,⟨⟨(R u65 Z238 65),(R Z5737 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7199 u18 18) u82 82) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 Z2690 124),Z3826⟩,⟨⟨(R u79 Z550 79),(R (R Z6214 u18 18) u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1859,Z7356,Z1859,Z1859⟩,(R u124 Z3006 124),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z940,Z6820,Z940,Z940⟩,⟨Z2142,(R Z7835 u118 118),Z2142,Z2142⟩,(R u63 Z3268 63),(R (R (R Z4934 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5248 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1392,(R Z7100 u104 104),Z1392,Z1392⟩,(R u113 Z2526 113),Z3666⟩,⟨⟨(R u79 Z340 79),(R Z5804 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1759 u106 106),(R (R Z7232 u18 18) u82 82),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2806,Z3879⟩,⟨⟨Z669,Z6551,Z669,Z669⟩,⟨Z1911,Z7657,Z1911,Z1911⟩,(R u124 Z3105 124),Z4758⟩,⟨⟨(R Z995 u24 24),Z6855,(R Z995 u24 24),(R Z995 u24 24)⟩,Z2191,Z3357,(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5291 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1479 94),(R Z7152 u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u49 Z2547 49),Z3718⟩,⟨⟨Z406,(R (R (R Z6034 u18 18) u70 70) u82 82),Z406,Z406⟩,⟨Z1813,(R (R Z7259 u18 18) u82 82),Z1813,Z1813⟩,Z2859,(R (R Z4066 u12 12) u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7749 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3136 63),(R Z4852 u106 106)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u112 Z2273 112),Z3460,(R (R Z5007 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z5551 u38 38),Z160,Z160⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7179 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2634 113),Z3769⟩,⟨⟨Z465,(R (R (R Z6174 u18 18) u82 82) u85 85),Z465,Z465⟩,⟨Z1830,(R (R Z7279 u18 18) u82 82),Z1830,Z1830⟩,(R u113 Z2952 113),(R Z4214 u84 84)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6749 u18 18) u82 82) u85 85),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2096,(R Z7779 u104 104),Z2096,Z2096⟩,(R Z3201 u30 30),(R (R Z4911 u12 12) u76 76)⟩,⟨⟨Z1291,(R (R Z6975 u70 70) u104 104),Z1291,Z1291⟩,(R Z2345 u111 111),Z3553,(R (R (R Z5029 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5222 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1364,(R (R Z7048 u18 18) u82 82),Z1364,Z1364⟩,(R u63 (R u15 Z2421 15) 63),Z3633⟩,⟨⟨(R Z268 u22 22),(R (R Z5754 u38 38) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7217 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2707 49),Z3832⟩,⟨⟨(R u79 Z557 79),(R (R Z6222 u18 18) u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1866 u104 104),Z7387,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u127 (R u124 Z3045 124) 127),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z6827 u118 118),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2146,Z7843,Z2146,Z2146⟩,Z3319,(R (R (R Z4957 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5261 u84 84) u106 106),Z35,Z35⟩,⟨Z1396,Z7113,Z1396,Z1396⟩,(R u113 Z2530 113),Z3686⟩,⟨⟨(R u79 Z346 79),Z5867,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1765,(R (R (R Z7236 u18 18) u82 82) u118 118),Z1765,Z1765⟩,(R u63 Z2815 63),(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R Z694 u30 30),Z6587,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1922,(R Z7668 u104 104),Z1922,Z1922⟩,(R u124 Z3112 124),(R Z4774 u84 84)⟩,⟨⟨Z1141,(R (R Z6867 u104 104) u118 118),Z1141,Z1141⟩,Z2224,Z3376,(R (R Z4986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5464 u38 38),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1499 u85 85),Z7160,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u113 Z2575 113),Z3730⟩,⟨⟨(R u1 Z426 1),(R Z6083 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1818,(R (R (R Z7265 u18 18) u82 82) u104 104),Z1818,Z1818⟩,(R Z2884 u24 24),(R (R Z4082 u12 12) u76 76)⟩,⟨⟨(R u79 Z744 79),(R (R Z6724 u70 70) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2036,Z7754,Z2036,Z2036⟩,(R u127 Z3153 127),(R Z4861 u106 106)⟩,⟨⟨Z1259,(R (R (R Z6908 u18 18) u70 70) u82 82),Z1259,Z1259⟩,Z2295,Z3500,(R (R Z5013 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5569 u106 106),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7184 u18 18) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2647,Z3793⟩,⟨⟨(R Z481 u12 12),(R (R Z6186 u18 18) u82 82),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1834,(R (R Z7284 u18 18) u82 82),Z1834,Z1834⟩,(R u113 Z2958 113),(R Z4554 u38 38)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z6755 u18 18) u82 82),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2108,Z7784,Z2108,Z2108⟩,(R u94 Z3222 94),(R (R Z4916 u12 12) u76 76)⟩,⟨⟨(R (R Z1309 u18 18) u30 30),(R Z6995 u70 70),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,Z2355,Z3569,(R (R (R Z5037 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5226 u38 38) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,(R (R Z7052 u18 18) u82 82),Z1375,Z1375⟩,(R (R u112 (R Z2503 u111 111) 112) u128 128),Z3641⟩,⟨⟨(R u15 Z305 15),Z5763,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1734 u38 38),(R (R Z7223 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2750 u85 85) u118 118),Z3849⟩,⟨⟨(R u15 Z622 15),(R (R Z6230 u18 18) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z7433 u85 85),Z1871,Z1871⟩,(R u127 Z3056 127),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z969,Z6843,Z969,Z969⟩,Z2150,Z3324,(R (R Z4969 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5271 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u124 Z1424 124),Z7131,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u113 Z2536 113),Z3691⟩,⟨⟨Z364,(R (R Z5963 u18 18) u82 82),Z364,Z364⟩,⟨Z1786,(R (R Z7251 u18 18) u82 82),Z1786,Z1786⟩,(R u127 Z2840 127),Z3994⟩,⟨⟨(R u94 Z703 94),Z6663,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z7676 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R (R u124 Z3119 124) u128 128),Z4815⟩,⟨⟨(R u88 Z1162 88),Z6873,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2238 u111 111),Z3399,(R (R (R Z4993 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5537,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z7165 u118 118),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u49 Z2598 49),Z3739⟩,⟨⟨(R u65 Z441 65),Z6131,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1822,(R (R Z7271 u18 18) u82 82),Z1822,Z1822⟩,(R u49 Z2920 49),(R (R (R Z4094 u12 12) u76 76) u106 106)⟩,⟨⟨(R u79 Z749 79),Z6738,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2051 u38 38) u48 48),Z7759,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R u127 Z3164 127),(R Z4871 u38 38)⟩,⟨⟨Z1265,(R (R (R Z6912 u18 18) u70 70) u82 82),Z1265,Z1265⟩,Z2326,Z3517,(R (R Z5018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5656 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1606,(R (R (R Z7189 u18 18) u82 82) u85 85),Z1606,Z1606⟩,(R Z2668 u60 60),Z3799⟩,⟨⟨(R Z485 u12 12),(R (R Z6198 u18 18) u82 82),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1838,(R (R Z7289 u18 18) u82 82),Z1838,Z1838⟩,Z2984,Z4578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6759 u18 18) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),(R Z7794 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3253 127),(R (R (R Z4925 u12 12) u76 76) u84 84)⟩,⟨⟨Z1317,(R Z7022 u70 70),Z1317,Z1317⟩,(R (R Z2372 u38 38) u48 48),Z3589,(R (R Z5048 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5141 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1327 94),(R (R Z7040 u18 18) u82 82),(R u94 Z1327 94),(R u94 Z1327 94)⟩,Z2383,Z3615⟩,⟨⟨(R u1 Z200 1),(R Z5725 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z7196 u18 18) u82 82) u85 85),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R u124 Z2681 124),Z3816⟩,⟨⟨(R Z510 u106 106),(R (R (R Z6207 u18 18) u82 82) u104 104),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1853,Z7333,Z1853,Z1853⟩,(R u124 Z2995 124),(R Z4610 u38 38)⟩,⟨⟨Z925,Z6767,Z925,Z925⟩,⟨Z2139,(R (R Z7830 u104 104) u118 118),Z2139,Z2139⟩,(R u127 Z3261 127),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5232 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1388,(R Z7070 u85 85),Z1388,Z1388⟩,(R u49 Z2518 49),Z3661⟩,⟨⟨(R u79 Z331 79),(R (R Z5789 u38 38) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1751,(R (R Z7229 u18 18) u82 82),Z1751,Z1751⟩,(R (R Z2777 u22 22) u38 38),Z3873⟩,⟨⟨(R u79 Z658 79),Z6535,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1899,Z7649,Z1899,Z1899⟩,(R u124 Z3099 124),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z6851,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,Z2155,Z3351,(R (R Z4974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5282 u38 38) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1464,Z7136,Z1464,Z1464⟩,(R u49 Z2543 49),Z3703⟩,⟨⟨(R u88 Z385 88),Z6015,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1808,(R (R Z7256 u18 18) u82 82),Z1808,Z1808⟩,(R u127 Z2850 127),(R (R (R Z4054 u12 12) u76 76) u84 84)⟩,⟨⟨(R u94 Z716 94),(R Z6695 u118 118),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2002,(R Z7734 u104 104),Z2002,Z2002⟩,(R u63 Z3125 63),Z4849⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R (R Z2266 u12 12) u60 60),Z3452,(R (R Z5004 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z5545,Z141,Z141⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z7175 u18 18) u82 82),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u113 Z2624 113),Z3763⟩,⟨⟨(R u65 Z452 65),(R Z6163 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1827,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z1827,Z1827⟩,(R u113 Z2943 113),(R Z4122 u84 84)⟩,⟨⟨Z758,(R Z6746 u118 118),Z758,Z758⟩,⟨Z2084,Z7767,Z2084,Z2084⟩,Z3182,(R (R Z4907 u12 12) u76 76)⟩,⟨⟨Z1286,(R Z6920 u70 70),Z1286,Z1286⟩,Z2331,Z3536,(R (R (R Z5024 u12 12) u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5182,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1343,(R (R Z7045 u18 18) u82 82),Z1343,Z1343⟩,(R Z2399 u106 106),Z3619⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z5740,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2696 u84 84),Z3829⟩,⟨⟨(R u79 Z551 79),(R (R Z6215 u18 18) u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1860,Z7357,Z1860,Z1860⟩,(R Z3016 u106 106),(R (R (R Z4734 u12 12) u76 76) u84 84)⟩,⟨⟨Z941,(R Z6822 u104 104),Z941,Z941⟩,⟨Z2143,Z7836,Z2143,Z2143⟩,(R u63 Z3273 63),(R (R (R Z4936 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5250 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1393,Z7104,Z1393,Z1393⟩,(R u113 Z2527 113),Z3668⟩,⟨⟨(R u79 Z341 79),(R Z5808 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1760 u106 106),(R (R Z7233 u18 18) u82 82),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u63 Z2808 63),Z3880⟩,⟨⟨Z671,Z6555,Z671,Z671⟩,⟨Z1918,(R Z7658 u118 118),Z1918,Z1918⟩,(R u124 Z3106 124),(R Z4761 u106 106)⟩,⟨⟨(R Z1046 u22 22),(R Z6863 u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2212,Z3372,(R (R Z4981 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5295 u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1480 94),(R Z7153 u104 104),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u49 Z2549 49),Z3725⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1814,(R (R Z7260 u18 18) u82 82),Z1814,Z1814⟩,Z2860,(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z6715 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7751 u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3140 63),Z4853⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u124 (R u112 Z2274 112) 124),Z3465,(R (R Z5009 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z5556 u38 38),Z164,Z164⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7180 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2635 113),Z3771⟩,⟨⟨Z466,(R (R (R Z6175 u18 18) u82 82) u85 85),Z466,Z466⟩,⟨Z1831,(R (R Z7280 u18 18) u82 82),Z1831,Z1831⟩,(R u113 Z2953 113),Z4502⟩,⟨⟨(R u79 Z786 79),(R (R Z6751 u18 18) u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2102,(R (R Z7780 u104 104) u118 118),Z2102,Z2102⟩,Z3209,(R (R (R Z4912 u12 12) u38 38) u76 76)⟩,⟨⟨Z1292,(R Z6976 u70 70),Z1292,Z1292⟩,(R Z2347 u111 111),Z3559,(R (R Z5030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5223 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1366,(R (R Z7049 u18 18) u82 82),Z1366,Z1366⟩,(R u112 Z2493 112),Z3635⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5756 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7218 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2719 49),Z3842⟩,⟨⟨(R Z562 u76 76),(R (R Z6223 u18 18) u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1867 u104 104),(R Z7428 u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u127 (R u124 Z3049 124) 127),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z965 u84 84),Z6839,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2147,Z7850,Z2147,Z2147⟩,Z3320,(R (R (R Z4959 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5268 u38 38) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1399,(R Z7116 u118 118),Z1399,Z1399⟩,(R u113 Z2531 113),Z3688⟩,⟨⟨Z353,(R Z5955 u70 70),Z353,Z353⟩,⟨Z1782,(R (R Z7237 u18 18) u82 82),Z1782,Z1782⟩,(R u63 Z2826 63),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z695 u30 30),(R Z6595 u118 118),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,(R Z7670 u104 104),Z1923,Z1923⟩,(R u124 Z3113 124),(R Z4776 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R Z6868 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2229,Z3378,(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5466 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z7161 u118 118),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R (R Z2593 u82 82) u118 118),Z3733⟩,⟨⟨(R u65 Z434 65),(R (R Z6095 u70 70) u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1819,(R (R Z7266 u18 18) u82 82),Z1819,Z1819⟩,(R u88 Z2892 88),(R (R (R Z4086 u12 12) u38 38) u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z6726 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2037,Z7756,Z2037,Z2037⟩,(R u127 Z3154 127),Z4863⟩,⟨⟨Z1261,(R (R (R Z6909 u18 18) u70 70) u82 82),Z1261,Z1261⟩,Z2316,Z3506,(R (R (R Z5014 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨Z174,Z5598,Z174,Z174⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7185 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2653,Z3794⟩,⟨⟨(R Z482 u12 12),(R (R Z6187 u18 18) u82 82),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1835,(R (R (R Z7285 u18 18) u82 82) u118 118),Z1835,Z1835⟩,Z2961,Z4558⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6756 u18 18) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2109,Z7786,Z2109,Z2109⟩,(R (R Z3224 u118 118) u128 128),(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R Z1311 u30 30),(R Z6996 u70 70),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2358,Z3575,(R (R (R Z5039 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5227 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1376,Z7058,Z1376,Z1376⟩,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z3642⟩,⟨⟨(R u15 Z308 15),(R Z5769 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1735 u38 38),(R (R Z7224 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2755,Z3854⟩,⟨⟨(R u15 Z634 15),(R (R Z6231 u18 18) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1892 u38 38),Z7643,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3057 127),(R (R (R Z4744 u12 12) u76 76) u106 106)⟩,⟨⟨Z978,Z6845,Z978,Z978⟩,Z2151,Z3325,(R (R (R Z4970 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5272 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u124 Z1427 124),Z7132,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u113 Z2538 113),Z3692⟩,⟨⟨Z366,Z5982,Z366,Z366⟩,⟨Z1787,(R (R Z7252 u18 18) u82 82),Z1787,Z1787⟩,(R u127 Z2841 127),Z4006⟩,⟨⟨Z704,(R Z6667 u118 118),Z704,Z704⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z7677,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R (R u124 Z3120 124) u128 128),Z4818⟩,⟨⟨(R u88 Z1165 88),Z6875,(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R Z2240 u111 111),Z3412,(R (R (R Z4995 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5539,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z7166,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R u49 Z2610 49),Z3741⟩,⟨⟨(R u65 Z446 65),Z6147,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1823,(R (R (R Z7272 u18 18) u82 82) u104 104),Z1823,Z1823⟩,(R u49 Z2921 49),(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R u79 Z751 79),Z6739,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z7761 u118 118),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u127 Z3165 127),(R Z4884 u106 106)⟩,⟨⟨Z1274,(R (R (R Z6913 u18 18) u70 70) u82 82),Z1274,Z1274⟩,Z2327,Z3519,(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5710 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z7190 u18 18) u82 82) u85 85),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2670,Z3810⟩,⟨⟨(R Z506 u76 76),(R (R Z6199 u18 18) u82 82),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1846,(R (R (R Z7290 u18 18) u82 82) u118 118),Z1846,Z1846⟩,(R Z2986 u60 60),(R (R Z4593 u38 38) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6760 u18 18) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2133 u106 106),Z7795,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3254 127),(R (R (R Z4926 u12 12) u76 76) u84 84)⟩,⟨⟨(R u94 Z1320 94),(R Z7026 u70 70),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u112 Z2376 112),Z3591,(R (R Z5055 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5148 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1333 94),(R (R Z7041 u18 18) u82 82),(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u112 Z2388 112),Z3616⟩,⟨⟨(R u1 Z201 1),(R Z5733 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7197 u18 18) u82 82) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 Z2684 124),Z3817⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z6210 u18 18) u82 82),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1854,(R Z7336 u104 104),Z1854,Z1854⟩,(R u124 Z3002 124),Z4707⟩,⟨⟨Z926,(R Z6781 u85 85),Z926,Z926⟩,⟨Z2140,(R Z7831 u104 104),Z2140,Z2140⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R (R Z4931 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5234 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,(R Z7074 u85 85),Z1389,Z1389⟩,(R u49 Z2524 49),Z3663⟩,⟨⟨(R u79 Z334 79),(R Z5791 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1754,(R (R Z7230 u18 18) u82 82),Z1754,Z1754⟩,(R (R Z2778 u22 22) u38 38),Z3874⟩,⟨⟨(R u79 Z659 79),Z6539,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1900,Z7651,Z1900,Z1900⟩,(R u124 Z3100 124),Z4754⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z6853,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,Z2156,Z3352,(R (R Z4976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5285 u84 84) u106 106),Z88,Z88⟩,⟨(R Z1470 u30 30),Z7139,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u49 Z2544 49),Z3704⟩,⟨⟨(R u88 Z396 88),(R Z6023 u118 118),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1809,(R (R Z7257 u18 18) u82 82),Z1809,Z1809⟩,(R u127 Z2852 127),(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R Z719 u70 70),(R Z6703 u118 118),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2015,Z7736,Z2015,Z2015⟩,(R u63 Z3127 63),(R Z4850 u38 38)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6889 u70 70),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R (R (R Z2267 u12 12) u48 48) u60 60),Z3456,(R (R (R Z5005 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨Z147,Z5546,Z147,Z147⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z7176 u18 18) u82 82),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u113 Z2632 113),Z3765⟩,⟨⟨Z455,(R (R Z6170 u18 18) u82 82),Z455,Z455⟩,⟨Z1828,(R (R (R Z7277 u18 18) u82 82) u104 104),Z1828,Z1828⟩,(R u113 Z2946 113),Z4178⟩,⟨⟨(R u15 Z760 15),Z6747,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2090,(R Z7776 u104 104),Z2090,Z2090⟩,Z3194,(R (R Z4909 u12 12) u76 76)⟩,⟨⟨Z1287,(R Z6929 u70 70),Z1287,Z1287⟩,Z2341,Z3540,(R (R (R Z5026 u12 12) u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5186,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1355,(R (R (R Z7046 u18 18) u82 82) u104 104),Z1355,Z1355⟩,(R u63 (R u15 Z2417 15) 63),Z3620⟩,⟨⟨Z249,Z5744,Z249,Z249⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7201 u18 18) u82 82) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2700,Z3830⟩,⟨⟨(R u79 Z555 79),(R (R Z6218 u18 18) u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1864,Z7361,Z1864,Z1864⟩,Z3018,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z960,Z6824,Z960,Z960⟩,⟨Z2144,Z7837,Z2144,Z2144⟩,Z3317,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5258 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,Z7108,Z1394,Z1394⟩,(R u113 Z2528 113),Z3670⟩,⟨⟨(R u79 Z343 79),(R Z5838 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1762 u106 106),(R (R Z7234 u18 18) u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u63 Z2811 63),Z3881⟩,⟨⟨Z676,Z6559,Z676,Z676⟩,⟨Z1919,(R Z7665 u118 118),Z1919,Z1919⟩,(R u124 Z3107 124),(R Z4770 u84 84)⟩,⟨⟨(R Z1048 u22 22),(R Z6864 u104 104),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2217,Z3373,(R (R (R Z4982 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5306 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1483 94),(R Z7155 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u113 Z2569 113),Z3726⟩,⟨⟨(R u1 Z414 1),(R Z6067 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1815,(R (R Z7262 u18 18) u82 82),Z1815,Z1815⟩,Z2871,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z6719 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7752 u104 104) u118 118),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3151 127),Z4854⟩,⟨⟨Z1235,(R (R (R Z6905 u18 18) u70 70) u82 82),Z1235,Z1235⟩,(R u124 Z2276 124),Z3467,(R (R Z5011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5559 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2636 113),Z3773⟩,⟨⟨Z478,(R (R Z6182 u18 18) u82 82),Z478,Z478⟩,⟨Z1832,(R (R (R Z7281 u18 18) u82 82) u118 118),Z1832,Z1832⟩,(R u113 Z2955 113),Z4542⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z6752 u18 18) u82 82),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2104,(R Z7781 u104 104),Z2104,Z2104⟩,(R u94 Z3210 94),(R (R (R Z4914 u12 12) u76 76) u106 106)⟩,⟨⟨Z1298,(R Z6979 u70 70),Z1298,Z1298⟩,Z2348,Z3561,(R (R Z5031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5224 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,(R (R Z7050 u18 18) u82 82),Z1369,Z1369⟩,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z3637⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5758 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1712,(R (R (R Z7220 u18 18) u82 82) u104 104),Z1712,Z1712⟩,(R u113 Z2738 113),Z3847⟩,⟨⟨(R u15 Z620 15),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1869 u104 104),(R Z7431 u85 85),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u127 (R u124 Z3050 124) 127),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z6841 u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2148,Z3321,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5269 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1405,Z7117,Z1405,Z1405⟩,(R u113 Z2533 113),Z3689⟩,⟨⟨Z354,Z5959,Z354,Z354⟩,⟨Z1783,(R (R Z7248 u18 18) u82 82),Z1783,Z1783⟩,(R u127 Z2834 127),(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R Z696 u30 30),(R Z6623 u118 118),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1955,(R (R Z7671 u104 104) u118 118),Z1955,Z1955⟩,(R u124 Z3117 124),(R (R Z4777 u84 84) u106 106)⟩,⟨⟨(R Z1154 u24 24),Z6869,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2236 u111 111),Z3380,(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5532,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z7162,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,Z2594,Z3735⟩,⟨⟨(R u65 Z437 65),(R (R Z6102 u18 18) u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1820,(R (R Z7267 u18 18) u82 82),Z1820,Z1820⟩,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z4088 u12 12) u38 38) u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z6728 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2040,(R Z7757 u118 118),Z2040,Z2040⟩,(R u127 Z3162 127),Z4867⟩,⟨⟨Z1262,(R (R (R (R Z6910 u18 18) u70 70) u82 82) u104 104),Z1262,Z1262⟩,Z2318,Z3510,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,(R Z5608 u38 38),Z180,Z180⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2654,Z3795⟩,⟨⟨(R Z483 u12 12),(R (R Z6194 u18 18) u82 82),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1836,(R (R Z7286 u18 18) u82 82),Z1836,Z1836⟩,Z2965,(R Z4561 u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,Z7788,Z2121,Z2121⟩,(R u63 Z3238 63),(R (R (R Z4923 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z1314 u18 18) u30 30),(R Z7000 u70 70),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,Z2367,Z3581,(R (R (R Z5041 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5228 u84 84) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,Z7062,Z1381,Z1381⟩,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z3644⟩,⟨⟨(R u15 Z309 15),(R Z5773 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1736,(R (R (R Z7225 u18 18) u82 82) u118 118),Z1736,Z1736⟩,Z2764,Z3861⟩,⟨⟨(R u79 Z647 79),(R Z6302 u85 85),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),(R Z7645 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3061 127),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z979,Z6847,Z979,Z979⟩,Z2152,Z3326,(R (R Z4971 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5274 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u124 Z1433 124),Z7133,(R u124 Z1433 124),(R u124 Z1433 124)⟩,(R u113 Z2540 113),Z3694⟩,⟨⟨Z368,Z5991,Z368,Z368⟩,⟨Z1788,(R (R Z7253 u18 18) u82 82),Z1788,Z1788⟩,(R u127 Z2846 127),Z4010⟩,⟨⟨(R u94 Z707 94),Z6675,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1977,(R Z7680 u118 118),Z1977,Z1977⟩,(R (R u124 Z3122 124) u128 128),(R Z4819 u106 106)⟩,⟨⟨(R Z1181 u85 85),Z6877,(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R Z2241 u111 111),Z3417,(R (R Z4997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5541,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z7167,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u113 Z2621 113),Z3745⟩,⟨⟨(R u65 Z447 65),Z6151,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1824,(R (R (R Z7273 u18 18) u82 82) u104 104),Z1824,Z1824⟩,(R u49 Z2927 49),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u79 Z752 79),Z6740,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2054 u38 38) u48 48),Z7762,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u127 Z3166 127),(R Z4888 u106 106)⟩,⟨⟨Z1282,(R (R (R Z6914 u18 18) u70 70) u82 82),Z1282,Z1282⟩,Z2328,Z3522,(R (R (R Z5021 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5717 u38 38),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z7193 u18 18) u82 82) u85 85),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R Z2671 u60 60),Z3811⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z6203 u18 18) u82 82),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1847,(R (R Z7291 u18 18) u82 82),Z1847,Z1847⟩,(R Z2989 u60 60),(R (R Z4594 u38 38) u106 106)⟩,⟨⟨Z917,(R (R Z6761 u18 18) u82 82),Z917,Z917⟩,⟨(R Z2134 u106 106),(R Z7820 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3256 127),(R (R (R Z4927 u12 12) u76 76) u84 84)⟩,⟨⟨(R u94 Z1321 94),(R Z7030 u70 70),(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u112 Z2377 112),Z3595,(R Z5072 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5150 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1338 u82 82),(R (R Z7043 u18 18) u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u112 Z2389 112),Z3617⟩,⟨⟨(R u1 Z213 1),(R Z5735 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7198 u18 18) u82 82) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z2687 124),Z3823⟩,⟨⟨(R u15 Z531 15),(R (R Z6211 u18 18) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1858,(R Z7341 u118 118),Z1858,Z1858⟩,(R u124 Z3004 124),Z4726⟩,⟨⟨Z937,Z6819,Z937,Z937⟩,⟨Z2141,(R (R Z7832 u104 104) u118 118),Z2141,Z2141⟩,(R u63 Z3266 63),(R (R (R Z4932 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5237 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1390,(R (R Z7075 u85 85) u104 104),Z1390,Z1390⟩,(R u113 Z2525 113),Z3665⟩,⟨⟨(R u79 Z335 79),(R (R Z5799 u38 38) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1757,(R (R (R Z7231 u18 18) u82 82) u104 104),Z1757,Z1757⟩,(R (R Z2779 u22 22) u38 38),Z3875⟩,⟨⟨(R u79 Z660 79),Z6547,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1901,(R Z7653 u104 104),Z1901,Z1901⟩,(R u124 Z3101 124),Z4757⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R Z6854 u118 118),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,Z2189,Z3353,(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5287 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1471 u30 30),Z7140,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u49 Z2546 49),Z3706⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z6031 u70 70),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1812,(R (R (R Z7258 u18 18) u82 82) u104 104),Z1812,Z1812⟩,Z2855,(R (R Z4063 u12 12) u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z6713 u70 70),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2016,Z7738,Z2016,Z2016⟩,(R u63 Z3128 63),Z4851⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R (R (R Z2268 u12 12) u48 48) u60 60),Z3458,(R (R Z5006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z148,Z5550,Z148,Z148⟩,⟨(R u94 Z1549 94),(R (R Z7178 u18 18) u82 82),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u113 Z2633 113),Z3767⟩,⟨⟨Z459,(R (R Z6171 u18 18) u82 82),Z459,Z459⟩,⟨Z1829,(R (R Z7278 u18 18) u82 82),Z1829,Z1829⟩,(R u113 Z2947 113),(R Z4210 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z6748 u18 18) u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2095,(R Z7777 u104 104),Z2095,Z2095⟩,(R Z3200 u30 30),(R (R Z4910 u12 12) u76 76)⟩,⟨⟨Z1288,(R Z6972 u70 70),Z1288,Z1288⟩,(R Z2344 u111 111),Z3542,(R (R (R Z5028 u12 12) u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5191,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1357,(R (R Z7047 u18 18) u82 82),Z1357,Z1357⟩,(R u63 (R u15 Z2420 15) 63),Z3632⟩,⟨⟨Z258,(R Z5753 u38 38),Z258,Z258⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7215 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2706 49),Z3831⟩,⟨⟨(R u79 Z556 79),(R (R Z6219 u18 18) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1865 u104 104),(R Z7363 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u63 Z3037 63),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z961,Z6826,Z961,Z961⟩,⟨Z2145,Z7841,Z2145,Z2145⟩,Z3318,(R (R Z4956 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5260 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1395,Z7112,Z1395,Z1395⟩,(R u113 Z2529 113),Z3680⟩,⟨⟨(R u79 Z344 79),(R Z5846 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1763 u106 106),(R (R Z7235 u18 18) u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u63 Z2814 63),Z3884⟩,⟨⟨Z689,(R Z6563 u118 118),Z689,Z689⟩,⟨Z1920,(R Z7667 u104 104),Z1920,Z1920⟩,(R u124 Z3111 124),(R Z4773 u84 84)⟩,⟨⟨Z1129,(R Z6866 u104 104),Z1129,Z1129⟩,Z2223,Z3375,(R (R (R Z4984 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5454,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1492,Z7158,Z1492,Z1492⟩,(R u113 Z2570 113),Z3729⟩,⟨⟨(R u1 Z415 1),(R Z6079 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1817,(R (R Z7264 u18 18) u82 82),Z1817,Z1817⟩,(R Z2883 u24 24),(R (R Z4078 u12 12) u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6722 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7753 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3152 127),(R Z4859 u38 38)⟩,⟨⟨Z1236,(R (R (R Z6907 u18 18) u70 70) u82 82),Z1236,Z1236⟩,(R u124 (R u112 Z2285 112) 124),Z3498,(R (R (R Z5012 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5563,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7182 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2645,Z3774⟩,⟨⟨(R Z480 u12 12),(R (R Z6183 u18 18) u82 82),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1833,(R (R Z7282 u18 18) u82 82),Z1833,Z1833⟩,(R u113 Z2956 113),(R Z4553 u38 38)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z6754 u18 18) u82 82),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2107,Z7782,Z2107,Z2107⟩,(R u94 Z3213 94),(R (R Z4915 u12 12) u76 76)⟩,⟨⟨Z1304,(R (R Z6994 u70 70) u104 104),Z1304,Z1304⟩,Z2354,Z3566,(R (R Z5035 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5225 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,(R (R (R Z7051 u18 18) u82 82) u118 118),Z1370,Z1370⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),Z3639⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5761 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1733 u38 38),(R (R Z7222 u18 18) u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2743 113),Z3848⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1870 u104 104),(R (R Z7432 u85 85) u118 118),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u127 (R u124 Z3051 124) 127),(R (R (R Z4742 u12 12) u38 38) u76 76)⟩,⟨⟨(R Z967 u84 84),Z6842,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2149,Z3323,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5270 u84 84) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z7130 u104 104),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,(R u113 Z2534 113),Z3690⟩,⟨⟨Z357,(R (R Z5962 u18 18) u82 82),Z357,Z357⟩,⟨Z1785,(R (R (R Z7250 u18 18) u82 82) u104 104),Z1785,Z1785⟩,(R u127 Z2837 127),Z3979⟩,⟨⟨(R Z697 u30 30),Z6655,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z7673,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R (R u124 Z3118 124) u128 128),Z4803⟩,⟨⟨(R u88 Z1161 88),Z6871,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R Z2237 u111 111),Z3397,(R (R Z4992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5535 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z7164,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R u49 Z2597 49),Z3738⟩,⟨⟨(R u65 Z440 65),(R (R Z6103 u18 18) u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1821,(R (R Z7269 u18 18) u82 82),Z1821,Z1821⟩,Z2912,(R (R Z4090 u12 12) u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z6731 u18 18) u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2049,Z7758,Z2049,Z2049⟩,(R u127 Z3163 127),(R (R Z4869 u38 38) u106 106)⟩,⟨⟨Z1264,(R (R (R Z6911 u18 18) u70 70) u82 82),Z1264,Z1264⟩,Z2319,Z3512,(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5610 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7187 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2666,Z3797⟩,⟨⟨Z484,(R (R Z6195 u18 18) u82 82),Z484,Z484⟩,⟨Z1837,(R (R Z7287 u18 18) u82 82),Z1837,Z1837⟩,Z2971,Z4570⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6758 u18 18) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),Z7790,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3247 63),(R (R (R Z4924 u12 12) u76 76) u84 84)⟩,⟨⟨(R u94 Z1315 94),(R (R Z7002 u70 70) u104 104),(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R (R Z2369 u38 38) u48 48),Z3586,(R (R Z5042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5229 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,Z7063,Z1382,Z1382⟩,(R u49 Z2510 49),Z3645⟩,⟨⟨(R u15 Z320 15),Z5774,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1737 u38 38),(R (R Z7226 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2774 u38 38),Z3866⟩,⟨⟨(R u79 Z648 79),(R Z6466 u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1894 u38 38),Z7646,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3062 127),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z980,(R Z6849 u104 104),Z980,Z980⟩,Z2153,Z3327,(R (R (R Z4972 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5276 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z7134,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2541,Z3697⟩,⟨⟨(R Z377 u24 24),Z5995,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1789,(R (R Z7254 u18 18) u82 82),Z1789,Z1789⟩,(R u127 Z2847 127),(R Z4014 u38 38)⟩,⟨⟨(R u94 Z709 94),Z6679,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1978,Z7684,Z1978,Z1978⟩,(R (R u124 Z3123 124) u128 128),Z4823⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6881 u118 118),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,Z2242,Z3418,(R (R Z5002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5542 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z7171,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R u113 Z2622 113),Z3746⟩,⟨⟨(R u65 Z449 65),Z6155,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1825,(R (R (R Z7274 u18 18) u82 82) u104 104),Z1825,Z1825⟩,(R u49 Z2932 49),(R (R Z4102 u12 12) u76 76)⟩,⟨⟨(R u79 Z754 79),Z6742,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2056 u38 38) u48 48),Z7763,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,Z3175,(R (R (R Z4904 u12 12) u76 76) u84 84)⟩,⟨⟨Z1283,(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z1283,Z1283⟩,Z2329,Z3524,(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5718 u38 38) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1629 u30 30),(R (R (R Z7194 u18 18) u82 82) u85 85),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2673 u60 60),Z3813⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z6205 u18 18) u82 82) u104 104),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1848,(R (R (R Z7292 u18 18) u82 82) u118 118),Z1848,Z1848⟩,Z2990,(R (R Z4596 u38 38) u106 106)⟩,⟨⟨Z922,(R (R (R Z6762 u18 18) u82 82) u118 118),Z922,Z922⟩,⟨Z2135,(R Z7824 u104 104),Z2135,Z2135⟩,(R u127 Z3257 127),(R (R (R (R Z4928 u12 12) u38 38) u76 76) u84 84)⟩,⟨⟨Z1324,(R (R Z7037 u18 18) u82 82),Z1324,Z1324⟩,(R u112 Z2378 112),Z3613,Z5104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19789 ok19789)
