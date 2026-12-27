import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24587 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (node (lf 10773348927599370608674) (lf 131953475846196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 53331750395921) (lf 6051198663690790535176) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132323209296) (lf 972870983906623530) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2885902347) (lf 9663873040) (lf 2885902347) (lf 2885902347)) (node (lf 100617462112403) (lf 123151745450028) (lf 100617462112403) (lf 100617462112403)) (node (lf 5973385241) (lf 7748299120674179547148) (lf 5973385241) (lf 5973385241)) (node (lf 66527500640313) (lf 120952453726276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731940489) (lf 918820090991050776) (lf 9731940489) (lf 9731940489)) (node (lf 138001260044443) (lf 9298122895628379537484) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763637916) (lf 1098955282677825548) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658034801)) (node (node (lf 6107144219) (lf 138548935098396) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478226456770) (lf 81370236354580) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121098345) (lf 765702101170208804) (lf 8121098345) (lf 8121098345)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 131953878499386) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089988771729391762) (lf 8707601867903835865096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 891810589734125618) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 113259361976336) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 8855274923874838855732) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 765688907030675468) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 1099008059235991620) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 16912449560) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 8265123242996786741326) (lf 1630403) (lf 1630403)) (node (lf 106390194929471083827036192) (lf 765693307493105684) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3375377)) (node (node (lf 85837127537679366701088780) (lf 9298077833243826683932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132727140421) (lf 108858027065400) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 990882084149461028) (lf 1941613) (lf 1941613)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 123156241842200) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 14362001492) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 1098953083654176776) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028021) (lf 134148203774008) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918820095555379338) (lf 8264952072126085890064) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 1135006070466052148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 1062926485121597452) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025498824900700) (lf 1062964968028782672) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 98966516703378) (lf 1117004865827602456) (lf 98966516703378) (lf 98966516703378)) (node (lf 7047012421) (lf 1135030259721961556) (lf 7047012421) (lf 7047012421)) (node (lf 1990887) (lf 1098959680723943444) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 270351) (lf 9298167905236374257692) (lf 270351) (lf 270351)) (node (lf 130306960629901) (lf 134148203995204) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 9002902910864219226148) (lf 139104396091597) (lf 139104396091597)) (lf 3277139))) (node (node (node (lf 1677795335) (lf 98960543219756) (lf 1677795335) (lf 1677795335)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 945830694042075144) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1062970465587003448) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 963849490866536464) (lf 11745222791) (lf 11745222791)) (node (lf 1405189058262908980) (lf 8043744288718243676218) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725718556701) (lf 909804095912099852) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 9003074078436385194076) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 1080987063388209176) (lf 13745439023113) (lf 13745439023113)) (node (lf 7047094281) (lf 74773166587912) (lf 7047094281) (lf 7047094281)) (node (lf 6778560549) (lf 1062930883168305172) (lf 6778560549) (lf 6778560549)) (lf 3260715)) (node (node (lf 2214830105) (lf 100067235512366) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998018190) (lf 129749620613200) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 801734199140040746) (lf 16175194343) (lf 16175194343)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 113261912113206) (lf 125906229436549) (lf 125906229436549)) (node (lf 7583965201) (lf 7305577260705321746440) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 1098971775352045610) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 1008885487810838544) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 981902372551442476) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769369) (lf 6567779557548658819084) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 990907372917112900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570207763) (lf 11677319192) (lf 5570207763) (lf 5570207763)) (node (lf 2072763) (lf 8855446073854818779212) (lf 2072763) (lf 2072763)) (node (lf 778331) (lf 738671706507608084) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 10537361547) (lf 7527082315773431414812) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478159274122) (lf 81370840555540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 8117333094534983532580) (lf 7315742795) (lf 7315742795)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 13690896460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972369429) (lf 7305676339897124077576) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 1098976173398556722) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017446539126980612) (lf 136349106503696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170901) (lf 8265060178308352278580) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139035) (lf 8117333081340843999244) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 1098987168514834502) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 131948911886360) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681115943859833552900) (lf 8855446074954330406990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 7305712375291212873748) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 10478164982626875768844) (lf 981870486714220572) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 51132727140365) (lf 122608834625604) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930605) (lf 891802890871013412) (lf 68727060930605) (lf 68727060930605)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 1335340) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 16643981396) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 972852292208853000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863540) (lf 111056043720760) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1140973575) (lf 8264979093723850162192) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418967) (lf 9298140896832749518900) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294557) (lf 76971183210508) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599021) (lf 1062968266563715152) (lf 16980599021) (lf 16980599021))) (node (node (lf 1237015) (lf 1008919572671741976) (lf 1237015) (lf 1237015)) (node (lf 5436399625) (lf 8855419057754612645974) (lf 5436399625) (lf 5436399625)) (node (lf 1990819) (lf 972858889278619668) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 778267) (lf 12214255660) (lf 778267) (lf 778267)) (node (lf 1062970472097464460) (lf 108858631249990) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080994218402152652) (lf 1098968476817162276) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539285))) (node (node (node (lf 79174032212100) (lf 1008908582051905594) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 98961684070444) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 1062924286098538504) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 1099008059235991608) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 1134986279256752144) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 8855365009061525962828) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977997) (lf 945832893065330700) (lf 123709890977997) (lf 123709890977997)) (lf 974943)) (node (node (lf 31338296188949) (lf 10469343260) (lf 31338296188949) (lf 31338296188949)) (node (lf 99740291233317385855918146) (lf 122604673957896) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 134156258156708) (lf 8707809040083765051412) (lf 134156258156708) (lf 134156258156708)) (lf 3359023)) (node (node (lf 6509830169) (lf 123156980039726) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434573) (lf 118754235899992) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943791) (lf 93465468141610) (lf 16040943791) (lf 16040943791)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 131953610063926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50033618231379) (lf 8707529810309797806088) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1098971775352242218) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 702640712344371216) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 1135030259721961516) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354476007638) (lf 738667310071709708) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905708437720) (lf 990910671452045380) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013707411) (lf 13690830872) (lf 12013707411) (lf 12013707411)) (node (lf 138550948823196) (lf 963883575726997582) (lf 138550948823196) (lf 138550948823196)) (node (lf 1827035) (lf 7748371182666264117268) (lf 1827035) (lf 1827035)) (lf 3285391)) (node (node (lf 14698111115) (lf 8855247889082935050268) (lf 14698111115) (lf 14698111115)) (node (lf 59928820162635) (lf 91265841102886) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 801730898189238308) (lf 16846266603) (lf 16846266603)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 138552156323916) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327135158341) (lf 801715505026449416) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389300) (lf 108856349327416) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479093899) (lf 79170474704912) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443154597) (lf 8043708256622689763380) (lf 16443154597) (lf 16443154597)) (node (lf 138003407790235) (lf 801717703244398604) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 1098987168515031110) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 1008905279020367896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 118211393151111) (lf 1008923970718318676) (lf 118211393151111) (lf 118211393151111)) (node (lf 876611) (lf 801722104512135188) (lf 876611) (lf 876611)) (lf 3326229)) (node (node (lf 121506572230797) (lf 1134992876326518812) (lf 121506572230797) (lf 121506572230797)) (node (lf 59928551661581) (lf 14965932100) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 990882084149559332) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440975))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 1351139264859242508) (lf 138552827412566) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 103367511432038939215052822) (lf 891787498379329544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 118753162035256) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 8265060158517142978576) (lf 3154239495) (lf 3154239495)) (node (lf 135252212596886) (lf 9298077847537477845046) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332555767885) (lf 76972793823244) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980549853) (lf 129749620686928) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838675991) (lf 136347495596056) (lf 5838675991) (lf 5838675991)) (node (lf 5973352517) (lf 9298167937122211463254) (lf 5973352517) (lf 5973352517)) (node (lf 7852597349) (lf 1098959680724041748) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 778255) (lf 688172) (lf 778255) (lf 778255)) (node (lf 100949364644900102929432590) (lf 990902975072010314) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8707854084876131860516) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 9664798854) (lf 123158389325908) (lf 9664798854) (lf 9664798854)) (node (lf 1974447) (lf 100061195714604) (lf 1974447) (lf 1974447)) (node (lf 6510288983) (lf 1062924286098735112) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 1062958370958917700) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 8265123208911926280208) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957843482) (lf 981896874993287244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733389981) (lf 1062926485121794060) (lf 121510733389981) (lf 121510733389981)) (lf 2056439)) (node (node (lf 31338296188937) (lf 102265050841116) (lf 31338296188937) (lf 31338296188937)) (node (lf 99740291233317385788735498) (lf 74773770788872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 990873288862040084) (lf 7047274535) (lf 7047274535)) (lf 3277107)) (node (node (lf 352291) (lf 100067638165556) (lf 352291) (lf 352291)) (node (lf 5436465169) (lf 134148204068959) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 93463857627178) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 113262180548666) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 738665110243147784) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 891810587452407858) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 98965710602256) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 9150593962542034059310) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 8707601870102859120652) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 1062970465587003460) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013756563) (lf 14630469656) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 1135020364117213262) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537232) (lf 765693304271880212) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293449)) (node (node (lf 15944730714125) (lf 7896125283639350624284) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 93465468461098) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 801730900605157412) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 123159127523406) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076821) (lf 74771354550280) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187076642734132) (lf 118753161936952) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 112710479093893) (lf 7527082309176361648144) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796967) (lf 963869282075836468) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 909804095509299212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 1062960569982255178) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 99516339626131) (lf 112155823800344) (lf 99516339626131) (lf 99516339626131)) (node (lf 1035945575395639430) (lf 1008926169741606996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 945837291111645204) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 14832345237) (lf 8855419025868775440412) (lf 14832345237) (lf 14832345237)) (node (lf 100344827939109294114897932) (lf 120952655151172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 891802891542118436) (lf 132507057873101) (lf 132507057873101)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 9002902895471056437256) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 990907372917112888) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745239183) (lf 8043708236831480463376) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136309) (lf 9150503897146556252218) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 7969885229540465754124) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056887) (lf 990907373722501202) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 1117010363385823256) (lf 12282159239) (lf 12282159239)) (node (lf 5973254153) (lf 9150666044325327929434) (lf 5973254153) (lf 5973254153)) (node (lf 7315693637) (lf 9002902902068126203924) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 1826971) (lf 16107044908) (lf 1826971) (lf 1826971)) (node (lf 131405532684431) (lf 118753631862864) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 9003074047650059616292) (lf 7584210991) (lf 7584210991)) (lf 3277149))) (node (node (node (lf 1812045835) (lf 1117012565295038554) (lf 1812045835) (lf 1812045835)) (node (lf 32439284441139) (lf 981896874993221676) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510288981) (lf 6272559594774731063308) (lf 6510288981) (lf 6510288981)) (node (lf 70926621122617) (lf 111057654333508) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035389081661512728584) (lf 8855446040869469945872) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12550758555) (lf 1135019264605585484) (lf 12550758555) (lf 12550758555)) (node (lf 139103322218653) (lf 8707836057283482812428) (lf 139103322218653) (lf 139103322218653)) (lf 137455464202462)) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 129207314784459) (lf 909804096918732812) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 1098959680724336660) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 1400995) (lf 12080283700) (lf 1400995) (lf 1400995)) (node (lf 6510223437) (lf 7305541231908302716936) (lf 6510223437) (lf 6510223437)) (node (lf 111225898279995991999184976) (lf 891806190077001770) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 136351522422836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843418129) (lf 6567707497755597504520) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132188991568) (lf 990885382684540970) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5033517067) (lf 810727101253746704) (lf 5033517067) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 131948912214060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865689) (lf 666609717644263436) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943320) (lf 6979977284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 79724123619464) (lf 963856087935844376) (lf 79724123619464) (lf 79724123619464)) (node (lf 1126002723126591642) (lf 8265123241897275113548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232406172) (lf 9003074034455920082956) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 8658034785)) (node (node (lf 3959644179) (lf 810733698323677212) (lf 3959644179) (lf 3959644179)) (node (lf 8043708269824413548682) (lf 909808494965243924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196226605860044900) (lf 7305676355290286866468) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277113))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970752647314) (lf 9002749773083725561864) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 8707755013380910923826) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 9664364560) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716797751741530148) (lf 9297996781644673400884) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733439131) (lf 7305676342096147333132) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 972886377069412422) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 95660598984728) (lf 15944596496403) (lf 15944596496403)) (node (lf 1663171) (lf 8855419053356566134862) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 8707628896098669903892) (lf 123709958095064) (lf 123709958095064)) (lf 3408145)) (node (node (lf 10478164982626875818004) (lf 927827290783072284) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59928820162629) (lf 6375997496) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 90166933258276) (lf 62129722712109) (lf 62129722712109)) (lf 3195211))) (node (node (node (lf 738671712145571973) (lf 10940022812) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8633913991695749628042) (lf 14630469716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 891787497708224520) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205941) (lf 108857020432440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 918820095354028164) (lf 8855247882485865283600) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 8043744285419708792884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1098955282677432332) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 1098993765584617552) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966046916740) (lf 1135019264605519896) (lf 98966046916740) (lf 98966046916740)) (node (lf 4765294601) (lf 1135039055815114836) (lf 4765294601) (lf 4765294601)) (node (lf 1892515) (lf 891794094777991188) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 778273) (lf 9298275991627431346204) (lf 778273) (lf 778273)) (node (lf 129757137707210) (lf 108858027147334) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127590605) (lf 990882084149657636) (lf 139104127590605) (lf 139104127590605)) (lf 3342675))) (node (node (node (lf 1677795333) (lf 1008905283517022260) (lf 1677795333) (lf 1677795333)) (node (lf 16040452239) (lf 138554572243056) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 972852292208951304) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1098999263142838328) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 981863889644453904) (lf 13892706439) (lf 13892706439)) (node (lf 11511308765289750364184) (lf 8855446063959214129210) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718491165) (lf 8117477196528920117260) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 1099008059235991656) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301653) (lf 1117015860944044056) (lf 31337759301653) (lf 31337759301653)) (node (lf 7047159817) (lf 122604673859592) (lf 7047159817) (lf 7047159817)) (node (lf 16443613413) (lf 1098959680724140052) (lf 16443613413) (lf 16443613413)) (lf 3309867)) (node (node (lf 2214830097) (lf 112161863598126) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 134148203995216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 93463052222506) (lf 16175194319) (lf 16175194319)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 98967120789636) (lf 12214501430) (lf 98967120789636) (lf 98967120789636)) (node (lf 62128917192721) (lf 666607517010395144) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 8707836073776157229098) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1008926169741606956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901657) (lf 738667308461096972) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 115455700910148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570453523) (lf 12080021528) (lf 5570453523) (lf 5570453523)) (node (lf 1482909) (lf 9298167931624653324364) (lf 1482909) (lf 1482909)) (node (lf 778327) (lf 738671707312914452) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 12550643867) (lf 810733700471226396) (lf 12550643867) (lf 12550643867)) (node (lf 1679437) (lf 1062930883168428052) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 765702103586127908) (lf 7315742763) (lf 7315742763)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 123158993305676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 765686708812726280) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 8707836078174203740210) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017453136196747268) (lf 138548129792016) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443154611) (lf 8855355988668131672116) (lf 16443154611) (lf 16443154611)) (node (lf 138003407855819) (lf 765688909446594572) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 8117540278809540624454) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 138546786959384) (lf 46731190542357) (lf 46731190542357)) (node (lf 5839118407) (lf 9298167932724164952142) (lf 5839118407) (lf 5839118407)) (node (lf 876647) (lf 801722102901522452) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 10537361557) (lf 1008892084881096732) (lf 10537361557) (lf 10537361557)) (node (lf 59928820162573) (lf 111057050353732) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 90165322743844) (lf 62129722466349) (lf 62129722466349)) (lf 3490125))) (node (node (node (lf 4765048839) (lf 548908) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 16912449620) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400518164) (lf 74773770567688) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117027414004498612) (lf 990902974870536248) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3154255887) (lf 7600977371862391160848) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 8855446060660679245876) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605901) (lf 945832893065232396) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599005) (lf 1098997064119550032) (lf 16980599005) (lf 16980599005))) (node (node (lf 1677910035) (lf 117653516222488) (lf 1677910035) (lf 1677910035)) (node (lf 7047159879) (lf 9298140915524447191126) (lf 7047159879) (lf 7047159879)) (node (lf 8929278100447367282850) (lf 990873288056537108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 188431) (lf 12482723884) (lf 188431) (lf 188431)) (node (lf 129757137707148) (lf 122608834904134) (lf 129757137707148) (lf 129757137707148)) (node (lf 1135039063399416012) (lf 8117513238520078680100) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359063))) (node (node (node (lf 79174032212100) (lf 1008918477656555596) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384938639) (lf 1008905279020367916) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348821) (lf 1098953083654373384) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 108857020432452) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 8043744265628499492880) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949035) (lf 9150512914241415659596) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 972854491232206860) (lf 139103322218715) (lf 139103322218715)) (lf 909407)) (node (node (lf 31337759285257) (lf 95667980976156) (lf 31337759285257) (lf 31337759285257)) (node (lf 99739700883462732043010058) (lf 945830694914506760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 9002956945263654748180) (lf 1892455) (lf 1892455)) (lf 3408175)) (node (node (lf 6509830161) (lf 131953073193006) (lf 6509830161) (lf 6509830161)) (node (lf 44535523155985) (lf 122610042863704) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 1062942977796014122) (lf 16040911055) (lf 16040911055)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 9002677715489687502856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 9003074050948594499626) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 7895909104260166680592) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 1135043453861691436) (lf 64325255864371) (lf 64325255864371)) (node (lf 16644776150) (lf 7969732107153134878732) (lf 16644776150) (lf 16644776150)) (node (lf 16712122584) (lf 118754235842628) (lf 16712122584) (lf 16712122584))) (node (node (lf 14161191059) (lf 13825064984) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 981897974504915022) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 8117306064141126238228) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 14698373275) (lf 9297969746852769595420) (lf 14698373275) (lf 14698373275)) (node (lf 44535388921869) (lf 93462716678186) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 7305712384087305895972) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 13825114190) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 7305712368694143107080) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 111055641018424) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 86321394720901) (lf 1116971880478507024) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443154581) (lf 8265069185507607035956) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675210) (lf 801717704855011340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 972888576092667978) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980732527781374738436) (lf 1080962874132037656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1035945575865442498) (lf 1080981565829988436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 106994141370981130044981282) (lf 8707664924895688933396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 14832345243) (lf 8043744272225569259548) (lf 14832345243) (lf 14832345243)) (node (lf 59929625468941) (lf 115455096930372) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016382146554406048989228) (lf 90166933356580) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457359))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 7969885227341442498568) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 6979977272) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 8855355968876922372112) (lf 5301985295) (lf 5301985295)) (node (lf 135252212498582) (lf 8265123229802647207990) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725987057749) (lf 1062926485121695756) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980484317) (lf 134148204068944) (lf 16980484317) (lf 16980484317))) (node (node (lf 5838921751) (lf 981902372551442456) (lf 5838921751) (lf 5838921751)) (node (lf 7047094341) (lf 9298239994716249522262) (lf 7047094341) (lf 7047094341)) (node (lf 7047258181) (lf 891794095449096212) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 86441664369572614215221262) (lf 14362001452) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 111057654505546) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 9003001990056021557284) (lf 7584211051) (lf 7584211051)) (lf 3490139))) (node (node (node (lf 9664798852) (lf 1008926174237950042) (lf 9664798852) (lf 9664798852)) (node (lf 1974417) (lf 1080963973643681836) (lf 1974417) (lf 1974417)) (node (lf 53332287348761) (lf 1098953083654569992) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393785) (lf 1098987168514752580) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 82209907356971112272592904) (lf 8855419019271705673744) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550824107) (lf 1008918473160163404) (lf 12550824107) (lf 12550824107)) (node (lf 139103053766813) (lf 1098955282677628940) (lf 139103053766813) (lf 139103053766813)) (lf 2056431)) (node (node (lf 84628054144109948558278664) (lf 112160655638556) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 120410416455883) (lf 122604674154504) (lf 120410416455883) (lf 120410416455883)) (node (lf 6912794663) (lf 8707854076080038838292) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 417827) (lf 102266661453876) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 6051162634893771505672) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 93465468239914) (lf 1974385) (lf 1974385)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 12482936890) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361377491) (lf 7305649318299359805448) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 97861904138290) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 100065222246416) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638464533) (lf 8043600170231632674868) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 9002749775282748817420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1098999263142838340) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 15033171992) (lf 14161240211) (lf 14161240211)) (node (lf 581699) (lf 8043744299713359953998) (lf 581699) (lf 581699)) (node (lf 106389051217826615441096736) (lf 765693305077186580) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3178765)) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 59929625469003) (lf 97862910771250) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 8707664933691781955620) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 89619862028304) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 131955220676686) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610181) (lf 891787497708126216) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028083) (lf 120952453627960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 7600869285471334072336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424767508531) (lf 981883680853753908) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 76971183112204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 1098989367538090058) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 99516339626117) (lf 963882476215304216) (lf 99516339626117) (lf 99516339626117)) (node (lf 8486466157489704943750) (lf 1080983764853276756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 990873288056438804) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 14832345229) (lf 9150566931048665137180) (lf 14832345229) (lf 14832345229)) (node (lf 130306960629963) (lf 6980100164) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 7969885242734605287460) (lf 139104127639757) (lf 139104127639757)) (lf 3293521))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 131956428636256) (lf 11745452175) (lf 11745452175)) (node (lf 119311441649815) (lf 909801896888844296) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 115455700910136) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 8265069165716397735952) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 8265069188806141919290) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 891789699013197836) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 9003002015344788996178) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 1008926169741606936) (lf 14429642887) (lf 14429642887)) (node (lf 7046995977) (lf 9298276025712291807322) (lf 7046995977) (lf 7046995977)) (node (lf 7315693605) (lf 945837291111841812) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 1237135) (lf 16643981356) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 120952655151184) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449927727) (lf 91264834371622) (lf 7449927727) (lf 7449927727)) (lf 3318163))) (node (node (node (lf 2885787659) (lf 1080987066810892384) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 1008918473160097836) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769429) (lf 666609714423037964) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 1062960569982206020) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512712200) (lf 9298167898639304491024) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16845856939) (lf 8043744298613848326220) (lf 16845856939) (lf 16845856939)) (node (lf 1135030266232520908) (lf 8707854071681992327180) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 8658067577)) (node (node (lf 1946378259) (lf 123155772080156) (lf 1946378259) (lf 1946378259)) (node (lf 120410282221707) (lf 76972189941772) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 747687701855387684) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 1466531) (lf 117659824472116) (lf 1466531) (lf 1466531)) (node (lf 7583965261) (lf 630578719991365640) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323242088) (lf 891806191687614506) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 138550545711156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7584096337) (lf 666607515399782408) (lf 7584096337) (lf 7584096337)) (node (lf 16175194349) (lf 93465468338218) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 79170474541072) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 136347495596076) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120967257) (lf 8707529812508821061644) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943288) (lf 129749620490308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 1080949679992307736) (lf 1204243) (lf 1204243)) (node (lf 1532085) (lf 8855419052257054507084) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 6272631656766815633428) (lf 1826911) (lf 1826911)) (lf 8657969249)) (node (node (lf 6107389979) (lf 85767544471580) (lf 6107389979) (lf 6107389979)) (node (lf 8634004080183119200394) (lf 81370236452884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 765702101975515172) (lf 1925227) (lf 1925227)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 138550948364346) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8929206034056095482002) (lf 747672310303211528) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 9002902918560800620594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217707533) (lf 123154966773776) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716797751741530132) (lf 918833285667848244) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139083) (lf 765688907835981836) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 108858631127110) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004465171) (lf 112155286667288) (lf 29139004465171) (lf 29139004465171)) (node (lf 1728707) (lf 9150566958536455831630) (lf 1728707) (lf 1728707)) (node (lf 15101313244) (lf 801722101290909716) (lf 15101313244) (lf 15101313244)) (lf 3457297)) (node (node (lf 10478164982626875817996) (lf 7896134290838605381660) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535388872717) (lf 6980100152) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662957) (lf 1062939679261130788) (lf 62129722662957) (lf 62129722662957)) (lf 3244363))) (node (node (node (lf 1105927) (lf 1008895937198424092) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 15033172052) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045589) (lf 74772159954952) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 972886377069330488) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555379332) (lf 9297969740255699828752) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 100617327796375) (lf 8265123228703135580212) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 891789696731480076) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245789) (lf 990910671452045392) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 963883575726948376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5973352519) (lf 1135043453861691476) (lf 5973352519) (lf 5973352519)) (node (lf 1990891) (lf 81369229721620) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 221207) (lf 11677319212) (lf 221207) (lf 221207)) (node (lf 120960038027404) (lf 122608834707526) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368016167116) (lf 90166933454884) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391829))) (node (node (node (lf 1677860873) (lf 1135006070465789987) (lf 1677860873) (lf 1677860873)) (node (lf 96218744414351) (lf 138555109113976) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 990866690986868744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 129749620686904) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 1008885487811330064) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058262892568) (lf 927853679062138956) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 105181121531399715726983244) (lf 909804097522712588) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1007711)) (node (node (lf 31337759301641) (lf 1135030259721961496) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663051) (lf 891787499385962504) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 8117513229723985657876) (lf 15906676901) (lf 15906676901)) (lf 3375405)) (node (node (lf 6509830173) (lf 113261375242286) (lf 6509830173) (lf 6509830173)) (node (lf 5436465229) (lf 115455701016658) (lf 5436465229) (lf 5436465229)) (node (lf 16175194287) (lf 93463857528874) (lf 16175194287) (lf 16175194287)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 125356406513826) (lf 119858981978166) (lf 125356406513826) (lf 125356406513826)) (node (lf 101553901350691461298487312) (lf 7748299118475156291592) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7852679219) (lf 8707854088174666743850) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 6641530507245635469328) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1117012562409111596) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 738667309266403340) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 1062964968028782660) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134659219) (lf 12214255640) (lf 10134659219) (lf 10134659219)) (node (lf 2072757) (lf 9298239989218691383372) (lf 2072757) (lf 2072757)) (node (lf 778319) (lf 7305649324896429572116) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 14698127515) (lf 8043591149838238384156) (lf 14698127515) (lf 14698127515)) (node (lf 44535388921925) (lf 90166329376804) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 9002776810074652622884) (lf 7181262891) (lf 7181262891)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 765686710423339016) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 1062947375842918450) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86321394720907) (lf 810727101253910544) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702322573461) (lf 9298077846437966217268) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 8707628891700623392780) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 972886378143219782) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801155093) (lf 918833285130780696) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821735768159698950) (lf 9298239990318203011150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 7748434233061047418900) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 121506572230805) (lf 1080949679992766492) (lf 121506572230805) (lf 121506572230805)) (node (lf 59929625468997) (lf 5369266239) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 945846087204765732) (lf 68726792233005) (lf 68726792233005)) (lf 3539277))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (node (lf 1351104630041640972) (lf 123159664394326) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 65426915254343) (lf 1062924286098440200) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 1062960569982206008) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 918813494458548240) (lf 5301739535) (lf 5301739535)) (node (lf 100617260679318) (lf 9298167918430513791028) (lf 100617260679318) (lf 100617260679318)) (node (lf 51133398229021) (lf 972854491232108556) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527069) (lf 120953259130960) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1677910023) (lf 119852807913496) (lf 1677910023) (lf 1677910023)) (node (lf 5973270537) (lf 8855446079352376918102) (lf 5973270537) (lf 5973270537)) (node (lf 1876069) (lf 81370840334356) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 778263) (lf 13690830892) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 111057050402890) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 972867686445547556) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424599))) (node (node (node (lf 79174032212100) (lf 1080976071694614604) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071952929991475342) (lf 1080962874132037676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401685) (lf 9002956938666584981512) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 972886377069330500) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898505) (lf 8265105194513416765456) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751532957909034) (lf 9298086866831360507980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890977949) (lf 990868890010124300) (lf 123709890977949) (lf 123709890977949)) (lf 909375)) (node (node (lf 48929945329673) (lf 98966515908636) (lf 48929945329673) (lf 48929945329673)) (node (lf 99740291179273090748661770) (lf 972852292678778888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986815079) (lf 972858890352525332) (lf 7986815079) (lf 7986815079)) (lf 3162419)) (node (node (lf 303139) (lf 136351119769646) (lf 303139) (lf 303139)) (node (lf 6510223439) (lf 120953259155548) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 1098971775351849002) (lf 16040911023) (lf 16040911023)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 138550679928886) (lf 56628540137479) (lf 56628540137479)) (node (lf 102157552558725185994768402) (lf 6272631650169745866760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 97861904039986) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 8264843985735028801552) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 1135002771931168814) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007638) (lf 8117306059743079727116) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712106200) (lf 1062968266563715140) (lf 16712106200) (lf 16712106200))) (node (node (lf 12013723795) (lf 688152) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 1008919572671791182) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 738671709728833556) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 8043600157037493141532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 51132458688581) (lf 93464864260138) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 801730898994544676) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 117661569302606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 801715505831755784) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 5369266232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112709673787525) (lf 6641611572038928285712) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098977826827436180) (lf 8855364995867386429492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191345281055680184474) (lf 801717706465624076) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 990902974870585418) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980840614172431630340) (lf 1135006070465789976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 963883583311200390) (lf 1117010363385823316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892581) (lf 81368424316948) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 10537312397) (lf 8855401011470265925660) (lf 10537312397) (lf 10537312397)) (node (lf 100344237589254090412032012) (lf 118753631862852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 1062939679261229092) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490127))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 131956025983066) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415315) (lf 891787499989942280) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 129749620490296) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 9298077826646756917264) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 7896125300132025040954) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555767837) (lf 1098955282677530636) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054703836) (lf 1099008059235991632) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159251) (lf 1008923970718318616) (lf 12282159251) (lf 12282159251)) (node (lf 5436383241) (lf 8855446081551400173658) (lf 5436383241) (lf 5436383241)) (node (lf 7047258149) (lf 7969885233938512265236) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 1269911) (lf 14630469676) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 1062960569982378058) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 1062939679261524004) (lf 7584211047) (lf 7584211047)) (lf 3178845))) (node (node (node (lf 1138699) (lf 1008926176385433690) (lf 1138699) (lf 1138699)) (node (lf 16107552912) (lf 102260219002924) (lf 16107552912) (lf 16107552912)) (node (lf 8120901719) (lf 9003074032256896827400) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 111056043720772) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10035389073414974177288) (lf 9150566924451595370512) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12550824091) (lf 1080976068271833164) (lf 12550824091) (lf 12550824091)) (node (lf 139103322218701) (lf 9002956940865608237068) (lf 139103322218701) (lf 139103322218701)) (lf 2023663)) (node (node (lf 84628054252200188107210772) (lf 113260167282716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 129206509478091) (lf 76972189843468) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911047) (lf 9003001981259928535060) (lf 16040911047) (lf 16040911047)) (lf 3375413)) (node (node (lf 1351843) (lf 112162266251316) (lf 1351843) (lf 1351843)) (node (lf 53331750412305) (lf 6272523563778688778248) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 1062942977796112426) (lf 62129856946281) (lf 62129856946281)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 119859250413626) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970954113218) (lf 738665111048454152) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 97863514751026) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957888523) (lf 102264245534736) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864357) (lf 7527109350565335220276) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 747674509326467084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 129749620686916) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 16107044888) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 765693305882492948) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244301)) (node (node (lf 51129237020685) (lf 8855355975473992138780) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132458688525) (lf 97862910869554) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 90164517339172) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 136353267253326) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972254741) (lf 74772159856648) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641320629) (lf 6979878968) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7526974222789667537028) (lf 810727103401459728) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772698647) (lf 1008905279020630068) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 990868890009927692) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 990907372917112912) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 810733704834072708) (lf 981896874993221656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5436399685) (lf 1080987063388209236) (lf 5436399685) (lf 5436399685)) (node (lf 1876131) (lf 81370840236052) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849485) (lf 14966128708) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091621) (lf 891802893152731172) (lf 139104396091621) (lf 139104396091621)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 909801898499457032) (lf 135804250415255) (lf 135804250415255)) (node (lf 113038991888536552793096246) (lf 1098993765584617528) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745222795) (lf 8855364976076177129488) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 1008908577555513402) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556749) (lf 8707754992490189996044) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056863) (lf 1098993765584797778) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1080983764853276696) (lf 14429905047) (lf 14429905047)) (node (lf 7047159889) (lf 9298240000213807661152) (lf 7047159889) (lf 7047159889)) (node (lf 7852564549) (lf 990873288056635412) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 1826967) (lf 16912449580) (lf 1826967) (lf 1826967)) (node (lf 999912930287337614) (lf 6980100176) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 91266445082662) (lf 7449731119) (lf 7449731119)) (lf 3375457))) (node (node (node (lf 5033271307) (lf 1135030262339436640) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1008919572671741996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332377) (lf 666609715228344332) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306077753) (lf 115454224498756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956877) (lf 9298239956233342550032) (lf 9731956877) (lf 9731956877)) (node (lf 16845856923) (lf 8265105227498765598796) (lf 16845856923) (lf 16845856923)) (node (lf 1008927827197264028) (lf 9003001976861882023948) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 8658067569)) (node (node (lf 1946378251) (lf 131951865233436) (lf 1946378251) (lf 1946378251)) (node (lf 129207314800843) (lf 76972794044428) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 6567806592340562624548) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (node (lf 5436448785) (lf 630578721601978376) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488510992464) (lf 8707755008982864412714) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375473))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 112162400469046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223377) (lf 666607516205088776) (lf 6510223377) (lf 6510223377)) (node (lf 16175186156) (lf 1062942977796210730) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403029131) (lf 963849490866044944) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 138546787287084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288921) (lf 9002677717688710758412) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950812216) (lf 134148203872324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422724115) (lf 360472) (lf 3422724115) (lf 3422724115)) (node (lf 1532061) (lf 9150566957436944203852) (lf 1532061) (lf 1532061)) (node (lf 794719) (lf 6567779561946705330196) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 10537361555) (lf 1008892084880769052) (lf 10537361555) (lf 10537361555)) (node (lf 8634058123378647646346) (lf 945837291984273428) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449976939) (lf 7969759141945038684196) (lf 7449976939) (lf 7449976939)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 113263388508236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369477) (lf 765686708007419912) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 97863514849330) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 131951059927056) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170917) (lf 7896125296833490157620) (lf 12148170917) (lf 12148170917)) (node (lf 121510733373595) (lf 7969759128750899150860) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 1062958370958999622) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 113254932512792) (lf 15944596496389) (lf 15944596496389)) (node (lf 5704884293) (lf 9298140911126400680014) (lf 5704884293) (lf 5704884293)) (node (lf 15101313240) (lf 801722102096216084) (lf 15101313240) (lf 15101313240)) (lf 3490065)) (node (node (lf 10478164980977407000588) (lf 8265069172313467502620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59929625501773) (lf 108858027065412) (lf 59929625501773) (lf 59929625501773)) (node (lf 68727060930637) (lf 1098968476816965668) (lf 68727060930637) (lf 68727060930637)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 360483) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 16107044948) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 945830694041976840) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 108858631045176) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1171471) (lf 7527109330774125920272) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 8855419039062914973748) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 909804095509397516) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599029) (lf 118754235842640) (lf 16980599029) (lf 16980599029))) (node (node (lf 98966516703364) (lf 981897974504865816) (lf 98966516703364) (lf 98966516703364)) (node (lf 7047094343) (lf 8265123247394833252438) (lf 7047094343) (lf 7047094343)) (node (lf 1925283) (lf 945837291111743508) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 221199) (lf 12080021548) (lf 221199) (lf 221199)) (node (lf 129756131049612) (lf 945864779774967878) (lf 129756131049612) (lf 129756131049612)) (node (lf 1135039063399416036) (lf 1062939679261327396) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 1135006070465912884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 918833285130780716) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 74773770665992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 134148204068920) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 1080943082922999824) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 8265069198701746569292) (lf 1531963) (lf 1531963)) (node (lf 105180088500219139439820828) (lf 8707773006888699510796) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 974959)) (node (node (lf 18143619751945) (lf 1135039055815114776) (lf 18143619751945) (lf 18143619751945)) (node (lf 50033081294923) (lf 74773166686216) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547813) (lf 945837292588253204) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 2214797329) (lf 11677630510) (lf 2214797329) (lf 2214797329)) (node (lf 53331750412365) (lf 1062964968028889170) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 990885382684344362) (lf 16040943823) (lf 16040943823)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 123157516910646) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 666607518621007880) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1062942977796407338) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 7526974222785304559632) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 1080987063388209196) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034163414) (lf 7305649320498383061004) (lf 15034163414) (lf 15034163414)) (node (lf 16712122612) (lf 1098993765584617540) (lf 16712122612) (lf 16712122612))) (node (node (lf 10403094675) (lf 12482723864) (lf 10403094675) (lf 10403094675)) (node (lf 2072733) (lf 9298276018015710412876) (lf 2072733) (lf 2072733)) (node (lf 1843423) (lf 738671708118220820) (lf 1843423) (lf 1843423)) (lf 3260675)) (node (node (lf 14698111123) (lf 8264952078723155656732) (lf 14698111123) (lf 14698111123)) (node (lf 51132727140427) (lf 90166329475108) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040960235) (lf 801730897383931940) (lf 16040960235) (lf 16040960235)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 136353133035596) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 8707628889501600137224) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 1098976173398753330) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112709673787531) (lf 819734300642869264) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148056213) (lf 927840484922605620) (lf 12148056213) (lf 12148056213)) (node (lf 138003407855771) (lf 9002776796880513089548) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 1062958370959196230) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801187861) (lf 98961684070424) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023109831) (lf 981902372551442516) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 8117369114535909539860) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 10537361549) (lf 1116978477548601372) (lf 10537361549) (lf 10537361549)) (node (lf 51132458639373) (lf 6375997508) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630988) (lf 972867685371641892) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 1351139264859291660) (lf 131955757547606) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 103367511432038939215151126) (lf 1098953083654275080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982748852) (lf 115454224498744) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154239499) (lf 8043699229632225706000) (lf 3154239499) (lf 3154239499)) (node (lf 135252212596902) (lf 9298239976024551850036) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725718605853) (lf 990868890010025996) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549869) (lf 1062970465587003472) (lf 16980549869) (lf 16980549869))) (node (node (lf 3691192343) (lf 123151745450008) (lf 3691192343) (lf 3691192343)) (node (lf 7047012361) (lf 9150593984532266614870) (lf 7047012361) (lf 7047012361)) (node (lf 7315726437) (lf 1062930883168206868) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 516111) (lf 13825065004) (lf 516111) (lf 516111)) (node (lf 100949364644900102929465358) (lf 945866978798223434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399366860) (lf 8707836070477622345764) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3359067))) (node (node (node (lf 9195012228) (lf 123156241842260) (lf 9195012228) (lf 9195012228)) (node (lf 1433745) (lf 1135006070465789996) (lf 1433745) (lf 1433745)) (node (lf 48934106603545) (lf 972852293282758664) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 108858631045188) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 9298122862643030704144) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909018) (lf 963882476215369804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766861) (lf 76972793921548) (lf 139103053766861) (lf 139103053766861)) (lf 115457138689183988937637950)) (node (node (lf 48932092846101) (lf 100066027552796) (lf 48932092846101) (lf 48932092846101)) (node (lf 99740291233316286277107722) (lf 1004421473286946824) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274567) (lf 8707836061681529323540) (lf 7047274567) (lf 7047274567)) (lf 3195187)) (node (node (lf 319523) (lf 138550143057966) (lf 319523) (lf 319523)) (node (lf 7583965263) (lf 129749620686943) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 891806189405896746) (lf 16040714415) (lf 16040714415)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109418018) (lf 112162668904506) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020455122562727954) (lf 738665109437841416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 1062947375842525234) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 9664036880) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 8043744282121173909550) (lf 64324987412517) (lf 64324987412517)) (node (lf 16644833497) (lf 738667311682322444) (lf 16644833497) (lf 16644833497)) (node (lf 2056315) (lf 120953259130948) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 14362001432) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 1080977167783460942) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 8707601874500905631764) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 1286173) (lf 918820091528314908) (lf 1286173) (lf 1286173)) (node (lf 59928551710789) (lf 93464864358442) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 8117369123332002562084) (lf 16040943819) (lf 16040943819)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 119860592590926) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 801715507442368520) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 115454224400440) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112710479126669) (lf 6862999522521609830416) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 9298086853637220974644) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 76970377805836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 111057654382666) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840616371454885892) (lf 927853678659469336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1035941177349128326) (lf 1135024762163740756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925349) (lf 81369229623316) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 121506572181645) (lf 9298122869240100470812) (lf 121506572181645) (lf 121506572181645)) (node (lf 100344827939109294114947084) (lf 122610042732612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 1098968476817063972) (lf 139104396091627) (lf 139104396091627)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 136354072559706) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748119) (lf 8707754990291166740488) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 134148203872312) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 927820693713305616) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813337) (lf 8265060181606887161914) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057741) (lf 891789697402585100) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 8707836095766389784658) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 1080981565829988376) (lf 14429642899) (lf 14429642899)) (node (lf 7047159877) (lf 9150593986731289870426) (lf 7047159877) (lf 7047159877)) (node (lf 7852630117) (lf 891794097059708948) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 1269903) (lf 15033172012) (lf 1269903) (lf 1269903)) (node (lf 131405532717199) (lf 115455096930384) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 1098968476817358884) (lf 7584211023) (lf 7584211023)) (lf 3244381))) (node (node (node (lf 1006739467) (lf 1080983768276009050) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 112155823800364) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 6051198665889813790732) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 990902974870536260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10035389081661512728588) (lf 9298140877041540218896) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16845856947) (lf 1117004865827668044) (lf 16845856947) (lf 16845856947)) (node (lf 123709890863261) (lf 972854492306014220) (lf 123709890863261) (lf 123709890863261)) (lf 1958111)) (node (node (lf 84628054252200188107210760) (lf 10469670940) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113813212455051) (lf 891789698409218060) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911015) (lf 1062930883168501780) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 1368227) (lf 113261777895476) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 630578719186059272) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 1098971775351947306) (lf 62129722695761) (lf 62129722695761)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 123157785346106) (lf 127005875364007) (lf 127005875364007)) (node (lf 981902380672499858) (lf 738665112659066888) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 1098976173398458418) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559941) (lf 112159850332176) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864341) (lf 837768492375031860) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 765688906225369100) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 134148204068932) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 16643981336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 9298122896727891165262) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 7748398204264028389396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293453)) (node (node (lf 10477894764999764770828) (lf 9150503880653881835548) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928551710733) (lf 97863514972210) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 90165322645540) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1335320) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 138552290541646) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610133) (lf 74773770469384) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 129749620391992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918813498284261508) (lf 8043591143241168617488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258007) (lf 1080962874132299828) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555817045) (lf 76972793724940) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675347548) (lf 115455700910160) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85771907383428) (lf 1080976068271767576) (lf 85771907383428) (lf 85771907383428)) (node (lf 5973270597) (lf 1117015860944044116) (lf 5973270597) (lf 5973270597)) (node (lf 1925351) (lf 1062930883168108564) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 270363) (lf 9150593952646429409308) (lf 270363) (lf 270363)) (node (lf 130305886871693) (lf 129749620613188) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 8707755005684329529380) (lf 132507057823949) (lf 132507057823949)) (lf 3227987))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 138553498501216) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 8707773004689676255240) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 118754235842616) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 9298086833846011674640) (lf 13892706443) (lf 13892706443)) (node (lf 1405154423445291032) (lf 1135009369000935482) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 51132995575837) (lf 9002902897670079692812) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056831) (lf 990910672257384536) (lf 1056831) (lf 1056831))) (node (node (lf 963870385950048390) (lf 1117012562409111576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5973352457) (lf 9298276029010826690656) (lf 5973352457) (lf 5973352457)) (node (lf 7852564517) (lf 81370840432660) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 122056126677134) (lf 98967723868206) (lf 122056126677134) (lf 122056126677134)) (node (lf 1071978770998050958) (lf 129749620490303) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 801734195918815274) (lf 16175194347) (lf 16175194347)) (lf 3408225))) (node (node (node (lf 2885804043) (lf 702640708586242064) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 117653516222508) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901717) (lf 666609716033650700) (lf 8120901717) (lf 8120901717)) (node (lf 66528305946681) (lf 118753162035268) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956873) (lf 10469212184) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109979) (lf 8855401037858544992332) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 1062926485121990668) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067553)) (node (node (lf 3959660571) (lf 136349911810076) (lf 3959660571) (lf 3959660571)) (node (lf 120410416439435) (lf 1062926485121916940) (lf 120410416439435) (lf 120410416439435)) (node (lf 1108016365720617126) (lf 765702100364902436) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178809)) (node (node (lf 10773132750418740527108) (lf 123157382692916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62128917192781) (lf 8707493781512778776584) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323242064) (lf 945849385739747370) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p24587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a383c707000d1cee0f285070a3e1f7c413873b02fe068c412869d0d761f74417878505320bbe18982ee85e30c4c178449b8a12126a227c50b089d1146285845087a314341e84ee987f63ba21b5c31d06d50dbe18e836e86d30c741b44417863e105a28ec5070a39146628385188a37141c28d451183f23f0a0a3c511028d3e9e0fb8fa69f5707e47d64f8d864a3eaa105c1f504153dd60f58f74844316347c640e181c208827b3c3231ecd3d561918f549e3b0c6478e4f398ab63ce278dc1fb1e353d3e1898f4e9ebb0c8c7ae420d83ea083211dc1f9047508fe0fc823e847b07e411e44b38a2212ca1c4c32307110e0e191838287030c8c1c043dd8a2a0f721edc51507b50f8628a83e0883b0c9420e422983ee08a2112c1f7044908ae0fb822a848307e41204eed811a3bb2141c1fb05050a1e0fd8286884b0c94212441f864a107a111c1f704450ce6190833888cf144c23344658a261192145c1fb05150a160fd8284851307ec144424383f2090a19dc32106750cde190833686670c84199433586420cd21c2c32307090e1e191838688470c9421144bb8a2212ea25bc511096d12d628884b48973144425c45238a1e148a292c50f0a493ef61908fbc9f9715947a84fa5864a3e9238dc1f90e353c562898f149e9707ec7a54fc9837205027e3c1751f8b1f8439ac81b0e69089e2be82268e8f1d1c0e9477990361de2407c79b101d3f0e12d808d047d3f06397880e9f7f15ec347426b8df209ac0ef4fbd80ba15f419d4fbb81c203740104fb99ec23eba7b1c3ff1ec5108619284209f6f05fc0d14e89886a3a227dac447086a3a2a6d8c1e51b5b1fa40d187438f261d0a688cd111b5a342c2178db08a43141c2904fb38bc2177c2a54fb18fc2206640d88189f5f141c0f284d50a393b6e12c823c9d3735d474d84331db51086311811d08413eb6191859f0a953eae08984229f5300540344fa780a208a27d2c5110a2610727d1c57b0aee1be213ec1f304f9372e1928113084134466e58d110856344a6e5c4430866372a7d0c32508413e7e2b2820e8e331f6c38c4f9d807201ba7cdc2d302b201ba7ccc0cb04ad1c6e2cf8095048117b638d8f968bd317b42f4854a9f2f07c403d82349f2b3e54749834f1cd93e561ad83431d5939de1d483a5072639da38dc75f0e353e4e37886929f231bf435d4f8f805e3e2a7c6c1f1010608d27c5c55906511e6e3ed879a8c8f159c3234f89821200c415084351e2e3e1e39681348e5f1f6c397420b807e082a7c2c6d10c913e0e3ce87318f221cc27c0c53f0a821aba7bfc5370a721aba777c57d1ddd3df609781a284431bcc110826c87bf143c06d83de9ef7176418b80cb04a93de641288270ffd3dde2ec85a90bfd3dd628387050816147a7b9c55b0b1607c403d8f3904661d7c3a74f718d421be20b6c16d087e04d23b6c81f0ed92a4654885a90b562c2a548ca7b0b4e2a427b7c0db02053db67b68e850aba3b527b6c5570ab23a1a160c3150581089e0fb805d04c2089a7b5ce7f075a3b127b4ce7f076233aa7b3c08b07053d9628981570042061c0ef4f6388160fcc4654769905e1da20d0c5070a3e06847b0c7df1e07209c39d46a39e061eba350c6a30d42152a53cc4c314f103162cb85f08183030400580c49ebf07dc1134f5d81160e12777c1f71ddd3d6e7ad8e851eae39d27adcf5b07320e5c6784f5b9d720ec46704f59988a31a41cb8c5a9eaf0e7c1cb8cc89e1314540728f089eab022c1c343b387663a141d78cf087670eb41d98cc89ea733b476783b11d011f963f387e49ea300fc1074f4f8d3e06141774f4d8a221ab437c4f4b8c4604741434f498c26152c330864a9e8f15541024f45820201a27a0c1111e813d0e0cb84990d6214027a0c03d036a04f279fc7f70ea53cf635b83b30b693cee35b84450c6d3ce60f6802d0496081a79bc5890b653cd62c582490b653cce17c81de9e631e5c3fbc8110fed3cbe2f982749c730d0471c4f2d8a7a14dc11f47158f361c54795c75704053c9e7938e389e5319bc0ae82d09e4f3944792c3531cbd1e863d0881f0f293c8e0ce80aa9e43004c005806c9e3f1e8440f874e9e3b1574019844706513c6e31086ad05113c6621a8109026d3c5e2af82a1040d3c56337815d08c91cb63aa87fb0e593c4e39b87e710393c4618a814f0cae0b0c3448777105e20520a3c6a5096d05060a3800d028101ce04480ba80e301cc00480708a4f143c2934f0f8646167c04a83849e1b022412c823e9e1704f4086c10f021a077a784c5ef07bd0f8e28a85ef07c53bae0fd82ad1dd53c1e28a83de9e0b1bbc300882d1e0720bc3fe479f903e1e82384c7090f3d3c0615981448ebf207c3af4eff803605123f8c1f51dfd1f063bf82e28e231c443e0470b8e161fc277fc2af04151dc63888770804b00940158cc89dfb1e9440887be9df716d477cc7a1103e1fd277bc6fd0c011d76410875c9deb159474e4ef383ea082a3adc1110289083e0fa820e8e4b207c3ad421183ea08422e7c7e302b72014392415782ae056c01045cb8b9e14dc2e54ef182b205540104eef80ba08a20e7c1cf038e1a7417886bd0c9f1e1441788228c93193c29c86489ddb07dc132823a9dd7044430c828698a70d041ad835718a5080e0f682029dd310141f78ae69dcf0fe41fe83e511b53b9602a805903bd) (q (ReplayFast.packedGroup 6 0x2d742d68b0892ab2d3c4b1847512a92d3e23b848b169d42b6242847912a111c62438470a1570574233503383d240ca854c69b1ef511c6242847112b1429e08d811703bd24a649585a71251259e2d58966a14b043401c813ea147135c26c84d11361428614a8d18a0cf08fc2f39066a00b17bc07283e08313062406f9004a13f08bc80d509d82be077a84dc0892133165411f50978f0a0bc284ac0a303c610048485093819a078c1fa9091a07e173e2e780f6a0871c140f59042a09b413407b508f806e02ea7e6cfcd033d4236023821aa11716741205089825207840d150878d361af23bdc1770e6e1dea78dd079034512de1448f1b0c4612da842c15505991ece3d987e2a103134c0f49080a107134c7fc508188fa41fe28e8fad9f321aea0e7c22f039d3dee37f8fac8ed708bc7bd876b05e10dee1bd819109713f7e7ef819ea06f40dc3d8507d83ae3c1a83dc82b034941e63a0878c8ed71e1c3b5501d82fe1a7480e81a49ff316a42058ff8a0ef20ac35d5075807a02ea39dc4db0e7541ce18987850e260bbc0a4827705a141c60eb84b89fe708d40238763800e1d8a092c1251fe51c363d2870ca0df014c7ce506d821a050a835c0391f120082834cf990a39419e2cf8f06a0cb15e419c50098d4a4022831cf03034941862f185c10c0d417e01c8142a0bb14dc2a2864aa0b7159c10650599de608340058f2ca0af0f0429250558fa21f7a829c0cd01ed41462b3864aa087175c0668f729ecb169c821477186ca3c22387c0b31ec9052e0a6814b04fa1dc43874187830e062401047298e521eb2827c1df058a09b2826c15b0e91084e10982d2a097199c37c461d8c3a1be2824c5dd04a9411e0208210a08b1c2c3a85043819617647b95041819603da81fc4db0dfe147a81ec17f0d3a0bc281dc595047940e611782f0a06f1f34228503580ca03e27eecfdd0bfd40ce2908fc502ed40ae050902aa06313d4292502f8eb21e72816c065090e03ec2e78520a057032c11780f71ef640a63b48720a04f3bc4169502581a60f42811c6ad09753fce0bd81a29067079420580a11eea3fcc3f181c702b603da32cc69d02fe0c4c26d86ff03ca141c3ee87df0f0a3c0c3fd82f105de068c0d286bd0d7620cc03d858b0c1a041c05185b30fea1d7c3b6874d046609f432c85db0fd53fbe2eb8feea04300f405e501f8f9e1ce280ec6bd10571d0c4154ca58496329280dc1850d3e0bc2653cca70496382a80cc0511ebd405e1b984b4a02b1bfc26b85ad1f5b3eb428f50138aca0832808c18d0971403e2be8338a01b075c081500b8d361272804c3730971401e79f85b49fe707947f9500586ee025a801c3731e113fe637e8ff91ee920be34e882f0bb208bc7ecc7fd0ed21e147ec8254839f1a7435e81cf10461da412a500189ee14927ffc3730db7064c35684b88c0704ac0d145fd8c061b6c2fe4ffd83ca147a7fcc7df0fc61fec4018ff89ff713b42924ff98d7a1b8c2ff4ff78bca181a27cc4f90a493fd601d82109fe73dd47f8cf6103493fbe06683ce9fdb056c07c4feb82fe06927f4c08b01853f9e0d28f610a3d3f9635284b89fc7175c19583d09fc3068c7efcf030e653f767e885209fb706ec2924fd9838e0bc27ebcf8900d93f560c0869b0937104424d4fd38a3e3f463f288069f9f1ebc3904809901218027e6c0fb02b61cfa7e1c7110f313de67bc86bc9f5b1af47ccc7fb0fbd3e3e2e780f89f170f2c1e3837309fd3e26026804f03bd3dde0e987ec9ee703dc2ff88098e5220227abc5e307c13d4e01b80bb1e8f004c0344f3d8bc6181a79dc0cd01f13c5e01d8ef29e231bfc26d851c9e1b1e3c3f44edb8f0a0bba41bc22d05e120d608e8623051120ce35d85570d7920c601e8f0a834307940d0416d804e05b2417c6fd1eed20b616d8f10904f155c79d48258aae3cf21d9c3b31ea520861d88f8e903f07dc76d481b862e3e62408c1ed1f11201618c8f8a8fcf092c7b947db80623c5a3e9c1ed1e8d1e4e1c88f5686e307e478641ff83da07fa12ac31704a908c60f88230846b07c411a423383e208ca18ec31d06e1147e283851e85870c54161421b83de086a10bc1ef042d08660f7821884af0c5c12b436d863a0db2176c31305d908160f68204840307b4100420783da081a13fc1f304fd0ca618c8328865b0c6c1964413863e104a20cc31f0831105618f8414893b142424e43cf8a1a0f3a3a2c7930e891e3e3c9878e8efb1e4c3be47298f261ca20e9c7e703a51f1e3f387c68e831f9c3a047ab8fce1eaa3dac7e70f691e463f387d28e4f1f9c39347378fce1cda3acc7910eb1001e3ed80068f771f6c3dd471f8fb61c7a401c80510051ece40287b28ecf20143b347cd90361f323fdc82710491f4641387d08f8b209c3e247a9904e1ea23c3c8270f0d1fae41787ea8e2720bc38947cf905e1f3a3e5c82f0f951ebe41787ae8f0b20bc3c24777905e1dda32ec7fb0cb920363fd880c8fb31fec3ec47838ff61e0a3ebc8110fad1e9640887a48e3b204438e47b990421ee23c0c8210f011d3640f874c8e0f207c38347bd903e1ef2377c8330ddd204e41b86ee8fdf20c437747ed906a1bba3f5c82d0ddd1976409865c8a671fb4299474d8fd614ca3a5c7ef0a65074e3a581d28e931d240e947458e9a074a389c74503a5001e38980068e1f1c3c003470d8e1a) (ReplayFast.packedGroup 6 0x156c1004fa59f4a459a816c1e7205943f62ad90fca2830a5c8a051518a9e4542854c4c12151410e1fb9042a163079485850818dfe4202628d1d118a1473608c91cca29315848a451e58202423a88fc02d223d46b601891aca30300bc8c0516383da458a8bbc02f22ed3f8e1f78fe29fab13247ea51e1849247828acc02922b140fe0f2903ea01313bc8044821863220823edc1ed0fb53d5e06d8f56a3c70d1c1a98da8a3c301ec2c58232a3bf127c1c34145808206e415781448583195c16047b38a3e1ecc1e84c2385360a7c61151dd80b60cd28ecd1d923ba0fc42048b28a3bb476446d83ef11f1476e2cb8388a3b3101c20283ed11b93b9e02b81de91973b9c46588d107e22b9a465c40707da232a8ebd1d7080e10141fc88d2a3af475c47c83fb11a1475e20483fd1611473e8eb91d923a20d3c8e751d9a3ae314462283471895475e8ec91d123ae473a8eccc511885475e8e883611cd5473e8e78e82a3a30d548e851d586820d4c6dc4e259c4a0d0419e8ed29c4b3ac41a98ea89ab3389414b82951ab1389669482a11c49474e8e98e2f054234c28e9c297052a35e28e8c35b06863a928e7c361069239ba628d1cf18ce0d0462851cf86a60cf462a447993fe11e44fc51cd83b2472e30e8288a393145406d81dea38f07dc190857d0d4147163eb87be854b09e415251c38bce152a8e0c4e90a4946fe2d486fd0bfd46f606683f70bae0f428ddc093094e0e1a8a4c035229146e60448240a36f02dc7b751b583ca068a8d9c1e5034946c6306827ca19f00c486751af8ace0ac410651a98ac616548d451ad853608128d5c2f3062111ae48d891708d62452863c2b1218d46a636785c6a1fb092c87e5075836a41d28b7c03122dd469e01d820ea2cb00ec0374635886a18d22c2c76d03e61d3413f858522c9469652d91a387da28ea8d0c015050d467e01d8fc6a33b00f40da8072a337022411f51018ac644028ccc1b50281465e0288f45806e3d128cac34b06822eda873c1f10a9e439a10bc2b9042d464e157820aa32300fc86c518f8036002c09f518d8c1618d28c5c0411de545d62b186cf22e946261f8840714f91fc602087f0978b16541204b6986b60d041a98bc5230a2da28c3c03b06163bca8c2c5130a2a45aa8c1c0391f8f01440374beb82220a225dec61902220ab41444b73977a143c2898b73091e2faa7d8cfb10d112f2e7e3851c96e72dcc19f8bcaa22f14d488b518187320ca28a4c329205e4522412c249104904d609a879ca2ff02542cf8388a2fb1864144517b8da213fa8bcc01301752dce289851506b20cd40298b728e2b00d438a5177875e0ca28bac6190c9941260699048a2e73f443004fa58c2e3e928b8c03b1f3d45be1508204a08f1594823516d8aca0abc823516b80a60cd28b4c5cb0b8e164c1e2500f80ba403a8b3d0a71f4145961738240a2c7092c3ed4c2f848a30ba8b0c54504813cae38f8f2a8e571ef4395515f8dea181a8aec6a50965456e335854aa2b3155410151578b260e128aac2a10fa5454e11f853f1ebd45461d585f70b65453e27d818d0a0545360c684baa297125c331848ea1fb16242fb90fc843315c402382189f2f0bcc144436d80fa16241b647318b1609247cb436d873e0db209ac731026942ae33790aaa29300d41034efb80fa16241cf8efb06d9451e00d80c2a28b127c7c651438ac200d410251418abe1834102827d0eda1d3a867d0cf026d44fe2b0803504051c5638a8328a27b158c326513b8b261732877c3bd21dd44e624f80bd084544de01e9135822604fa899c6d1225944c629b912f8a8a1912896c2b30c913c0601e81b71e0114b6296827ca257202c3185129801a006c05f51278b1616ca892c013017d43d601b90f4817b003400d80bca247011c0b58066a24314e42a285cca1ef0efc87b511f8496080a412c58b10493cfe79f85b2a23b185c7d0511b836a030a88cc29d0409445e29f85cca22b002410750f9847a43e411d511382161c1a888c5630c8a15142e2510f8a6a14fc2e44f139e2605d2886c5931eb9442e2b186cd0c8944264068634a20f127c20e51058cfa280a881c009002a050a880c6cf0c9941168228582a1ff01ec05442438b3e025412150fd872216ca873c58b0e993f062c6836c82db041c14c90e71f8205b2873c5510532183487350fb8afa017411550f98a7e004c11550f78b263d5287ac06b21e7004c05e47f980a601ba100c5b30ff21d6410050f18ce2125a055c07d0eae1c7c05550ef893e3d52876c45321d7014c19c50e9810616341b750e78cf610fc31a50e58eaa203431850e38c2e1912870c11d0c460a2a86fc5930b8943763fb85b08e3b1c7405450db893e140286cc567041d435e09a8fc10c69435630c82848e3b1c743a950d3811208ea868c031026a433e3968204a19b114c6e550cb840e18d4406875484230a141418539001a0842864c60d0c69431e01d856704211fae189869d0fd51876310861ca18b1a7435e50c39a6e395c1508d9e83ff00c40ff50c18146078c0d250bf838e03e283fc6ff20fd42f606a80d7004142ee0bf90b98d3a0bba85bc6ff0982147a829c1eb07ea414a85ac1eb080e1482859c22f207942c626d81a4969f136c5254a919f321b02140cef100420a041684a8f969e2a445474ff19fe21472857c2db029e195c1614b4f9522))) (q (q (ReplayFast.packedGroup 6 0x92c80352018c464802961c55b04094b066f182471b3939160f28e44a57f39941258da2a36b49841a983471c6146ce853841ea2e748dc2c09172a15b16043004d658b023b1a6a5cd650862352a4b1c181098646d24a7c5551e5511fe85691b3129e11fc4b152bd8f521ffa91acb09064e2cf27e8d2351fa217f266dc34319b54aee1aa8df29b5b36b428e4fdd8e0a3f7240cc8190bf54ae61e081028c83190434752b786e60f7295ac0af016a3bc2795c2451e554ace0ed81029e1b1a740bf882b90561af2724d03f1e1a40f2409c3991c911e3e26b851e8efb0c4c32b82d904f2204c3be878f25630b040e282ee9fcf07ac7f352af8c5211ec269907e9fcf028c26c8fe682f705ec00352ad906a42aa025c04b0435180e2708602a5570b742448174a553169c86252a78072043c09f52a589da4042765c6fb20390fae1f58b288cf7394c33d8e569ca33944765867d1d8d4a562c785c48def1bdc0105201823a108a754d201053a3a1c754834318d50cb6025832ca4df00dc03551b389164a52759ce7f1d920e5c75950f3801243ca72fc6f30dea49ba722c17f236534361a08d0c9c73391471c8e5ea4530574249506989b641a237bc6f7022a48a259ac4971e4d25662d38f7a92a31864143494b81b60f72236c46d08ee122c2408b3488db252c4a8846d12b1318e6318e7f06b63b1a951c5750665255629a92a288e311c44aa52a38a6e17c2950c59707094a7e043808503bd3cce37b929324ea3cca1f6c8a507da22827cac11905ea0a0a32ac057066d114632a832b1f2a114294ec599047d4a6e26c8a28a53302440ef4f9783ca3e5a94bc0090026030a94ac48709022cfa241c2db0905490e34e9080a163136c92190b0a527166411e44838df6120a946c5a90b562ab2241c1e1090604ac314928ca52304ac4fc41a189b206825e5c6ff179548f600b83369c4b389491e528f8a8215142f8528d829e195c789528b85a20b3c0ac8f5e82eb1bfc09484db02e94a260bf8f7c979707a423e812d09a62f2a943c58f0b8d48760fb81fb059d05d60f0851d0fc21f7c39a8f03243a05d2942c7eb0d3a208c35d47d18a163f5434d87d10fdd4a0e85d817f1e354a062c785c8a38717ac8e14fc59f8a05ca213cd69084e353a93fc6f7021a04fa93ec03d027d49ee6de83431b65054e1f880cd02a549e62c089d8a4ef0c144e5462d8c5a18ac52551b3a366146a93ac08d047d49ce7d084baa4e32c3c3168aac9d473b1c73f83411d4549be25d81d508cd49b609689769adb034c0a9c1531ad949ae314862b125d20ae41581a2a4d318bc5015265a16605fc93252678c5618a44fc52658f0e1d1a931c69d05d941a683490c48f8f1374193812d0c5e1afc22587c7105148be053922e9adb0cac32d8d6ca4c3394c72183411c69497e08490ce9c4b389474f83471ce548ae37d86292455497626e925b864e0ee292cc12b034d13ce27990109e273c4c34352579b5a146a92ace0506b637c2929c15d05a94946094903f09b61f843ef87351e0605cc0e291b49523136c548903e957f1b4c29249ad957e26b44c84abf825204ac55f49ad825a26b24c2d251130a260a928c129025629a26d8cdb10a3d493e37a868ea49b07a40f388a4a4873d8428e51d38e0629826acd1d31ab2490c6eb51b39ec246ca925c30505160ad2924ccef0cfa33ca923cbfb248b33bc1ad8cc8a4870a641508d98a4830cf46d9503786120c341444d6da06e0f42227c411089d1b6636c91f89aab48ec6e24d499a9235541a08d6ca47f37e41a08df0a47b3894743523ba3aa36aa91cc0a709b207947f544b9897212cc0c78fa09fbf053c0948fde902f1fec40b52378e0a148291ac7050a3135668e98d149a1b35646864fdf83c23f7c0ba4f9583960f42629cf9518a548ce1ad834f1b5148c660e8dab06b63712917c129034d48b601a8328a457137436052298232077a913c0db244d29f61f7840514f9489e043808b2392484c1ee432d8ae60cb2912c15d05a5488e46183f11569488624390b49d5f31c474e83431d5d437686e8752a43f38d461e83431c8520b6245882ca42304649084f2b805a3cac87f4f1f830241ec84341a99e3e0dba0d3c1a7037e06a290ec1c5034537061508dc09f2f136c81f8f610351370622391488e771bfc39d4d9385563e5a4a5c47508fe252a686cdc11a1a0a646c95205810e481290dc1bb078547ae48e8a4708fa296a64cd1eb1b6a0e9464c521995ea16a457c4fb18e063ec290bc4ef0da90c0e0c9830291f301747af48dd8b5216ac51843e791ba23e41f388d2a40330749008daa98a731bc6298c4898b331646398341189d48560c9818d0621484e02d845b0671484617a8288a15b121c856520f8df618ac343520d847e482e005801300dd45e60049178a41337241498d94a40f0b744e35205835e02ea819c4872065480e04381af018548061a18db8a3ff273c19589d2a3fb0b6c4e451fb94de169c53351f9865611428fbc9c913b60b6c48351f583760302738c34f06b639c28f9ca69150e18ac54251f1803602ea7d8c4851f6214824c2c12d130947be2298193097547b61de8f5c9033206440045f98fc6200c2fc426784ce17c28f5c3a307563232549c62f0c5a2a4a8f4c037017d479e4ec8a2d0b5a298a8e8c053066d09fe306810704fd459e08391b08403) (ReplayFast.packedGroup 6 0x4bee00a813ea26b06e4154814081df03a40778b6121eb00ec97d4efb9df618bc79c50a5885a11145d990cd17013f0e1df808b017d008e0118bc09e3300f405e813e970744dc5c1472b807244d22a6c6d30b950dae286850906d514ee129827486d314242839326830f1424285860b0825008e29e853b0a6e153429a85090a0a142c0c3835506a60d4419e8b7117d22f248e8921300a643ac2298be50862182c20987110f320da406d872b06523c74011802f17122df494f8fc28e570e2c1d283a1071a2df45f68bd32392129c7aa4369a4de01ac5be8023074a0ca20c3cbbb06c22d840388bbb068e2e9c1b08b6106ba2ed41b4853521d6114c5d991d100a6484c06d818716ea014c2829165171a00b43958435214a2e02395c60b0a12142c20987c30eb24554387d06f1701061e305853d0a761424282850b032e077c0c38023007200ec5c08b8d086a0a84209872b1e310da629a90eb23a2014c29e853b06d249bc06d80ad0e1d0da629a90eb08a62ecc8e8932f177243d4285860b0a1210b420987bf0f4a14dc286838b238a2efc1df8bab1e12466c1b4858d17294cbe01b853521d6114c5d9860b00a6143428390f507160f045df85f7265e1edc206933581d249ba87ac10121e94cce7aa83d5094e077a8e2c5090a16182c2169333238a104a999c5090a0e1adc21684e4a663014c7a2532f8a7a14ec284850b0f3e1ef4992841917560414996c08b00414cae7ce8b80a65300547d04bf18a12142c218860b17e22012993c6b709c93f0e086802097e33f0c2094bc197e22f02042c08501163c1a992c50d0a1216241b4436b80fa0daa5f8c35317e14c8e20680e925f51f560ce84e6882b14242858109082918463cf87d484fb184413e53218b120dba121d29304863c1a98fc4eb0a494c6e31d863f23854c6633286f8a62f017498d527b8cc61a3a772cee5045537be98b82a1052e349a613cdef1be60d3c6134cf7999a33641a08cf6a4674c64919927a9d97078c765531d91320194485531b8afa0cda98ccc1f18320d0460d526b923e49ac490508b85f6422a98bcd0b0532364298ac61d050943060bf903d20f24302865c55f21953c6e0bf8f1b207949a631492688c37187c30d86f895ef199c37c861f08cd2a9657c8aa50c562bda327c64f0d754c4e30a86130df14c460f180a103493eb609c813b1f75146637f84d30c5e1a747d68518a61f198432f854aa61b16548dc530b8bae0fdc2ff53098e0a07ac205852088c3118402d8338a60f0ccc95193058af21be2316c62d260511d629b838888a311d42285303940629243178a64a6031604500523d83ee09b2911d22308120fbc45d50ad8e3609b274bc057066920062ec8701215911462eb87010b02180440088070f9a11426a9cd531abd1cb601882050e5a04c2745ce97085e3a2a228c7b508a144be2b1912f0b8d373e6e78e9e8a87150c91e52ff8a6a14fc2e3406d80da013402983e082a7175c0a952fd86660ce402b8f06a5f7014c03652f99492160452352f78b02295a97ac1e301423c7a979c59b07014bc62c885c6a5df1bcc30351738e0210148b952ed8ac210cc08490d0a5d7071c1e74d539a8a0d046a94f5b86423d6a974ca5314be133c4bd4f5989aa3d62930ce3506ae394a8dad261236a38f419e8e46a247009c89142678b32099a968c56125a144de0db9136a04b177481247d380521f4a88fc55b223d13ce35284f2a44b19bc91248f98afa23e27b2c4031ec9052e0a7814aa13b49848da83511c793d6e2ba854a99cf3d6c3c9c79319cd3306660909d07460eac65b509d99760ec471a4fe984923792660ce551c7e0e946604fc5849635fa73dc1e91f89382e65d8de5048a367a6c0cf89213933c6006801500dd32966528e0b19e209146e34ca1877a3fa2646cc8d049609246c04c8d9942091c6464e0f9baa383c67f4ce799ce0e4c1d28e7a99cf334c1c68ce69d4b3a94735834b1d053a961ab833f1d494b9e007801700dd4b9619f835706a23a92971c71b07894b861fd8a5aa5bf00e493f52dd8aea0f4c8e852db80a2397296cc4e525af1f5c3cb4ce1872a338276ec093095a065253eca7d13b1332e21a8cca9b9f3b742198d789927324c6e74fd3820619548e74e0b994a381a2bbc577044937ae3828fd30bfd361e2378a4c8bf31c142fc851e84cf15dc1334ca79b46091c6f44ca5994e091c6524ca7992209246c24c159b4a33041228dea97e730545f94c93994e361c1248c92982b09241258c148f271e4c1d583a3198d373e7058cf9048a373a940c0d9020525564aa9280a5ab0d1c61651a5a34a0fbc2028a3897f32fe41a08bfc9d630d6c1a18eb0a5a725dc05389d09dd33ba48d24fc181063f027acc4bf12f134e669a8d41086234e262fcf59071a0e8c62f52d18ab2154c6ea52cf8aaa156c2b08e9c9cbb15dc7af4c6d8aee09847af4c139826111c2198e5c9827390421a8e36981b31b46038c0d0862304a636d2cf088e10cc63652cf989e311e21a8c46a28f00348a352cd8c1618da965c3ef147121b696583f9080a21b2965c86b07f621ea964c5e71eaa252a513c3ef144d4aee71a8c3d06b6394a92acd4d06aa303a5facbf5184e30b41a98c2a97eb49541b092ba97e72fd41238bf29c1f09147074c2f97fe30bc6104ca7848e329a963c3d301891bde0fd86f6a58b)) (q (ReplayFast.packedGroup 6 0xde47fd852509d22a24449c50d0a1626644d283fb07fa26d4387889295130de42748bc10c5e3fec08b801f0a1604ac5448aa702820c745c04a89897a007c2348bc1025618bc37281c90386073436e860310560f5e39e873502e60d540318bab17020e4499282af0f4e2e343ac92c286f3045c00f8bc10a1a14242858b1b165e254c78483d7152e2bec1bc84f7097a13d44d98b4b025618bc56185090386142c1828ae115122c9e1178f1a964b2f4c1c68bba87af142c284850d16360fec1fe8b490e1e23aa08bc11701de2f045dd843107ae2f9218ec3a108620e941c6844706392c4e13b928295ef0f6c7838453065e075c35484ba91c3116437c483b9cbe0f6a08bc5250a12045c2748a428f77238c2048b3a822f28a4292801f0f76008c28483fb07fa20ec2f1811709d62cea41dc5090a0a0f6c1ef832108b20cbc471883b0df21aa635486ab0a951eee2868a32822f03bc01185e3252a045c5f7401f803e14943dd801f01de2f042838bed17760e842208af28f771eec1b9801f01de2f04292858597da1434283858516291eee00f8525003e03bc5f685090a0e2f042c28b388f73036c1f047b797da16162208bba86f3142c28485070a4a2d1a00fc4690a1a14240e481c3039a142c28384bd003e0de41de83bb0b0a2c6c5a384f7165e26cc4a9812b0f722d2420488eb1ede017c3db47b98a12142c2868f3d16351616286850b0a0e13a41b98b1c87031434285850715fa2c741fd83fd169a3d5c476437986f20e02298c3fd11c10e06077837f97920cf45dd4379803e1424285837906fe2bea1bcc37906ff129c252801f0a0a0dfc1ea83d30702484c0ef43818a0a4c121bfc505260d0de600f850d0a12142c58d83d307f60ff447583790b2614c21bcc50b0a12143458d80ef1eaa0e1c7b7801b21d641bc2a0842506fe2eea00fc7bb01de0cf45e48bc1003e16141bc838101260e1c1aa84f708a62bac3dc837e95d7111c2188b87254e2daa2c2c585003e0de41c080930712075c0ea832300462f0433383e108b20cbc283850910e6141459c8aeb088e10c40d68b8695d73dc427f46678dea0f4c233458581de0f5e229833d17910e0600f83790a0a0e0422b83d70712023c0ef43d7803e0e0422b850503be47241eb80e308a6141430d8423001a01ac19e835516c90e0600f83791782142428285851eaa0e04333843115e20e9419e89a916ed199e28289a9067a2f1a2c2c667003e03bc5e085850f7126a622d83d503bd1ee609084bd08d214240e481c3039a141c59c84f7129a26a41aa87b79fc205ca333c379003e0dfe0778bc117ca2e2421881870e221e6478e838b074a3d545be401f86f203bc5e08505093e129c3dd87b70f720dfc33384ed17ca10c40c387110f322bac19180230a0a007c589815703be0f541eb846715ee456a589c0ef00722bfe1aa8b7095d72e2478e83a5067a2df45e4845b2665199e5e080ef0f76127c2c287b91782008c07783790f761edc19185050a0e2bcc43783a30cce2fba3dccbc101de0de43dd87b71eba1ee41d28b7c8f6f127c286850709d20dcc2c28b14803f003c00f813e8f47008c282800f007a2dd41d58667177d0de60778bc10b261e8c1bc837d0f6e045c3dc47bb81de2eea3dcc50d0a0e2b9c275848d15ca2bb43148aea8f47164c3d187b781de2fba3d1cbc10f6e165c2cd87a28f6f1434284850706ea2c8424684f516262c943148b268f4703bc5e085090a0a2eec37c83a308aa2bc42c2c43117c910365f284311775045e1d18bba81df2f0428281170bee0d4c5c1915515fe03bc1c5839107562eac5ba840d0b0a11643d1859b0b2e1be23d1c45b0a0a4ccc8f645859756022c2958bb30b4216148f68f5507a6142c28387a3264e2d323d1c50b09da3c643038b81086a2cca2c2c50d0a16141c29f85970a620df419d8b1d09da43ca298c5090a16181c5a4452b88a6127c8ef8545083910361a9836102022d82077caff22aa2e0c5e0811706a6142428580ef16ea14ac5d5840d0f6e1ef42988bb30c16061c20c81bb086a041493e8b808a63114c99c440d86a617dc2868507081a0d840748b6100a649ba295c3530bee143428393250f460d843dc8b61081a014c99a40efa2aa045c1a985f70a1a141c2958bab264a1e8c3cf87b90fea103487e80ef171914be12c88f88a5745545e0811706a6008c1b08b610a56469c5c6452b86a60d845b0805326560d4c1b08b610a5617dc286850722c61d5c3dd93228a57092c1a985f70aa2002c01c8b810542458c3a787530fee4544893852b0a5e14c45ca871b05e62e6c083858495ff45545c18bc1022e0d4c2fb85a10aa2142c5dc83a7238a1adc5d98ef908a62eac1b08b6121da4b742a090a5179e181c57f515586a6455299cc5090a160ef424f8afaa66f00fc05d532f822613bc20f5155868e2e9a5e8c36116c12f3e284850b08a645ac1b98b2e97070d741a98bb496f3164c2a5458d8c0a1be218ecb7917a22e0c5e740838a1a1424041858d06391c3e2f183de8ccf17242e685e30d4a1be4333915a822f2f041a9834706c20d745df8ba716c22ed48b88b8d022e2ecc8aa84350e1d045e02990ed08a615048b5841d1f42063c0068117239201aa3fcc03b0ff145560c387c30eb245543874ef98b124c9477c85aea2ab00c48aa53278a1a142c2838f3d1639) (ReplayFast.packedGroup 6 0x21bc78383dd0bc6114c2c284bd0d0621a44b94683928624fc2c08f91102e1a0a437c41b016a141434383e108b2149425286f890d3189c0958f1305b620ec568886385563ca241dc4e120ee180a40ed31f01691ede34383e087030e043d1c4bd0a491cde1d083a7177d0e0620d80b51ff60e0434383e108b21062312c5632626191220cc5050df212945f6835317710e0600f91c1091a11a478383dd263e178c22991110b0a1bdc25e838107af007c324828d1282267c58783d715b102d6387841b003e142420c86251e0e0f742f385e30642114c3d1848d0e6e21e44af8b591eb60fec2048563160e23d41e19001078e13d405a927f13762d6c546812b0b522e2a39bc5090e6e10341fd88770a951cde284873706a60d842c08b6112ba2c1480092df137204ac5c0473788d2007c31386e90a12070c0e686dd17761a0c5f28355103a10cc5b88737171205cc01c893d200249fa3d1c5e30bce007c284850710e62d547ad83fb0812158c58188f1078e0f0c05b917a8e1f17ac19783e08c4b1894343c3d306ff45541bf462588360f8422c85050df2166c3128419003e14944d486c505fa1aba312c41b092e1424283848d14a5106620d801f0a12141428386190832189431e848d158a3ca44ad8ad305ae2e94989834707a62e82312c01f0a0a189498985090bc60f4c5ac92f706fd189636e81cd03861424374801f0c2e11a431385050c4a4c4c2f183d321561a1c789895d0b020dfa343c91905b62832312c01f0c3211a4312850912311896284812b025a189416d8f2915360c2c4ca4625803e189c37481c3039a1b74343881d0e6e05dc1b083551775106678484190a63007c30b86190c122c942984419803e185c30c85450c120d4c5d58b9b0c4a10641c98b74883314242858bab17662dd408584191dfa0daa312c5090a16466c5d58bb3172a042c20c8efd010514c6284850b17a62e7c5f2810b08321efc3d2932501060dac5f78b9921362df2191c3230ac62de220dc41b176a0d745dd441b86a60d445f4440d803e158c1c0c35f06f32f541c68bbe86bf0e441d18baa864b063c010431d863a2ed41aa8b6c863b0d7c1a88b60822f075c1ea84ba81df03bc47983fb119d03be1fe84091609007e00f80ef17d20d445dd40238a0e1424529401f8a1a14242858507003e045c0118b4716423c2418e845307b6252c2f18274863b0de4077840d1781008e18e8117003e008c28585070836189419287a307022d4443e853087030c7400f8117083618943d185e3064a008c3db870f09de0e0443685308f6f007c18e8117083618943d185e306f203bc5e0850b0a0e114c5a683fb15fa13bc3db47a38a16141c78383db03ae036c22988ed16a20ff48048afc8c4b106c18e8117003e008c283886310760c843128f0715ee075c43e86a50975189600f86f30976453418e81170836218c41d833108b20c842c286f706f203bc5e085070f460fec204862509de23ec43e88c88c4b178c37984bd06f2045c01186e50392070c283886d0a06266c56b91c3061a1894554827725123b6c39c47a3803e1bcc25d818f03220c742f185e7022e106c431883b06620c842c283791782141c43d8b5d004213bc58492350f462ecc21a8b8090c71614285850716a21a9427784bb15fa075c1fd8f070bc62d3220dc117091e007c20d86f71782008c08b8379063a21bc31784690a0e20ec19088711e0e2bdc06d886310d220f41fe884110d61af4278884490e3008c08b8379063a2f04077801f10de12f420d86f710760c8422c86f3229a21c4358850309760cc431784690a0e102444488c910c621a442286bd108123260c781910642008405a8f6f00be2bac5dd48718bc61bcc0e1850710f62b8c4de91c310e22582444c6f30386141c41e88951192470c44488718c4a04ac589441b8046007c08b831d0a0e0c94247845308360f6c4a585e3238620f4204887a90df16143878453091d1c3e1ed83dd0de641c22c2c4b3096a1bcc83e431d822e03bc5e0831d0b091af627083d6863b143428381170a162c74077831d08a60dfa1ebc12b07ad0c7625e850d0a0e045c5e08379063a2cac4a4862f1566007c23486bd09e2269c09586f707ae2b6a37bc19320450f5e0e481c3039a1b7478683d703451af628381170a1a007c0778b2515cd0c762868507022e0de400f80ef178213cc352858509de2b9c35e84bb031e141c28689a712920c740958bab17020e4c09f803d16e91af62868507022e2f04077801f06f216142778ae709e6269c4a4831d02562eac5c08393226e2dd21bcc1170a1a141c58a81170a16141c59886bd06f2045c00f80230a0e21bc4388b4115ee1a942f191c3167a106c1fd84b309de2bca35ec1170a12141c59c4379822e14242838b39022e14342838b150046007c08b83790a0e1af41ed832110de2bda35ec5e30de61bd4011801f022e0de437286dd0a0e21bc4388b3d23860fec204841b15e6239472f84b3229a12ec31280db066212f44d58191032609dc37b8add217602d43c288230d7a16841e345318836470a1bcc1170a16141c5984117803e1434285811706f223bc4a28b1123822bbc1fd85310e1e2cca477d31f0a1a142c58f91c116020fec1fe8b530e1e23ba4a2c379022e007c286850b0a4a13a44d2893b128a0fec1fe89570e1e221a4d2c01f022e)))) (q (q (ReplayFast.packedGroup 6 0x6cc07f8d808d07149c800852504de13e42878273061606cc0dd830701fe3c5c0ef81550b8a1994905862b070e1a0c29a85411f02193492786f88d070554315921325160f742f891ca8c5714fc2a28289251517162e58f850b8a3304282926b26060b74312d267140914162828d0319aa0e8c67945c58b96171448889cd0bba330c734824b1b4d17764fa82dd145d1716552926924e116d690090aa8b0b06e429245319e52124a291c66f09250e9e1d483a719a509f6085827c8a0b14141d283b11da9141675083ab1d0d13ae27583a507623b42275ce9d07563a0a232c465196e32ec1c68cb888cb119471a83931c6511961d2881286ff0e8c1bf444b83fa37bc70f82951aa110a62ac85530aba3b8a213ca2f0b0228b220dc3a50762371a20ccf6907560e8c66644178b5616b45a1440f83f248f21bec24b06f9103633282d087af32346fa8db5048a334a1e9c55b1e7e447a1bfc3b3074a0e8467d437d86fa35bc74a84331dad0df6213843d08523a321bdc5dd1ad90de62c585b48583265c57c84db15e507c60f8807b0e0d0a965b48b728547042421a860b082d060e4d6891c82670b6413c86570d3a1bec31583790eea205441182a50546483c34286bb0d7210e42a782c10f1242ec17782ed0306091c01882030eae1cbc2458132858318ac34e86fb04f20b641bc88230d72168435d84bd0cae2054342920f08d21de416081cd0efa17442fa84850a46181c52d43798eee1e14958435f81964132011c1e51fe1007e286801f0046142451b401f86f2470400f431d88122c5a00fc01f0a4a0de20e4c2b30281007e20d83790046007c246837f22d60c7200fc3790a1a008c276897506f213b4275801f0dba070c0e4850d0dca189c011850506f60df4322854526260f4c2e680c106bd0f4e1378273251d0df600f85630a6e008c20691ed06bd0dee576893710762b921afc35f06fa2efa192c4ef06f506460c88324870300dc9964379804614342838a3886bf0eac1d18b7483ff4b5c27340b5a0f61aea011c507004602d452241178ac61712077c1ff0062041c7c340b5816a008c2858a40816b1494011801f0a12141405a80e90836123408b91c109ea03bc3dd4117816a10241fe841b091a007c29280230a1214145788af509d603ba05ac41b0046142452191c1004628a400f91c10a4a13ac24680230a0a0fec08b80b50a0a239c06d83df07c2129c4d4411787f6178c34388e701b60de2077c5e3016b4c4c1af8644804702d4011850b0a0e293205ac0b523823fec0778023003e142c49d8903064e0ff41fd84df1772221c4ab80db022d03be011801f2382106c7fd85050a16124c345837f063a43ac29a85410bd603bc3268381136e224c4cc84dd07aa106419390df022e2ee21c0c28d0a0a007c34580ef1e9a0c7402f84690c4e070c0e6850b025605cc39987c50a4a12f4224844b081e0c9c2988b010d7a2b52077c6a50df102d628480230a16254c00f86270dca07240e186dd01de149408b8b4907f62bec80090310169045e2f186071e0e158c36683bb227503be011801f0c4e1b9428481c903861b7428580db0a4a23ac1fe8afb200213d405ac9b310762d2a011c01f0a12141405a80db022e008c0778527091a149447a840916b2178c989910b0c0d03be00f85090a0a141c43a887311e22d5c331840916aa178c98986f90c0e158c2c8854b065e0dfa011c11701de008a1afc5630c0d03be07780b501b60d7c1c0833d00e22d921c0c07116c10d7e1aa8349174d03be05a85250ce2045c07180db003e142428283d907aa4c4c885860701de0f1c937831d902e2bfc5dd4117816a036c00f86270dd21b9428281c90386073436e835f26260c7408b85271ff6123429284eb08d212f488586490c8a181c1c083db081a11647a683d70d0621a4447840913390e061ea837e86fb0e945bf411786be02d418e837d06fe1bc422f811686fb036c0ed85050df20e04190832f003e141c1be86a90ac6181c8eb438188ce12ac1ed437d90d60ff441e431da38218941af837307b602d40eb90090a0a007c98980e301b6076c37281c903861b7428386631e9a1be4355837d08ca12841e2926f06390df6197832123820dcc31384530b0a13c440e87b70a950d7e05a83d906fd02d61af8381016a1c3c20d801f0a0a141c1be845308b20f4c783837310d614c45dd93130646181c5df85f7161114c6282835317ca10ac37c84a517d90f4e20d8381092e02d4379841b07020d7c1be845307a612ec0c781910dee16148a685ef0bc6179c1988321003e189c37281c903861b74283873709de14c440ec87d108220ec42245318642008400f8531078e158c9434531803e00dc3db8f5b0a62205e1a98bd08f6f190c188473790d64c6c281435f86be0df63db83dc86bf1cdc00f80b506fa1a9420d832108a61164198881d07a60d7c25d85850322063c36688170041207635285050df11cde1c580b506fa1a941c0841b0a0a21b42f188e107c10df61c580b50836007c1bc837d0e6e1a2c34384190ac6173239bc3810c4b125c20d4381816a106c00f85052382123440e838106f21a1c1f084590c4a106639b8418902f2f9c5df8433074a2e2c01e8b7e86f33c1c1af840d0bc64a541bc43818836123400f881d0c920e0405a8ffb238211a431386e90dca07240e181cd0dba) (q (ReplayFast.packedGroup 6 0x50a471c8e309a623da5c1c5450a721722559c6cf0b95217e004912490bb18bc27086ba90a7340c1228e1290a316e42df854a909f00dc7eb48498c8618f42a54775853e05ac3ba483f877a47d241dc74f258520e612a86e3207114ee85990791fd500760509090801f0074007885e803b14ec186884e801f20fc29d884f001e0c2c421400f9072079c41d8849081e032c29d884f062e00740078197014202ec581830524ca214a29dc53b03f607dc41f82dd05ae21744ca88508a930ce48e7453b970614ec207830710922acc2a44b83803a003c05d853b03f607d441c8849108602845c0cc8b19860a5c6584b7f854234925bec6a5242d1a46331869095a309246ec454983f607d40fc8ddf1afe0a5c6f6454383022b4229dc53b051a150c2a491011e7925260f184e312912dee781931096f3016c7734b77899e4bd25bac7051ff92dc66c2828f1bc92db602f8f6e96d7038c0104b6983d64aba5b3c8f91e124c5a24ec18103ca12721b3c4cb0bae0d9a5b2c6fd0b4e421a5b0c7b7262e48925adc5ab24b64af42ff493389ae24ca43ac575260900460088874870300441c046a980221aa20c8c01103212d66008930e96af00447d64b538022409a5a8c01126352d3600892b4969700448e14b49802242f2140c011050117a600885e8968f00448354b4380223eca59ec0111ee12cee0088f488d430044350461f80223bc20abc01102ad008600880208a9700442a544258c3e12842124b3386e6215a577c1e515dd257e0f2895e96631bf47b249bd83ca26f2355c1e90d552cae2aa911895c709745714b2585663f22342c61f0d09070608c81c0842b157410a4b218aaa46b258fc3c123e92c7600f8b849637007c5d74b17803e2d9a589c01f17b92c4600f8bda961f007c5c84b07803e2e8a582c01f171d2c0e00f8b7a9603007c5f04aff803e2f3257ec01f17ad2bee00f8be295f3007c5e14af7803e2f6257ac01104a6103c7dd47c789021f1a579c1e51b612bbe37f906895db07949284aeb85ae3f7a0a5c1f302952b9696487b88c0707843014ae38b323cca548c6ff15212b868f1923a95b7185c7d24ad9880e40b22d7c5590b5d215e06d8f06907707ec0fb814f02a2214441d885695af100c05285ab1ee52b5600f8b9695a7007c5ce453b8a76103a568c4cf21112b0e0fd81f713292ace1178852954f094c79748098e0a175c4049052909b345c1488d9a8fa33b3c6e182471c051f2e6ca8d9f0522343a207c84d04de103c426465b89d20e22207c40f0a87196c2a191ce8cb7005c0078068881f03942f7840e862b0c5432d86fd0fa11b0637e85a90d711afe36086d70d7d0f4611785d91fb217ea195c32b0f5e1f2c1e886e723f12a962f792a09537114c8074a978d161be2546c1b7011640822bfc44308663962225c6610afd0c861a78e308033112c6868d588023004400c806f0642473a506ca0d18752a261a1835b1c8d283619e8c3c937b135494449bb8d9a17324dccbf3185d26de3c08750936b0d6c6fd49b38c1610c486549ad8cca0b4a4d4c7130e72067a4d3c6ff0a3912ce27484b292a733244a98ce8934b102c2ff4953886233ca3dac3f312a51e460f58f8e86cf1ed43c883e906ce4bac805499fa06e0b324cec35d1cdd17e61f985d70bf126666d38ded048a330a0ecc1d90df1265633282ce928b251498449619d460cf41a98eac8e2b158438a495f8dfe42c22b9c589072e16ca025c573009525760f580f68b9f07ac2e7851e88cf123c8a5846692b70e5c75a49578142424a4a9c5d71fb925260518fea928b1f8c0ad9052890b12148b949419db210cc6b8493d845e24ee829902920910f8e07283e2828f45f441a8119028d077633282d1059e07740ac8c6d0df124de33282cf1f7e4a2a499c3ff0b4e37aa482c4e11335240e6db8e410536354247ac00d001606cc0ca48f39eb24ba2255c6f909562052477c3bb1e0d23b669e8e3d0866396a475d21505fa3e02470c2d30af219bc875402389aa008a467cd6308663b0a464c4db03ca3dea449c48f0d25223e2bc866321d5222626b84d11495112e6f7844a8b1f163c2c886f8910f134c518487d935a2414097893290f71ebc81248798dea1a4a43bd2cf25a236d42a78db290eb18ec31f854a90e715e4331833a89d713ac67f84eb10e633ba438c3a310e121ce27583a319a121c61c88e7890df0efc886486d81b603541c2486b99160e946cf4869906a3ca2422c1e50986147a420c48d0a4d20f644b8065120d20ee33792528897112c6db481d893e480240bc59b094a0e1a11fc0950b3e08fa40ac61b0845204e25292f28f8b127c211462d851a18b23ddc4cf1e3d1ede9568f28848708ec06f82428e0f14dc2a2864c842b11048bb41ef8eda07bc30681070e9a1c1c10a91b08efb336419e8ccc8eef144c825428b8c3a0a2a3bac60b0212435a3b2c25f1ebd070617a828a81f7022c1ef85eb244e149a07ac0f5038203ea24ec51f20aa127239bc4011fcd1cce37e92a884a3029c2d682508def46bc347462b847608f400d862a8dd314d42a0864c849b02640da820b0162093411d87651afe34143c2829105d91b9611d808d25311af633286928d57121c290468783c640aa342c4a108391a0e6098d388b8b13e429290010d0609cc18581bb1e2e1712341c5270a4a1a0c2468cf10a1e) (ReplayFast.packedGroup 6 0x2f265b98be8933b1354269898089a326744b984d112ed267626a929a92c315f48e74347974a19121a2cbc9068a258473683471d250d16972834513390d461a88f249bc7378c65b82451b3937e667982451c1130fe95d8c3f06c20d5471e4dbd854e3c5a6dcc1f50ace21241064cab8012004c796820e987f30e41a98c3e9853431c9274c1b848e092c655477d8efa2f223bac10d24f90d261a48775048e36f460d83611b711dd66148dfb06c237e21a4c349048e398c3ba8cc486933a941a4834f1c093a9696a8cc49d473f1c7cd4b95841a3bcc29a8b949cf714d42a0864487130e2425383ca9ce33a9c74283411da1398e1a38349183d1dd61a78dc4804f009c3ba4e5fa44a124a662cc2b048e307219ec33d07ad1df63be834506a233122a5c54b0cd218749454e5b8b3a11ca244ca03125a12245544d8b849638fa64bcc970492362a5f3c2a517ce077a64fcc1924f62e8a645c333066a2fde29a9114936b2fdc4da82491859305660a8c8b04923f12645cc8b048e327a5f7c66302bd2f765f78bdd053a358a44ac1e7112934ae72d8293053e34aa72dcd63052238a272cd18f20e9226e16d889a9c8f06e41e24e318b221aba709c065115137f61e584e922fd04d6223813488bf117c239409181220902344c7010d111c0e38186fb16b937be2d4901c9ba304a469d4dcd82d635826e1c5a9215132c665886e49b7f38d433e8e869b770bf425488f4823f115408f4ce3871a338a6dac6cf0ac636c62c785c69aab3efc3478665045508f62ce823c86071ab41814ae195c235549208dbc80e701cc0448307047536be5d380c29b53170c2dd86689b37226c16b88809b273ca4807423d85f608f26c7c61b1f4121a64348f149b13118c1ea81de9b0f02844c84d85854a0ce26c1cbb9044536068d083369aeb12e420e4d6f8cd211ca6b6c6f105ee0b426b5c8490d1d3426488897319b704a44fa4bf99b4e363c14c8d0897ef2fdc5fc835b19b534fe152833499bb369466e8d3e985f3bcc1068009185d355e59e82289a9707940f188a49a8f11cc59e866904512fde6628cd1069e2fda6a1c44317691dde5da84471d3519ae3bb866b0a95262626d89889a731bec5bb4d259a4a36a41a58db29a4b0d5c19f8dbc91d3125c93d848e91c7238c25f84c111d134362698f7a99eb10cc2238cf4990f186c640cb9b1f4131f663e8c87086232025a2c1bb00e5259e2d68966967f2cfc22184451c812cfe71d84471cc5270e2208d3a935f2cfc5a284db135d26fe4e184d3137d302643a83368cdb19b46a68c0f0686355a336c66d06b60d04604466d980e0d3c6a146698cda19a42a54d039ec6340a2cdc59b08e5340e20083e699ff39ec3554cdd852a385a66cccd719920d046774cd39b9a36bc1a08dba999b16542a54cc39762047a65cc525092132c617c81de88bb11740af4c578d9211ca231c05b08c5039e04680e6989b48fc7024c2d9d5e309e7388c4d0682315a4dacc27185a26d46144c2d86820d0c6164ca39092323e5ac868e991b3c1c98b91ce98db3c3c6734c3b8126455a05dc087017530be29a822898331bc43474c13a462304c60c83611b65304e1a98355183d2fce0d881de97df2f746874bed853643425f4c15f03bd26ee2b189ba97cf116c19a4be5974e02fa5f1c6930d2a158c5ac4be181fa077a05ac1810d3602d2442c88517c2220c097887e97c304ac096888c910b221445e8129112117b62f690fe97bb0a6c14f8dc897b7157c8b741a98b1206a25ecc61d050d2f5e2588bd4979f2f3c5eb8cdd048a37f25ebc2470496328a5eac59b071112be25781d897a71a940ca451380fa144a5e8cbd105360a3c6954bd19a6e0a5470a4bcf991e36fc1248d82979b362464a82491ba10fb61f683f1080e28e2231c46320c905be71a816f1a892f267528ea2978f2d24081406d8f7201b25e1c56124592f0657a826c977f096411f4bbb85262e325dcc05900aa077a5dbc29922cd20c601c8830976b2ed45db8d6b0882351a5dbc42b085a35425dacd4b1ae92ece04881de96f3199434746138ac644f438386130c2a16342e342a5854a2de2427c2a5109d21d615288748b1b0a942c64a97854a2a5a5d8c2a52629163e152858e89570a942554815854a20525d7c2a520d91b9615286e485170a941454bab854a46ca5d4c2a523952e9e152929e8c370a9430d4ba5854a4c4a5d1c2a5260d2e861528ee4973f0a947eb4b9d854a4c6230ec2a50c392e6e15290a6968f0a945a34b99854a413a5b9c2a51f1109ae152826a967b0a947d14a41854a2cf2418c2a51e150436152810c8df30a944184473854a1be20efc2a503bd11ae2358b73148a11cc5204b7388fa361a5b7cf0920cd143e1528b79066d0a96152850e8e3b18646c9450f8a1e46145d48bb1068e2dca28ac03702023d1c05f45139e7200b438e450f96e62dbc2878513091e14525b7c50f0a260d6c247835716dd2e5e30590e6972b00247af4b9185523d025c7cf1d0f2a1db4083860d22ce157478e81350f320b6c8844379848e0de25c6c2b904f92e262b0829b17112e2e2b0828f17112d8e01c813c8a2b46542898515176e2ea41b1916b16c52e26916902f22852e1e2a98033065104d678e8033026926968a18561205e48b2351c5d707e61c147f786a313492e1606685d70b523dca47bc00b0036))) (q (q (ReplayFast.packedGroup 6 0x24ec926908113d225ec50f812b09c22c9a49dc9e7143608bc49d4eab9e0e3aac07183389f1f01940f58f8f0d55222e44589730142227a798ca1d1cb709cc0078d9b9cc6181a6a0c8ab114a42044514ca79b36226259fcca7194920162c58c408b5f16bc40249c3967e34d44e18d409873396c8dc43219c7a0c8461c43f987fa0fe44524e4d80ca226a69cd2ef239e3cf46044ca787ae0d544dc4a25994e399250ec4971891025e0ed809692df25fc16d896e913b288c44e8a251a7228724b5c96b045e25c249ec30d060a24f2725c30d0a0538fe1578fc89137226c4544e339c7e38cc1d68e4a9c7f38fc73083951c9921fe0f581e510fd24ee4f38a45114624ec51945af9e6216ba7f3d2c11c7d24f64f78a25115628fc49e8a5e9e7f11a47ec4eed92ba414c06589e49c6738ec1cd8e329883156c79f8206980b31041508c049a87186c20e42d985b2350a5a9c05d16a50216777821f02ba021430f49b7802a3bb24cbc9d913ba169c4e648cd85ca26dc1024891919a029c0528890919b265c05088cc9fc32cf476a4fdfa57e32fa7ecc52718913a4e98b8e929caf0f040604c439cae38521b1c36318853f1e11e8472847308e41364e418b522d021f1c5ef07c603948564659908e275c425889712d227744e586591dc9250e20289d8895f12bc0ef443f928634d421f8e409d27489419991dd0af20b4a445c0a7014a222a637c5ef1fb1318e331833898933f1c6318e9318de0d4c6244e9386c20d547494463859e118c1664a07945e0b6c5034fd981ca09b2778c22f1de13f5e12c83050c71255e48d888111fe24844ab89129ddb004c0ca8bb89b1b002497d4ad199362b446c64943887610f46a0493f927e16a44a146af85ee1aba72cc1b5027d18e611e90f925263bb423982cb196118ce0ca82a4827f00f472c813f01fa0432294c6390a5218ca7e3cfc708fd2dde2d486fd16ed3f1e23586630d253f1613888f88df303f437c4a13861227ca16cca13123e0b644864a1385ba284a7ddcb9118293ece1f5913c9f5b02247d4c25d253937966f28e55048e367a72bce57052e367a360c6c1237d3e962d485fc9f470c1c137890f105e2422360c6e30d813e6e48f858112393e462028f898bb23f727c3c9c71f03241c16b89c89ef7046414448dd91ba479a755cb4b07b53a6652e840b115137f6905865a87130e245b94db38e363c22670c49706892f561e583c7094a2f52667ccd11b66092c74e43eb8a8a3aaa1d9cf7b06710e766fe83c686ff0ecc1bf839c874f100c1f5439d874e3a641d58cce871f181c79e92a085ab0b541c78ce1073932666e28cef04963b42480c2730b9504b6097812d12010e361d2838c8837326420d4f7b9f0221d2670c3af19c13dc6053824e9ed316e4357858c9ecb0fe49704f6387ba1ee42f391ba9ebb06bc0ef4f59823242126a1ca0313e20b6c4854d2585124a3c5d44bb58a02149208cc11502311dde3bb8bb5088a350a669cd2519a517762ee89109c73427471c48158ac6163c36185c6895f12bc40a4f57a602280a509c2d714252ba64ed9207120d106e6d5841b1921166e326928f1749165e2cb859a95cf2ba45734f49948e10145224f47945a10145154f41948a291c20588a29e674b6c3dc441f893e107a2f6c58b0bd9289e5138a2c9d773aec1cc8cf2873b33241ce8e7495d33d8c46983f515d13c967418f251d6d3cbe8b590eb0bd6215a08bc707022d3cb65ce8d56947719942c7468d9e261a321f2c3fb07ca28ea792c39919dd3c7e40b8472971f111c5c74f1b8946108a584c4911e5220748554ae791a22b9c1fb8b088cb7196c1e54edf8d362462755c5390b8d3a4676f8e9106823aaa241c9d113ba241c4ed89c9090625a278cc97d14c6296c5778a2087c32d2c1f04f0d83c204ac2708f0c9e27158c2c785c89e2313a4785cf8116793bf60068fa8971f0a645c74027886a009a24ec4c3093920261f988089df34a348fd4ce389b2338a400c40910010de62ad837896cb132c5b2445187de1142778c4e321811c0e38087029dcb079478848519dca2142546c3bd15193b9e1fb8fee9dcb09cc007424d85ce09321e9c24b07a50a0690e8280938313744e04e959342338c4d54c6d871631b267cc4191d2a33e41d28ec88cb7196c1e34eb597ba430a1c4c389078d3a6e0e082b49d1f27d448882d7140d3a260bf9088871f0b5475a8ced07323a0216ac38f05a9350e2178d431d1d39de0098f5e90d721ac6ce4b53a43a2d4a725c3971c95046608c81de99c7137c2718b408a270e7c28947779d361ddc7448bb49343145c85189a0902b2e6c40a49a18582134c26a89a085ab0b5473b8ce29db73194740835b1d993576632816b1ab919ae33584729db300f488d4bf7844a2fdc11145778bca15da76bc09307053b565dc8f5e827724ac26b8924827304e409d80209d5f02dc0814ead8b1a163c2b186c30b993a9e09689d09d4b23e44704e6da1ba081a731c5df0bc23826424924e9bf72cf41124ce5835e2f82663c8751b092d3e88b860689f7129427d42d59d0239dc66740b3969e25da04bc1d5012e187a056c0ad01660b52322c9ad09210216042833a8b7b16f42db8b59191e1b0c2c643a98ac619121d0c59524190b5630f802103be046416a43478ac60d1a1c6c38d19c90e3e1d4838f0742331a5f4c10d027d) (ReplayFast.packedGroup 6 0x28322dac5b51e512a4e9348a9314dd0c060ec83011871153e5cd854e999b379c6d082471cc12aa60f287b4947338ec2bf8d3a9313163c2f844b189620e1a2f8c6c918ae09842f8454f99024a3c6c744298852153c74f85571d39153e2a785511d4109964c4826514712626556898915512f465e88c3706a630c25e8c36106aa38723e5cbd10f952a2e14f910494f7129c76b4a4da01e09b463792a2902b1bc440a4a399326136456649879516261c53d4a0f93d22934507837b1471325e93c89da9837383c60d8c96995f16b47b84c1b9836383a5ebcdc51da2091c7024ac593ba136c4eb4abd848e32ba538c5790675148637f852081e3072c078499d93aa275c26089dc931f22644fb83f513fd04f60d5813c826729c45428a8714d204cc53a45d597a21754687438d871a3c9244ec42f1c6d17561488d94898f267444e8a5e87272cf4115426589ae138c4c740e784ca039a1c6c38d072512fe55e84bf159a131c5624513958617521fbc6fd07ed02f687980bc8473092c28941898162062206ec0dd047109a62cc8268970b024c5eb4b5b83f2333242dc00f04e6216a560c3fb16b507be14c81ee8e9b121c67f45d58cca35aa05ac4cf01690fde1fb8b848ba7174c2ea874c957b2b0455e4e79901a14a2739c96f11fd260e537898309b629aa728c00b1dfd39367d484729c673ca42484dcf94ba283c16d891a930f13344c34dbf814622c26dcc0a3139921fe0f4887e84d309a493a467f807a44a40a1467b9ca219ec33f86811da536161d38eb49adf36fc7414d4182320a0a69ccf0707ba17ac19c48fb911a136446040e39e1223e407148e7a42206f246bc8e707de235a471c8e311f5340e0d58b72895f115c22a84ae96bb2d741ff840111f933d62ba90ea817b003c05e83809867472469f4c0b854a318a479c8f301652eae4db8f5e96d70d046194b5f97562dac1a9835518e526fe6a28d5f06b6302a344c5d90d1126764ce80b291f723ec47249af83ca148247dc8fb098e23c230dc9af137e13542708b5e88bf186c22f41ad835a3632071c3dd07b6038c72e4c4f88a61082573c4531f790e9e5738d03074d023e047915696d7313c1b08e9e87cf101c20288a6874f0e9c46d83e907cd2d7647d840316b917c62f8847281bf037c5b54bab9da63a1c1ad8c6a91a317642eb89e490331a144688cc709462eaa0d6c1ad03bd17c659e85f08943195c344445f9f1a128422f8c588d131c0440c868898bb157c872820698b7316c1a9835518b9316e75b835b18b5332e7418ebf08623b4a653ceef044e35ba1c9ce7907263342651c319063e39f217fc1df05fe3dea63ecf0b1ebd318e246833498b3186c6e54c499892138426f8a309893260426e897295832b042608aba897f12fc2698ac8816702cc52242c19d2a0b02616c11b1db90d7e18b835e97a7028c07a4bb3850a4a3c5d84b27805e324254ac6f10dea19aa506d0051dde31ba353ccf120bd088e1128b3d0d4e08941118d83167a004c00a8bd2940f0a7c4b849e19b9e3ed46b384311a9925c662c8eb11ce60d3c74f496b9356028447246258c5a189450148879456221c514490598fa33d46658cd491a3075c663489d89c225ea44dc89f07f2101c51546338766004c00a86328d5f2344050899a803b07ac00e46699342241458546598b5a18da2dfc08d176516f61238d1c8b7300348f8454ba4ea32c21c7c11117510cbe197854b108216e41c785bd222e16fc29281b31b0a473a2dfc38f0a9616e419785bd0c0a445c42085270a4a196428091cf193e0ce46c280e3094e3c1a2dec273001e16f22dcc32f0a960e3c139800f0b7e16e45ac8c8f0b8214942c6861309d218541828f68804f19f42a880268a973f6461f854b0616397c16c454b871e152c19785250da6445c7ec8c3f0cd20b6418891cf244a484c6c282f5059919a61c7854b065e14941388fd9187e09cc1828e5f0da616848fb84bd140e222c33486af1136393419389708d5f228c4bb8a4b13ce3bc450d4669923e220447f89211d96243a2a5c32f071e16e42df85c12002168461f8273001e09c4292860509d2152c16c91f7060a40ec5fa896b113a08bc48489ed05b627822a5c6690a9635bc16785410d5d0e3e197838f1fb212349778f3d1746473a1c7c32f141a2a5461f8f3d1a72473c0098e93071e339c5034a95878e3cf48af8d390b2e004c32d4a07940e2442544ca95045e2b7a506cc3f065e181c79e8d39239e4a8c7498fd9091a09cc16c830b22f10c861908a89141916be22086b70b5d25c61fe8c44927b0e9476084331ac1177e22a84aa865f0cbc49e8a1c865f30fc1978a1d1e7e09cc00782710bbe168430285bd194e3e1c59386130d1e197c33088511d1e029461684d7140a25c44904c2d880207ac28d87df0fc61ea40ad83b71dda25741b280c71e0d2c9e50789ff05ae246a4b8c2d71429177e1978c3f04e2177a1a4c3491859177e50e82730c0e3cf469c85df0bc2493c0098db9253a3e1c4b883ed194925c60048273240a0a948e749578cc2318a49ec665244a224a49dcf551c6519663458eac8b231b1c54b432f943a3cfc1388c491e6223a46248305061a0c2c139800f1cc60a342f986270c862a5c34b85910cb2328c225832f12ae24ec6a080a1130225c44bd924312ed0cbe197848e92770c141868957127a)) (q (ReplayFast.packedGroup 6 0x26665fc89991aa20a5470f4999852e2dfa177c17f05dd235e4cc82a11a32091463d431d863a235a4d4c16502d626a24cdc1d5173d24f613092da8ffb471c49e445193a627644e7845113b51ec62218cbc8db30a3c14d8d311a4e0d0469445ff853a3542195c5d71fc60cac3d887fd0f9a1b642ff48a583ce40d21f3c3e7114a102452d475b80721d6a49cc2731dd1232e774827311951b9e0f481e1133512162428581080a1b9a496ceb521aa1f2a096c19719b624e4096892c8d733e6435c4adb88a62b6a1d1c3a101810e561d18eb9072a3b3a134d005047e09a26f6c247224d32f62208d50980f096411e813d1fc10c761f8831c81e3078c0d3873d0e7e1cd40ad80f102e52ece01e83ca912325f405089d88fdf224465e89688f930d6c76847898e861f223c3c9150ef323fc097890a8d6b2c843aa880d053619f422286b70a511ace33e8d508c6f1d5440686348b0f041c098452b8c2e4332161c56317c62d0c54b41d388a644720b3c8f91e650586139891c826f114c295413582ce05847bb4033888e00cc18c860d020e0ec431b8821026a04dc35a86b30f2a1e640f081990eda20345db827f2192053c81e86570f121e343c3877903a61fbc16180770b0e07ba295c41f003614aa4dfc525092d203e4df9255137e0d8460346378aae18dc4078820944f00fc650431b863615bc873493f96e64592061c03f01850f961f28a26925304ac4e845bd9ac216f4687487191a23f72405d1bf0b521bf47bc47c39496286c4f3882f148d0a0e13982831f2a2ecc08a91c884af176412b45738ab61f0c3de8759101621c410343918ae60e5c1c88e8290e316b49664659856e08aa2b9c8711d6d156615085570c1610d415187c30f7a1d6440586590fb513261c5893f04e624a218fc38b23e907ce18f81f28353156c0d4413d83ae04f2263c5590ae5126e264849a87470e8c263476589a637b202ac0550ec9039e02a80e69d57165428843a184e60e82042c1f70109329e5a58eaa927b07dc65345df8bbe363a310c3b112790bfe31082fe8b5f0eb42d74f1183ae3d8a756c4f51e21084e3ee87690fd20c5c3a282570292084a28cc47d0a311cde0e387369bdb07a423e89a69b7330b41e4488b911625a46dc8896874309bc1d04b59a61a4b8a1d0cb590b9608fc84d83a1078937a64ef896d121628044ff85d903c23f721d0cb590b960e846f44b59861240ea54aca9516b212526f4c5950a224ae22a5c5950a951fae37e87ea9b6b09cc6da868e9af337a46d14d6b86163ab2607cc0f259609cc52d4c0f84e610148d14389a34e45c48b2920b0a6e0e22603cc0f06a6301a2aac5551b8a154c6d545558aaa158474146698cd20b026b1c2471bd9133e01b81011f8506a61cf807d223e06a42c4839f049602ac2678d6a9aa3358c6a883531af13b1608080709d7b0a3c70f4df99d7a114c7624a799bf237224c3ce111a0209146eb484992d2261c4248a789d2f185c22b4a4da01e31bc74b8a4c98fb09c463e41f383e6444a750c35b18c13a367de82ce99fb14d47af4a159242285416d8a64968f05fc0cf43dd8d620de20dbc1b71cad0f6e9058b46826f00cc09b8f83065109e613c89ca811b023467e426987b609a41ee4cb1a4360f1a411ce8d1d4210d46a7413d83aa32c2087c10f027918ae016824521fd0bee14691aa83bb199431582fb05e607722fdc5fb24da25b22fdc12925210f46417801f0b521c042ec869d0bf619dc1e845c59ff617123f5c5d90b52073a2fdc69d0e021fac3fe88230bf619f435c4f25855645f2785c6e922fa4a2a77fc6d10d1d3bc61398899014a271a327c69d0dfe1304327901a8c6b182c31a4eed80be4aca43ccf9310f23cb274fce9f068939e608881fb178d38be00d800b046e2f02714cf1d053e39e43cc4e1f9c5e387c1a98e289dbb2c7c480c3c10da6240276bc0ff03bd2cee2398a9720ba2cea765d22511f21eda59ac47f1669124623884911e4d227e032889e91cf239c89482889a8711646634cc39a86330a6dfc45703bd1b5660c86d498ab3a4c85540ab805a02ac62a4cfda11609a4239455f8abe0a748728204997b36fc53b4c95997a33f414e8c949d63078c0508fcc9d5b0c140ca4de9848a37a25cbc31f172d126e0c0849a97df2e745f74775836e1dd274fd1d11fb13a56139807087bf1f8c0e58fec87672e741ef85250f72129480783b305ee2652730c68f0c0e197c33088509c9f10246334e4d819a3cec19587209c770dcc1e24d9d9b3a1c148e94d9d94b61c0452e4d8b836e04fa65bc283050a006c8b04c799b3a362c65b4bcfa11639324adcc79190a091c63b433d994a0cf45e7483b8e4a20ea1cdce851cea0e6c74044c7875a256a059c4c7016538de0388fd898ab00b4101427f853209fa4cbc2591fae41624b3c45b12cd0cfe1ac833f18a9237646e89969c1f116c24a4de797a230d4713835b1c351b9e3738fb09b67130c55d4da199ce08fc1eb4239847233ba6cac6c90b7619aa11ccdc504723b42571c23d15c611ca640c575258d259e02d815e882f105c90c493f84e6259c139893e909313644c3445788ae320210dc5710435112e2cb886c81bb094c207844b01ba21226b5c55b258a447a69dc875067112c67b28f4683b3024c25881d8847308e475b454f83ae153a67fcd371c6a10cc7274c399b66) (ReplayFast.packedGroup 6 0x7ec27282410a6e166459d44e58a4a0f2c1bf8c1512d2249453388491ba1133e15584618612435222fc6190556192a21dc3090c320aac18785b9051110de59e8f5e882b096c11d4413858e15ec11480150515103e139800f16850ebe129840f0bd10ea612e9292803f007c4d44213803e084a09ac01f026900ce00f803286bf007c1af4399803e3dda1cbc01f1e090db600f928486d7007c8264369803e41ca1acc01f0e8d0cb600f87488653007c38942c3803e1d12135c01f0ddd07fe00f87ec83a31b1c23941cd84d63f820e4cbb90451070e60c8f2c830f002c0098069065d02f6139800f017a061c31d85b70d860b0a0c3c0bd0ac609cc00781870d262f8c32f86610cc6164c6538e9e830f09cc03880bd0ac61a2c2c785cd030e21444b0832e830f02f434586150b1902f63028e6104e6217c3028c191e5a1454197401f9636236c58b818700a63d1405e81c3003e2c9458e41c3817a2c7458d801f0a12142c26781c31602073436782b322da07245828afd17861e543de84130c1244f20e6c1c316022c4405e8b1d1636007c2158afd0393185c159910083872c4458d80bd163a007c0e1843708562bdc57e8617219a061e57c81871625070e58d8b11099e02f458e8b03003e142428388210f321f6427381970391061e1a08b1a817b2c4c05e8afd16362c0c28485070aa6061c2678b11088606740ff9176830f2c6c1ab834106b62bdc57c8b17028b014c22986851a7502f65818b1b003e10cc20a87bf0e221e943eb879910422c040a280bd030e0e6457f85931375061e5c38b12817b2c6c21984150f7e1f5c58185090a0e133c05e41458a12141c1c5836b15fe0eec05ec7d51621020e40a802fa50e2a5c897402b8d9a2a5c1d4401f805e2bec5818145003e00ac57e8b1b088e020a015c4311635007e58d814515f6007c5808557005e2c0c284802b160a00d40c38afd017a0ca43ca879f197a2bfc1de81cc817b061c57e80bd03760e5c57f90ef0a8a0e2c89c40bd872e2bfc877853f0716127c7b38ae501b604dc2308af717e60d6405e8b16830f00d4284818717e215642b98b1d052e2e44569402b828a00bc581801f16022bec0e18b170056155c0dd81d106521e543cf8cbd144e2bfa0e8c03f072e07420e1c02f1606051457d801f1602070c58e81bb007e02f478e87950f3e32f40e8cca115fd02f61c5839715fe040405e41c3805e464c581414595f6007c580802f16062c440a28b1b075a0da43ec879903a1051657d802f1606111472c8b1c805f2bec00f8b01005e2c4435b84f3163500be57d801f160200bc57e832d15ee05145828b1b03862c74089836d15fe107c229861086db155c286836d09c9051657d801f1602051458d81c3805e2bf41968af70aae0264284850b07623c7422383af0f2a1e6424f881d0e121db44068b2f15a6114c14c8bb721922be40e1894c828b2bec00f8b01005e2bf40a28b1c865b2c6c1ab8b12828b044c0a2402f963600bc21d41cd893e2bc20e1c2db0916070c0e686dd065a20b4857834f0ef50db61b687a70eb2155c1258efa88770ec45f8432d8a1a142c1964215894636fa00fcb1b042a2bec2ae801f09ca11045888511163a085400f8afb0aba1394218843b15fa153422f8611219a114c99783ea8a9b2bec2ae8215003e13942188afd0a9a117e302845f0c232c4c1a08af8803f007c581443b842a007c57d8b0316362bdc2ae843b09c9085610a8afe8a23085400f8afb075f2c0c57f8b1b0aba111c2724215803e2bec5818b1b1626085435884f30da62c4210ac593042a2c441dd85cd2242159458283af088e10c458e914515f90ebe017834115f20ebc3aa88d8875f1c440c38afd026e0d5c57b4215805e14242838215075e11043ce87990eb21f64273819d163a45b446c8b0489e714242838215075e110496c44e587320dac3d09180899f2c0c58883af16350e8e2468690803f007c58d8b1302023412041d1371639007e26783a30132168457d85090a0e144458d84f30d62007c0608e5707162b545888aff0882020c30884e489e7172c1c583c115aa2c4457f844101061e7c3ca81d197863c7458291931639007e00f86eb0a12070c0e886dd0a0e13e42798b551ee623c2288c4cf077e172c18780c0899f133c7e58b04899f2c6c58983a315aa2bec01a84cf0a222bfc04187a70eb223665958b068a2309cc87b83bf1ff60302267cb1b04e62bec28384cf163e2c4422088e4899f2c6c2f98099003e070c0e880f70e421da41388b07006a2bec58985510dd6141c33e8363068215c457c8b0f103601746aa8a988747426c13885a101320e841d188d90112165458d851116de133c58b88db86b62c4a46cc01f0dd614340e181d10dba141c46d8f7316510e8e84d83a10132168400f86eb0a1a14240e181d10dba34641d183bf1e12336c46c8f7316453466138909a9a0b0d6c58b43a3874613e42e54cdba61a1ab41d086db254a395a65ec39726490bfe37882ff05a12aae6f982491d3929b677c8a6d155616b45674c5387223b42625c42b1ad10d8e33e904516550d3637988171e0d0cfe629834d06ae0cfa1a6c363069a0d2c625436386c639ba05ac1e3016905de03281e70fc21f8c39a815b02ee072c4524c7b8b5237aa5fcc26f13cd03be14a80ee973f156c803820296ff256c124824b1a09))))) (q (q (q (ReplayFast.packedGroup 6 0xe1e67d82451c190c0e1818386890b364c4ca443fa00205021d3c29319110e3e3788d6d05a20aa41c742ff9f92149214cc43f1e4d09e62e68c4281bf037c01a802d1991037e5938daa8127037c01080931e0d077630b8d74830f1ee4607409784e646bc04b86070bc64a840c385e50bc2178c73b92a0812f09cc592807104e6003c6cd92ef0da21ba4197868b03ba2a5c2f28577251618649088273001e0cbc0218bb91daa08a42f2825904be2e7404b82fe83bb09cc8fa41778ed21e1428641598d1636c2049c09303bd05260048101240a2dca06cc49921d100ce1248ddf0aba0a641248b930066377a031c6b10dfe018c243817512d203640a48177112d0526139894304e60a340ee8665158609bc1838ecb04f226b4167814903b605540ac9033015a2db4692427984e6121c28b900f1c860e9c8ff88dd02ce46da0eec51708b90366243806302ea25a40ee8485051a0c1c06c8e1504f22722242c06303ba09cc37f8177080a29cc0a78bcb0909077603186ff02ee22bc0a78bcb1161018e16b89c905ba14f42a384870a2e0a344ed889704e60e9c0ee89d90b4e1014753851912d205047cb8aed0e76347403185ec8a330c1c4e5851913a1151e13788968a7b1bfc2438065080e488457687dd0fc625a43c2815b114a071c0e5874d05220c1c85c89ca82ef121c203817724411216458827315050a0e3f290b681b30a0c06c8d4088f32a4c8f9445d84e6275c48389db13b207a424243a784e6275c48389c513b207a47c8421b8c6e2f6a001c76d0e4a0ae48d8800304350df61558619018a193208fc24b06f9023e2d0826f157e0c3418786cf2026023c07f8c0f10623ad423c8de8811f1b3c18786d3157e09bc2d08fd908d2023c2dd85c3023e323c1d3928f1eb6473a1d3c5c31b2a32e208fc85910b6210c5548854811f0c348098309061e2afc13782d5023e023c2a3853d0b91047e187801704de255462b8b831fb20c2436786d3157e451c43780fd206e047c49b8496823f11740ef8ba7032a457422a854e811f255462b8fd90da6403408192b3011e3f941d382830282047c0218b48823f050408f8cc2874f489432240178012005c00a9297178d0b560fb82d504de0c3c364898904462cf421b8fe11b52406494b900c85ab07dc13a82610af2014416a85bb0b86351c2bd86a085ab15e413a917104be098412c910f1f4e0c3c36386cf061a1b4c62b82cb03be30ec0608525074e460c6c289c705aa17747054579a39e01747778579067515ee2bd853f0be11bae36184728dbb00d44d9435d999233bc9238341111e335a051c0a3014a25a21a8cf2724c20d441ae8e3c8d8f19947898b788d8b3bf45b1457f947215fc44e41ab8356077a0dfc89f122103ce0df81c5038e0194079819902e51ae65bf895b1a2e091469146b78202213a348c47305ee2ea2342cb0d08162c2a325ca3f14321fac4f243e9939e27641f489cc8c23221c304c88914be137452245ff99ca2f922f4c2471009173614e8ebc8a5b1c943b6852d211916de4db822886f7244c484891708d60dec486459998fe35141d88d608b1f0f1c67389728157156c12580aa8b1b3cd455391e080d300ec65580688af31b246ab8437058e098462b4573851a184a2accd351a6e0d4c69e441585e646e40448545082a3dea2abc28d0c9218b40a08d50844b08946c188eb1bf515362a6839b1809153660b8c231801148623984a51efd0cee794833b0af23a3228ac5210dfe1ae2227c151089d144636284728a1b05fc11788388a1305440f380650a110d6683183588a17124c293450987e23932279c1eb0f69133e4b689c7113228045028b7713f910b607184a5094e3f820d6cf09149a02545e7871b05f23622027c42d23190136026804f03590bc63ee87e30f0a056c85f82f088db0e6c689829f1ba511860098b52887727d44e385ab14010f8e2fd878687370a6c2ff4395872a0e6a1d4c2cb03bd0df61d88714867f0ea45d4801b082a0462164c089211d073e1f18274828f13e450281cf1402271c2d68147113209c44ef80cb1de2242c4fc828987fa2294394925c839f13e450281471132100c2d389c7014a073c39187a924ba27e20e7c1471132100c48580a500ca03d20a3c38b04e628040a384f9140a271c46e86fd04de277c29285d9097a073c18389f2828f0a24137814713bd0a2698f89fd04de277c1398a0112da060426689c7014e16ac48581e1034a1cfc3b3824f045e284a0a3c273140217644e3896d140a138c1398a010dfa029c56089f8818b051c26780c50d79051e1558461018a186415592110da21b3c0a3828903a20b24163845f0ace0cfc7ec830f087623843ad846d08423c9c6698cf71d22352414d819d13160df44b4433f9dae3f62144c14709e6031415586c70612186414480151dfa34ec19f45078556186482844f38c320aac36384f306121bd41448015022a10dc16944f38556186406c83091ef5051e06286191e2a047481b40c58da2149424b8619028e1b4429284e703f6133c363848f0cde07442f48b4b02ba09cc15589ad18aa2d8459e811d0846031436d44e78c7e125a272c437065d051e0a382ab20b5051e2678309028e1b4415586cf0c320a2408a843b06fe0f2c90886c70bba19940e689ac828f1b4415586cf061e0c2430c82890036051c5de843b0d8e) (q (ReplayFast.packedGroup 6 0x27e04f80f909be291407c84cd09be4c7c52140f9813e25ec4bb84c5263e25e204fc38b09a101264eb8049013e225c1398942813f101c4eb404988c225a44eb81e5097a115c44b804909de273444589d10892027c07b81c7019606844e2870504e2276204fc1e502b61f8c227404988ae225c230849912d2275c0f28847109612f44ee86ff207e1f743ef87e30ed21ebc78187fb02b611bc4e3873b024a11dc4e689d110ba18bc0978f7d0dc61a645488f97038e05f404f80f904aa27140249003139d01261e787b326420124386425590363fcc12a44778dfe1cdc84a446f93a2275c483896913ba40fc3ef8f0303ca12f423b445792d2275c0f284bd04e6241c4ec8b750fbe3c0c22b89dd08de271c4e8847782563edc93b446f93ae018c483445793ae12f413989d916ea1f7c7818907061a271c744845688c325a44ea8461112e241c4e889d704e62764382812b08fa3ebc3ef8f0312c511864b489d50302275c25e89d108c22764205846e87b7126c37083da88df1c142248af288c313f427f85c108c23cf48c4446192d2274422489d50302275c0f284bd120e11f492b44578612272a227c51b08fa241a224c12b120d10060448bce85b70c8436c9232848709cc46e85cb0802040403982731f360b6c16e8f5704de309c2c08a1113d60c147498a21048608bc5fa440184e6109c2e5840100e619f48d78504880309cc1378da1064e4be21e8c40104e6172c0808e6509d609cc2ee826f00e628c451689e307a20c1450b440184e62372136c0c7038e20dc13643fd8cf601ca1c3cbcd070e091c1258ca887f33aa490f439f84160c2c139917904e23d4467e82d5065d0a4e33e8dc880070a4c00140ab873e02aa047c273011d0f6e237844e874f11dc284437b8ab637b2195c6f11a850bb612c863883b3165c0ec42d582023d4a0a7c00908c102160ed845680b7016c042410f97de11ca069c4471c51020e2578c8680db076c74b4019810601c4139826f00322de4249922502ce406416a92fe803301c413780ff04e633c4041806d1b6a49ec927865f111e2f243dc808f038201c41398cf122e2020c23485a1003200e47ce804d1a06043c2928305181e3c64507837b03d221c200cd24b003227c4500890b13f6277c4fb814f07de034c195406d80e209cc6789171010611a42d083db00da17441d382ed092d0e9e039924b05b20a1c4cc89f114023d5c250406d87b601c4137806d04e633c49739171010611a42d08473074e151429c82ed15290f6e02689be80db01c41398cf11d8a4b9c8b8808308d216843798c190d92172c1f583a7007241bc1ed804d00da2e141e243a780e6492c5ec82d9133227c450089df1eae195c34442c797b20b1c348438d85260a7c68342ed970640c41f542899aa2387c1488998850719f41c6404d809a3e72041c5631d2a1b3c041424f849e35c46a6842b1acd093e7458443128100ae36683eb102a00aa126c3f9113508965c085cd074e326a111c223044905de05088d30b522352039ca49123e05dc51789db049a29842d583fb00e625fc05384df24b604ac3d68743034d09364ed807312fe09cc4548177145e029c1fe80c1123e01c47098bfa80e705dc51789db00e6297427c891f14ca16b41268a6104e609c445489ed014a032c1448a48849b276c0bb8a2f00e6297427c8a650b5a17cc1fd85cb14920c9c742417780e629740bb900112fd05de0398a5d032e05dc2248a6082ef01cc52e903114ca1bf44ed85a90a4a292425e84e914ae060484388290e82180c48f407393b601cc28b81770c3629944bf824d14c209cc454824f003b007481f81c716f61f7a127c24d14c209cc20388a8849b05dc532807312fe276c20285c8837b0284773818d9f9e414a0bbc3090a2e05dc6ce807312fe0794511817f1492135448f847f025636b20c4d2391ec22dd20bbc273115201cc4bf81e50a2e276c0508177145e100426c847f0a361f8c0ad8271208227b20bbc273115201cc4bf89db0142418451e90530e4203341848a2302ee178a039c073145e276c183830f1446299434e86ff0b5a135c86288290fca062445485ed123e07a42f2418983d6100480a407393b6145c03985ed11523a641fa8a61147a0c3c1388307061629944f68a230486280c34e822f0c6e062471d828283130624117830b04e2026483a824d031a0bb43c58767049e168479e418d851e4282039c9db0bc2298413988a9061e09c4183830b03d629944f68a23140608bc0c68099017201cc10590410e421e145b89262831b1784530830f060e288c1858a0304e227b44ed822f0c6e09cc45481eb14ca063434e81bd0fe22924324862d09a6343464a824b1ba518de53284f10507295c316864e831b1a744ed8179031a40e452b82830f1917862f0864513da09bc45489db0c6e3fe2322c9db105e0c1c511463789a629222f8c4d712b117b6139840514c1179637f878e8bc709c44f645e1861e2992224c7a30bc106960d2878908911786524897f123e04ac13988a90a4e11a44ed80a11c2603c22e4c1e509b616a463d86e3119104b64b98141025915ee11d86e50016004c03792b28af339745a78f5e8aef2fac473454f97ea09146094547994a273229ec9b9182a05ac35c412d825a156228ccf891455143614f829d1a2d012e6ed804b1cd50b0667189c10581) (ReplayFast.packedGroup 6 0x3ac21d2c6db1ffe0d9435189a2871323943b58a80870703b44e88a451e8217221b4c1eb080e1aac1ef874c86bb036c3ba8be900723dba1acc45306b10d1639283439d06376c10c8c44865b343c63f8d5f129e3472167c62507c63542144d317047109560298d3a849b093413984b084a3352c43f8894845f228c032891483fb3ea430341e585563e120e2cd631cd1069e0d38b6b186d069e1a1835b1c41060e15c852d0f8105e69128525091d05d64eb8907138e27444ee82cf139505864eb8907138e018c4ee4147861e184a078c14713e903b607680f102ea25f41838a210d3a05e450086b1123a291c8008a2d11ba1f1a078ca5b13b2247407681791402291c3b287df1e06058445382cf01e22884183897c82f303b40b088a706160c144be8891144205d40bf8a5b23d6257a078c4e101424962076ca63061e25f4523817514b613548f5891d0256058445381e706120c345108891140205fc14489bd1c8a03c457586d71b3a1ce40768a110cca0da200ec4db003905d60b088a713b205e48188a2d148e027c0ba4179948e298c4ec8161114e13840bac91d025612040f2416193b208bc4be825514c607f40b084bd09b6149452d4161845e09441828183140209544be816102ea1cf439c8f030f9a1f3c3ef817914b647042938a470aae295424683db149d05e60b0822f12fa078412a8a63090e269a0bac22f060a060c500826f02c225f40f0825514c642242a181a7038a05e452a809923821ab452d92ab1fc201cc1968ee502ea1f8416b8735142205cc3328eed05a50cb68e091ea84a309bc4f5825514c608bc4be8161144205fc859878d0e82180c52341fd93b209bc4f58161045e25f40f0825514c628b42e588dd013e029c0fe83050a7628820fec09f04aa298c117897d02c228040c1922f0e7e1d043b38829195e094435f822d03fa0a5c14e8e171f761562117c3071442276412a826f13d608bc19680b70376172c8698a2d11ba027c706432d860e28844ec826f13d608bc12a857b065a28b42e588dd1c0e32b41d28df4865b0c1c12a8a210616280453181612002296c52382cf8c5e490a12ac16104aa296c0f4830d1402276452391eb061e25f426a830914424a24144817f0e721b5c3c2903904de27aa12ac30d140227640b084f9206214944be8a2d04de4c7c25e89eb14aa48bc39c83090f0a427c510424382b60cb211cc01100e2473a008d1cf02020b3c1e88239078e0d14008809522962f3a008c0e9239e040400883d104e6469411c838b04aa473c080823900220e2211cc2cf239e09cc00883d1234a39c40808ce1047224fc8b2824304de27348638cab0d1e3134124835c84870dfc53d8ce6847310dc16791cf04e600441e891a51ce204046708671236a0d14570887701be08e41bf84eb19ce31b4409838325420cf46268a97093e080c712874f0eae0a743cd82430dba2e5c2b78e6a848739f46748327104108e68e7827300220f448d2810101d208e478782548473473c080827300220f448d282cf15c210dc7388ce1236a03a412a844904722734125824288930d1414e8e250d162f3a21bd20b239d090e1218cc887a30b3c8e7801104e60f441f28e710a4a01346a982730b8a0f8c18688dc87a3473c08082cf00220e741c580e907a20e2412a43d1a39e00440808389239e04041678011073a09cc19e89d907de273a167d1cf00320d1212acae10aaa31347958cd884870d0466b4011a39e0d1400c87b90bce17ac8e78101236a09cc97382690486095419e89cd13b210dc1fd83d11ce2493c00888dc84ab473c08080ff256e1ee42f385eb127a09a4121833d04a9090e8e78c29048509568e792e719e21bd48da843707a24894167924f0022144c8be830704a910de7c091f71c12271a1e8c24319c20d148e7852504de397c00c920b00a2059c8a98437067a2f5440b8ce71399090e1a291cf233e397c67091b5239e33c490582d9127e14941868d6b23ee13a412183d0885b2b441258abc882309045e043f39ede0f921e7c64b07e6287c52f87eb13d10e362fd877886b30ccc19a854126510b0618682d8851307a428e8f611d1109e662182792411088e4cc8289053a0e320dfc9a1058219a20d6c5651b61068620b81a0834b069433e8c7102d635da0d2cd5102d631d20d0ca830327105c54385a714ed05f60d69004812f149c139807104e2025c09282a7235e0cbc5fb89370a61025e74a817d0a4a06e4800830b09f23f641398097032606fc2a689f4812f3e143098096832705f418581470a4a06e4800827323ea0c1c75a854d107a064c19f81a111ae21aa0d0c39b034231dc14f8c9a834302941b0888102d634520c9c3611ab105f6292827102fa4c7c18486cb065e26dc21b417d9fb205f413881a103260c44197842d04e6003c2bc8bb90952128c6fd8c550926398c5ce419384e21ab40c98fe1065d0686280817d9fb211a413882732062149425e84e9065e3f140be8305044605042da825503420d6447f89151102246448589170ef2078c05081810c5e10440d243598bf6203a12ac969138e241c4e889dd13aa274c2a1901f1fa90796050806501e1068649088ab130227bc5288a5903c205440508317019606041ac417d936e31f2092cf17172a0cba04fc09f061e1e8c30440f985ba01ca04fc38b013e31244bb84e31495))) (q (q (ReplayFast.packedGroup 6 0x19cc33c867d072d010603d80251b5600b42c582470ab607b414b860d040e1f9c3a7875904a61db471a8041194639f43a581f3177609f42b580450cb2376a020c0251b560a5c0038d45005a091c2ad82070ea61fdc4128e810372010408987570e3e1f9c12982e904ee026417385a11c6a012c0d181e30c560e2c673849f185a1f1420f84fd0a823ca42938ba10e5604dc075404b805a091c2ad8297040e1d4c3fb88250eae1c7c3a787e70c1a02642c585a10e721cfc3a08769100620a402586b100b616cc1c590db19cd016e2ec87331dee43fc001881a8097156c1038755101a071c318867d01e501060128dab048e25a2003c0251b56156c123858b005a01ec15087e7008206640cd804b04a61f6c3a987f7104a3a043a7879f013216840038e1b103a480473a8ce701b1001e0128dab0fb61d643ab874f054204843138277000e0ad44304007804a36ac150876d020e46c415b860d03da001c3a581ef008a15ac1158dda809700946d587db0eaa20343a787bd0eb21d5c15081ed175a328c73e860b1022042421a82a30c6a1d2c00392cd0d361bec32985db029a03441cc40479ade18d2020c0251b56091c0128dab054225a4013c30b138d009604980251c36016c0748e35235e3a1c0138ddb05722edc3b9876f0e321d748918c450ff2012a013c05b004e467c9598c45235e00947418d6f00e60d3c2068eef1cd5009602d82a7004a09bc5ca4025854e3a0c013805b1b7a01046a28069188a009495980e9199238d46ed804722461c5c4d68f4b0422328c73e82f3021207c46f84041808239e202dc05b01271fc46a24069854e38d454585071d0d017603d876323c1016e71a91af1d0e0a7c034827504a604847418d6f00b631140b98073069e0b945bc8e6b0efe3bbc1a2405ba35e3a1c7418d6f1c6a01a413a8027199245c48d391871e2e00ec74285370a720c144cd8efd0aa20a7c1298af503be02446f8824923c225a43b0819d101a3a0431a8f1b1cf9009e8c8802704160c2c99b91790b722e9c6b780731832493c0874027841603f40808c451d0638d48c88e87232635140138e7d173635bc0b9834f1cd60a7c01f81f5054e386c083816d030639fc6ed805d1ea233f4113805b01262b9a1cfc60d000644aa034d1af00d218147cf91711ade002419781c300e501a67438e35073e17cc7428f6d07b639d4673806904e23cdc1ef812480d30e7c7428cc904e609246f88997065e09c403443db84e23db47428e871c6a0e7c66485f3047e04946f88097061609242c583db0b660f7e3fa876d0fe20a9c6a28e1b176e0adc15c8bf71bb50f6e1cf838b1c960dfa00fc171003d0f4660e824b18d10e9634a83fc87131324488402f902a158c0174383909a3692192c29b051e34ca177c6cf0c250b5e2ca8be2859f0504167423b994a0c2411d4251954a3202109c6a50649072e5a88a40838f156c73641bf81164cda0cfc57f0ab1064e6e68c6882e731140b58d4482530c342ee40eb81d63a12079c5d90e021802075cc451b56376c70d802905720a3c41d804a8167054405980eb13ce03cc54040eb82a2064c05989ab01d603b40b98b41025205fc34e838882e70c340754129860a2b72079c151032602cc4b589ab01d6228c48a825101da0c345a08b770b522ce407983f720062c52079c0c1037e140c2e58cfa816727440c98977114603b441980eb0326054418680b281d7064c4bb81510326245412888a301e629142fd80ed08d6102c48a93090fc21f7c3f187351e06056c075895d01422742075c1c7039605cc075819e81e7054452288a301da054448a819304a203cc184812904260e0c543421381da05440c988a3122a09440798309025202cc4194129936225a47fc85a9097a26841d288f281e705044bb80ed0816198c48a82d710d21edc79484691d2609dc98487e10fba1f8c39a878502b603cc0bf82ef0d2e1b8c23985ef13ce032c10940f3953e04a403280f31d6229d216bc0ed122a0f44505891502520b5c2ac43d18e0a29a40508ad88327228c0a8819301da102c48a81e706160c1c18789d114960f443e185a91ff242a42e58fb3097a290c60c9003202228cc1b286a287a303b420589d114961f0c2d48ff9215212f43088a43200628cc351904306ca02641e44193948a05461e88a4b02a2400445180ed02a20f442e5819307b627421b3c367100e4c2a1edca2908060c2c0528071045e2ffc07a87230e4e19fc10587fb100e304461080f105421b020a8c1511145090e41789e682a324544bb81e107a203b40a8824313a202841fb8a328487245458c83a7166e123471b415181da102448a897707b60c141e88151150e2b7c34389e71c6e12340be4151881201940f083df14ea0c4c0bf8527091a29fc0be815113ce032c12188a487bf10245bb80a101ea1c8c7818a1b148625248e08a2887b725dc48a83db025227e21edc3d1149625dc0a083d107b629a445e80ed16ee16a455d91c107bd0f6e48a81410ab20f4416b83da87bf172c06087ef19090f6e48a81e101da228c505866513a20c4413a8b770142290c1fb8f4d0bde28ca1e8d031145213e4186814101da03043f783d1110a22c42d58abf19090f468188a290806245427c830d06121fbc4bb81e1045e2f4c3918f0307a226145a38a7487a3286c0bf90311452100c18684f90bf6) (ReplayFast.packedGroup 6 0x7e46d58149168a008474083c3020a08fc867825b085e2e6c73e400784a60d0a002ce831c6a007c3408e7f0032007c6b780011be21654002881f065e46a2002c0071c6a00046f88005004e1d3c392803104a609641a140318742426413a801309c9007e00f8072804f00946d58e35000237c41d08555235a08146a2919d01bd00160008df1004a36ac1478004800f007c00386f30de2007c3758346803f3a0c0128dab000237c42aa8671004e007c60c86c3102a18542b185f3017a2d6c06f856b0b061fcc3ac85730409009e37a8fa90c0a3eb49278f13012a158c1e286cd250d007e0008df11d56007c84c823f08e6004c78388730471007e0008df103f2007c7438a9705ad007e0008df104b2094c71a83a11d0600946d5801f261a2f1406f8b2b0e9e1c947908342803f189c34a8e35004a36ac14e8e83000237c412c8ddb0ae2094c33885551c5e007c0138e810062037c59583630e9e1d5411c85f30e4a203497f8343009e43b473e40319c6a00946d580011be209641298e831d5602f497f85cb077e2dbc0188b2b0e9e08e439291d1068500c60128dab00523114016d1d10471009e0008df1074200946d580270062037c0db8d44804f38d40128dab1d0600046f882591bb615c41298eab0aaa2cac1b1874f047217cc39292ff0b960d0c1dd8b6f23a1007e71a80251b560a746ed86711d0600046f885550d620e7c002c2f31c3500060008e851c6a00946d58e83003e19c40138e870d2a0a740028d4516421d543c18041005a38d474180251b5600146a28b210eaa20343a7876d003e19c42aa80271d0e0a7410d8e7d00623d2c70d860d000609fc864855f1bb60b9c22286b106223a047df81b30391010615b82e3003205ca016ce35004a36ac00f86710aaa009c743829d000a351410d8e7d056a188c08e927b1f41001600f8027008239f400f8027008a38d40128dab1d0619c4743829d0aaa2cac3aa880d009e3a0411c802d056e3f240028eef1bb501160128e5901bd00b600f80271d0e19c40128dab005a0aa470d80411cfa00140858ddb228200a406f919718890106927927b18b100b600f8027249e19c471a80251b56010470d802d24f6316473e4041803e009c927811117b2009c5bc801e804f000474286cf004e0acc309402d851e09f43b7878105c1009e0008e850ac6009c1be8e1a804f38d474180251b56351459087550f060a6c00f867105c235140008e851c6a3a0c0128dab16421d44385829b00621b3c2b1801f0ce2155415c8ddb004e20549438a971cfe05bc466402783ee17cc3028583174a08e42b5832316cd007e0008e851c6a00946d580070ac6117c70d828f0d9e3a0c8718e7d225a3514590874f0eda09f473d912f04e2012a003cd6f00e500167418e35004a36ac14e8555043635141548e1b00060ae43bf82e0800300046228005000e00946d5801f19921cc43af874f1e720a34353401f9cb20012000c005000e162c0128dab048e156c5d68029004e332471a82030e9e1d5c3af8719046a000403a807f010206d483a896901d2007c0334027804a36ac00382470e621d7c3a791591d050016003858b004a36ac123855b1a8a00c40138c451c6a0a6c0b982070e9e1d5c3aa87530ebe1cbc38c87830fee1cc411a82310442000400280cf0102019c5f6813103c60d7c07b87210e461c9c3b487a9100e00b42d985b109ba0ed2016c80104ae0af41714027804a36ac6a28031000e162c123855b1c6a0a6c103874f0eae1d7c3978731046a08c4664800500ea0204080802723ca00b40cb88ad0e5a079c0b1835e805b38d40128dab1a8a0a6c01882ab23ca386c0cb805b0b0d009e080800f006e00946d58d45006238d414d82070e9e1db4743804704fe39f470d811d02920082003c0251b56091c2ad82e7000e33240138041005a011c73e90e1056e00946d58e871a8a1f6c3aa87831c6a0a746b7804505c5011e0128dab1d0e35143ed8755101a38d414e8046808338d40128dab004e001c66482470ab60b9c5de8d451d0600946d58b210eaa1e0c14d86191e4a0aac062800d022a04745378285062233942ff8e7d0d3a0adc0cb88ad2002497c1708b6914d5009e0038cc9004a36ac123855b1c3600b46a28031052a081c3ab872f004e189c7418e3500b6161c077819700820e2c26f80c11d021b441c44041848e156c10387530fee1d543c1858b18820de437e85f509c201041b6405b9c6a01167628172804f00946d58e1b005a351401882470ab60a541038755101a001c66482eb05ce162c5d68e870c1a209c74081bb1c6a0ad40138310805b001c72c8cc8804f156c103874f03da1ac418681c718ba21842e98044800f0b9c2c580251b56091c2d0809900f6001c7438e35223e1d3c3aa87530ebe1e0c3fb823304a6009c1598bbd1c360a3c016867122660dfc1ee864880970adc15c8ddb21f64064735834f188900b61708239056e0ae487d8dda804f00946d5824705ce001c7438e831c6a447c3ab871f1a8a0a6c2d0807b005a1b44013858b0e9e1d7c11982530eaa1e0c18889690556386c02582b7057209ec6ed90fb063639aa025cd451c6a00946d5829b12520b7a020c67705760b82016c0251b5600b404c8e8106fe3c8a003c0411c36001c6a280251b5600b4123855b1c6a0a7410387530fee209489a8e80808b)) (q (ReplayFast.packedGroup 6 0x4949058147029a03dc0a2414d8076052600c8526828f036c1379066828b00ec8fb826f0a4e48a475241258022014c13983510202459409889d907f641bc64b85591b4638f46e08e6715b623b438a403b966a00ec139810101da08e401b87f904de0c3418482c115d215ec76582550d92306a01dc125181e09bc0b38145244a00ec13980ed080a373a01dc125241633c4973814500760404098845c8077303c78b803b0ff224fc0ab81871296199c2568d6a828b04942388495181e482c06d826f20ce0404139823900a61fe419c92ff01da324c09bc40513ad04c608d835318f20e846f14125824a08e4137810f1d4a383c039847f1ac9049609280ff241609bc8338131218e125c1d2413184e6040406f810f00e616047298dc51c0a09148fb4125824a04040878273047203bc01b91d11ca64bfc64c91f6824b3a4c11c411b997e35e41d08fde82273314634410f84e603b2085cfe91ca904266cc8cb5049638b2083cd21190609246bb410585e60cfa07bc3d706a6306a079c097012b00c402f8f3d1195024e0188f3c8113024c467405f812a03dc02f80311932025407b805f006202245eb409580623fdc018805f1da2394c0798105012a017c07b8dc500623b442f9820107a60a3414d80eb2332357a082c03100be3b441d6800081e7017c76680f71b8a03cc28b8e5300920c2c0dc89c70536357a079c09713ad017e138810701e6017c08580010212041c08282730be644fc3a987f7098e043c1d6800118b620fc76d410fa27e1d4c3fb837b17e9017e04c810b00be00041a0803104e6225c4e280f51e7a1c8443d89ce8217042c0848107020a03dc0188273048e043c06085b90716044c701811b1e0216f208dc03101ee041408382470002046c21e84331c0237fc0e9823882372e246f2411384e600c407b8105020e042408780c10b7245e41238001001e12f41e1838106b630aa087c001036a06ec2de87d1075a110c5e1879d0eb22c846f2410b8212043c11c810526622fd42c5810a821f00041ad8239020e4cc45af829d1879042e0838001006a041413985f316be2fd42d785e9063e3b6a084c0310212022604481fc8213041c079c0f30001041e00080f71d2a0d6c60e410581ee00c46e38001047203cc0829331065d0416079803106b6465c63440f39d2a09c42f980eb01e60ec41e985890b16316c11f8bf481e73a5407940958b12162c04a8eb681ef041413980f6820b09c409280311cb6025c50e40f38062019a075d24517f63a5406fc0eb01be33aa075c1070ce208e49238105192203cc664805320de01bc63f800d19760a6c07581d325da33a2075c105192203ac677410799de03cc7cd410581de491a07bd0f5047103ce66480f317f60d6c67740f3997603dc07990c7249103de923810501e6122c675823920de03da082ccc901e632442b08cbb05ba122c67589a5013e33b49238075009a31fa079c0f3248e431c65d8cc901be33ac0798cef0aa6491c648810700ea31fc01c810500dd01d600c91ad05362e243aa8ce7101a01d4038410799de3324082806f001a00e463f8433068233a40e98cd6820b014c11c40f7999231fc221843319da051467440f399de491c06f8ceb197603ac64880ef8ff208e2075ccc919e6157401a829d16560d043a7875519ae20340758a9b08a632740018421196503ae6798ce912a6463206fccc906ae33ba06cc0310b950346018856522d102ae2e38031847202ac00c8030819f291451983f5114502f64618d8713b102ae1398e36812b08fc7024093888e10c46ad408188aa363a03fcb5f088e203a03ec8dd061a10ea03dc001085611043d88ec3219a25c203ac37f009a16641c5920b102e13ac13980ed064e004401b858125ba04dc54b85050a52086c2d38ec080d345ac2498375191d019e3e48c68800b00141ad8c9880b709cc1f24057846e2f3a027ca29122204ac4b9404b8cfa01ca023c9d70b52297a022d18f0329010610a8422806f16040394029974634fc08d8424804b00a42c280250616036c0eb8d3f0caa0c3c374927b092d00a60da906f005200c67e2832e8053009402b830f001e161413a80e516ae096c8c591d9060e05d465292ff066d00960da810d004a0c2c3f8906f02061614183830f037206ac4b38b790cca1c1c785814711ee0904138837f0796475c2a340258b0a383c0d5401f80ca0da2003cc670cfa30f2002c3d117f500060028e85004a36ac0038cc901be092c88f874f0f3e00a40008df10e360bcc70d801f1c6900a673a83c719ce16240d4807d01560dbc5cf8f431d01007e0028e85004a36ac0038cc9223e1d3c3928e83000237c411f8bbf04a6376c2b88216800f00046f880251b56001c14684151c360a3c71a4007800237c47d68e83004a36ac00f8c450fa61d3c3928007006200a436880268053007c01880291b163512014c121004a36ac62280290aaa38d46b78173119900c60008df1003e00946d58e83188a1f4c3a78725000e167c04480051d0a3a041e18ed91a8a00c474386b51c6900c60008df10112007c0128dab1d0631143e9874f0e4a001c2cf800507863b646a283951d0216747d68a29004e10bc21c81d11cfa39fc22a81dc804f16748988a971fb1001e0008df123360dc4003401f800237c4080919d1a8a0b240cb808923d200dc00280250aaa) (ReplayFast.packedGroup 6 0xc141858bab004200541c5827300c249ec03380ed015a00dc77a406180721522010cd6b00420a9411c405b809e00fc01c820b061614946508f510a7214d41538fd904de4a5c901914719fa016c912928b0de249cc5da405ba28e36bc4b38238809f01dc01c87f11fb201f41858305010a016c030804f101d018601c810301ae3dbc00187930896018411c405b8072040c06a80d71ede196c29f805a810b00e47b7826f010a0f2c25e800304e629f41e780ec810b00e47b78939000501f601c810301ae3dbc106853500b501de03b807d1f96034203ec2730aca01dc94385c70b26215c97f803912023f4a03cc50f047101de36985250d9e01be01c88e91fb101a622f89ad12a1019e0018039055e0ac4153880f16be2e3c5e8406188b229c202dc337047100d663480531da1000e0018025802209bc47c400380ce00040268035007201a4635829d22861d5c3cd874f04e6016c7ec806118ca362c06f8c250022319c012800300fa30d42188c4f18c101a601c805b006a01845928c6480c300d4033805b00723f64000804d097a027c0bc80611dd600446f3852b171610ac6304061813e02140338039000201344d2829d16bd00d611c806900a601bc026816502e20004033803500b600e47ec810f04e603a4012813f0282037c14691430e9e1d5c3b6871f0f3601f41938061015201e403b809d018614ac1568ebf171a389a061c0391fb2016c012896900de01340b88121010a068a04ec7390e7e0ca440186df0dda1802030c00100ce00e47ec805b004a09cc09f80df02820a348a187570f3601f480692b300de0184029804d02e200d40f6812108d20c64087824b0bfa0aa41598807059a1f943a09237010a02744b7897b0a4a0d74605409d813a05ec0d14085800200e42208b5e80fb4b4c5e1406980a63772033c0670072304a02dc05b071600e47ec8239101e019c0378001009a00e40b58c1d1712111c2198c6b18c2185c56d808508a6075c619405b8002016c03e832713a1016e02d806704e623741868309007a24b421d405b807209bc7ec846900de0134087827300d2172c02d89e3061e1b9c28c407d80de0134087803904e616ac03485cb0da6027c6ae40678fe200e4033806f009a09cc13780c3061a0c24779820b20b6404c0068f6f00d23494695807c81871fc4033806f009a09cc2e588dd00d1023e01c830d235e3bcc1059013041a002c7b783c716fa11d2033c06707161ac40378001009a00e43f891af101e2d7c0b5800701a5019e061804d0002004401c8fd9011e484c087826f1ede472447c8fcb041646440578067015a0ce400a8493249e2ccc6b540ada44a02b2061c04d00020044047810f1d260ccc19b80091f3e436403380ada4f647dc2d48a14811f00e429a8f511ede14d40fa80110a7e3d44107800b04e64bfc2ba8c8b17aa19aa03acde7101e2e3c5af40678072019a037c06f000200e403a89150616462c82d807e80eb01bc0008075120e023c087891b1242172447f40758072149471f91af00e9023e037830d000200e48c5905b00eb01fc48a406f807201344838075015a2484137830d121601bc37c8e5104763dbc047406f80de2f72056c07511fe241c08785a90b92246c05680010072149476e8066815b241c08785c9123600e413980df1ede4a04053852511a2244425e84e91dbe202a03ac907021e0c3c7d1892080df03143e540698072064a029c35b0001013601c8c3e807b00e40088e9301b6040c008804d0cca00f424282c517c22d9c11381d8807b0134139803900221b1c332814f243a19c474980db187e0adc91289ad1a724acc0aa808b015a0084061803d182621dc40791ad05361d543c182e0809b013401c8fd909263ca40f28039137e3f62026c0391fb2125c01c8fd90a4600440a78e9301b600e408180fb187e09cc0768037009a027c1fd8edb069a016c239825118a501360398039020609cc48881290bba0b742e5828100fa00f40d2403b89f62a5a01cc03b0472223c347803900ea00ec11c888f19e2013418786410c7604b4747903709090136092803901fe08e40268273091e116c76b914f096223743088ece807308e467892e701fe04041e38125007243b40e984530a6a01a201cc0ff0472014c03780390ff20404026827301da03dc08f8131026d047e139800101be39546cf8cff023d03de0928469020203fc1e584bd04720f1c96e807500a601bc01c87f90076223c02680e901ee09bc11f8eff0d1e11cc652832d0c4e1a5c4eb890713ba05a483f40f784e603b407f82390ff20404026840513ae03dc137823e824b08e401d888f0d2503fe01d8239111e006434940758472014c03780390ff200ec447804d04e60e2c03a80190d1901d61c5810104e621dc66084eb083612c4000859906ae0c9c03a8cf8809b08e4905803b108214944478f2f21d633d43478f1f0a221ba407f803b0a4e1494026801925ce33c49058101206247048008841024a05140a38665173a3a8c5ea80090765051e5e480ef032905169058101234e1fe429b87b90cb50496420924f19ea18f432183c707c2476a077c2f5056a0bf454b405b84e6051a01dc05b01de0044080810f0076052401b8e531932051202dc03b04e6049400891d10a7e016c81892ff020237f20a3cabf0b95016e02d81258202004402980db22ca)))) (q (q (ReplayFast.packedGroup 6 0x66497f803d00060f34501801d0a4a0f041dd8001047203ac7849213017a152c2c08e051da63adc7e084790f3e09143ca816f1e3a411c0b8401d8062066401e84690b42065400e89d91306061c535401d806201945658071159e00744c8406580621c0c0cc84690b4216042fe88070fca019485a89af008d019663380b700ca24c201ec003006200f429280d90776058a01ec031023d00a62b181590c91000e014803107ca469403a9001087e3ecc001814501023544317807d007a0fc4596407d88120fbc03e408190fa102407d4075957e00a401891a4805300a4809917500ea1b24040819507f221d47498f950a1d020603a86d30a4a066423480310b42067203ac0750a7214d401482391d26360203ac02922ea404c01885c701b2164c0408eb500ea0502040c03100520fac2e381990102045c1438a3b0925045e040803125fe066400a80190a91020601892f100520fac90885c70b2606649438db1010212ec22c90ab17620c1c0a34081823a020203ac1b51c8d00b613082c68053404c0d38fc9005214d40d2800103522afc06c838b005a01d2014c1a5033200a40188abf1b62124c22c8238811308e48378c3e805306942928199034a06a41d181170052440c6318238805300a449780c7155e0e9c55c4029800202240148238835300c40d386cd1f65069e29281a4822f069401882790f961b3c21f8116834b0bbc0d2407580ea30fa0d2c19908d200c42d0901304f206760ce80ec8347334465a8cbf171e34020cec9f7015213cc4ff419b80620faa0cccfd9032b00640964193806203420c8ca0d2349061e2c08fd08307102c3c89308830304d4075407b987e304c5af8edb053a01ec4d2417b82de452475d828308c9037e06c817b0062060425880de83030c3c09a417b861e03020bcc031156505de2608ff8805f00c401741758736240c14f8d0a82e706542518db882e305c46af416f82de37120b8c6b30ab105be1498d9e81970c5c06582c282db339c883837e82d30e444d241679afa0924644416589f203020b1cf0901a1000e0019222817b000c05e40cf8006033a0afc003037d055e001931c82a3000c0a840b3800602ca0aac0030d89053e0018176829b000c2c641498006073a0a3c003099d0516001831c8273000c117413780061fba09ac0031115003e00781388263000c2bb412d800638da095c003131d039e00180e68253000c47d41258006238a090c00316b9047e00183e68237000c2dc410f80061aba081c00310bd040600183ec81ff000c8bc40fd801e0f8205dc003017503ee001888481ef000c54640ef800620f2074c00f0d510386007819081b7000c89440d78006481206ac00323e9034e007861e817f000c05f40c180060302068c00304e9031e00188bc818b000c45b40c38006231205bc003118102be001888280d7000c03540ad8006225a054c0031131027600188b2811f000c45a40858006228203ec00311bd01de00188ba80e3000c461404f80062202026c0031171011e001888c807b000c47e40398006231a012c00311a9008600188be801f000c0074011838a369a001c0110072000c7b78020800709cc076801100060094202891a804b01c4008803d0042036c42c800304e603b4012804f03c2013404c80391fb21c3c03b86631e9201f40238a5f0dfa3c343dd8a1f14a61ab41b991ef256d01f634784e7039501de0088039143900f6001801104e603b4012804f013200e47ec8469007a3d22038c0110072123c7ec404f880a25ea01ec70509aa00f2026c011049a000a01ecfb924b10096012801101b60082012c0390022000c757824c8043303c00140118042009401c8011009a4acc9128fd9092626540fd8b4d007901369128017935a142a008c04d0072005c7b7801104e603b4292804f006e046a027c00304e60fa481884f70905013601c801725023dbc008800304e60b6407691f70a4a0c3418284bd07de192a020c29913861a0c5cd8040802f0044038803904e603b402691f705b21494137830b061a0c1425e8d8b1ce62854407812b12121fac4874011908201c4001803904e603b40088f6f2502013c4689001238240c41f78a09146a25d451f8315146d004600b91c10a4a0ef405b90310a4e21046c580fd00ee00441398ba325462f9c19a92fd0c66327c37883010a6a0384077859a80ef210400b91c10a4a362c1de80b7206200e44a58633060a0f8c40740178a4a2104001827307ca036c07d834d002e13b40d88cc715c9005e01c8017228e057c69d8f1117c101c629280771b1600e4038880e80ef09cc00180391ede01dc1f2803902060354063827301da09bc7b788d10a4a12f48189001073a47041e3865b12ee290c5fc891513a2292c2cb81e103021a6c18b89b90dfa16a43288135105501de01c810301ae3dbc29282730da64bfc19b801080e302644e8891504e603b42928fdb097a25dc2fd81e1061a0c145258a1b0dfa37ba037ccdd064a0e0a033c03900e10186568842d10a5016e0d38e1d1c320d3c618404f800600e413983f28043013c010830d0415013e01c8103009e008403b8003061a0c3c106808f0a6e21b43c98e8f0259013e010803904de0c34105820d1de62e549598539001a267a010c04d0042013c8c8806e8043013c0fa9191007e082c7a8852500b613a4057826f0a6a) (q (ReplayFast.packedGroup 6 0x11e03f807700e227fc35885a92152011c7fc84bd010226341888fff04c9020618389ff008e420c03f808104862a7a040c30713fe011c8418a9f00ee011c03885ef0d3a16a403f89ff0052055c033812d08d248dc28a81830fba1f8c17886270f0a056c401822d04da03d47d2809902c626e45bc8c2e808f01fc03b89ff0b52011c18380c50d3a3434063407793fe07a40f580ae80e327fc095808100e201dc02385d7061e0c1c06180c50d3a202c26980c68103020404d896c819b00c45be409b93fe0c3c076809b156e420c557409b93fe03b43828307061e07ac09580290bae033456b809b013203445568193153a46fc7ee8bdf0d3a200c234826b0912194434940d1819a27fc382830f005213c41e483650d4616a44ff8f8f1269026e076830f13fe07ac1fb8a04810327fc0f5812b010225b4187809b0222040406880f70d3a061406686ff216e130485487dd0b9e092484b409b93fe026c55b81771561026e09585d70292201c04d91bf159105264ff870503d61f9425f851e813703342eb89ff0e0a07ac095878d100e46fc985860110ca219c55185a50b460c4c0c2869f20363d3c0ff82490c1e15b40d2809b06d614cc33a844d057e1972040c307061205244c68dc3132501fe20480a8807b017c420852500fe036400384e909ee00f411c407f8102149c0a9868b0cbe149471f81511082019c03f84e9083a303403d89e080ff020429381530d16197c2928e3f02a2210406a81651222020429381530d16149471f81511082019c11c880f187e01fc5af881902d6311a0b2c16d0365054e37b80818166149c04b806710821494234805f02fa054c00b80d901aa061c00080050101054e420852502a6017c27484f700ce203c11c803d0719054e2928585164a36343478957047102060ce89c913a602b40a989ce80ab076c02a82d280bf40c40b2808100ce0c3427c83270002050402f880e82cb020427c80ed02ca0fec09b80ea8367241431080010756208a040c30d09f20504292808100ce203a0d6c64924d23b820d4cd15053e375a0bdcc1505361ae208bc0290776149203ec3bd0a4901ae01481990a4a045c76e819b01b203ec075800107764004274802f000e0a341828e310472484c01e81a908a6116493d8f09066204842398ae307b2077c47a806b0a9e01f40bd8a8483530cdc2878013002a35aa042c0ed08120fbc04241a7a00a025a0d2c0f701862b344a28ab6810313d46844037806e03b202fc05f0101064602f819082a3017c0a840b380be02ca076c05f01d9068602f81a0833b017c4ec40a780be029a044c05f0111064e02f8a6c828b017c0a2418d80be11420c3c05f07c9060602f88dc82e3017c20b411f80be047a0b7c05f084d058e02f8f5682b3017c133415580be2a3a0a4c05f1321044602f8aa08203017c55a407180be01c207bc05f159d034602f8ac6812f017c0684093873614346ec405f812e024c080805e81e738441248ee281cf039c5dc83a90725032e60f824b17f902de3148ee2812b0cec7774017802e0254258800100ce314400b8095096202dc18780c1030102de00b809501a23a4c78485ef016e019c2588001025a032c332868f0076203c76d84430165032e0658095006e03b2065c017012a12c401488dd1da1025604a8017802e0c2c18280cb012e03cc0a480f681e7020c065922502fa3a4a00bc0cb244a03cc0ed801681e7032c0338f59244a3f64249809701a2032c33289950d2217bc34780f7060e45f2065c09702aa03cc06582f5239a098406840cb812e03cc16280ca81e7044405b80f302aa0c3c003812d09260c3c04b8b7920b6237403780f08223025c06880f302210556041830b01e6025c088c17d01ef03041f2818081e719bc0ae8083025a097c130801903be3a4c0ec8f08816f03cc337815d1e52489408880b70552073401682f51d9503ce079815501ee0acc5bc40f785fe03da0aac493025903de07b8665112503de258802908e212547638ec9084e10647b580f71d65052e24b812c8197077c12f80d08193169c26583b6813706348de405d89b63dd43ef87fb1e061f743c287e908161bfc18990c5217605fc7f5869d1c92026c35d860d0296032c19480c900b9028e06080a301d5053e0188b7d145100c60338fd90b2218ec31f83af081e0342015c0310055048601881ac811304840444147861e1c1a08ec6f50825045e55f802881f700c497f40e580523e2a06fc2fb0445029e053814e817b0ffc2f840b78de60e3a044c6850049020e04b80d080fb00045af8ccb08623a8203dc36100a500a60cc8029005e23a203accd51b6e09146fb403d860a18ca014c02901be170c2dd86d300620c245ac80d1200a1ff46374029861a000a00ec03107d64bc42e385930971006604190aa800f0664018802900620664003924f01b20e2c1f5803d00060654809819301ca23bc03d8000800f0664003801916bd001e0188199003a00f400083eb01b20e2c03a8a0300fa15948238ff502e201fc61f800702d624ba03ec16f071611a40008239134a11042188497092613dc6fc4075833201f403a8eb5000206e4353807a80fb02dc75a86a716bd007601e801d00fa022405bc5651fea2d7a044ceb502aa2d7a03ec0751d6a0554044829d182501d62b290471fea30fc032c29f101d007606c838b0062) (ReplayFast.packedGroup 6 0x5c1e5830500762ee425389b68077003c18682a70616019c7ec8011002e0f2c01a809704c200ea023caab034500ee27f80e5094a02546ab8f2d161100d60078067002201f401a820d041e002415383050a4a3ab401d8228806b0044800800f002e00441e5800f0a6a00d47798305054e019c00884e90b6e26dc01dcf290a9100d60078209008d005e014805f0b261594055400f8022045c00b9197006a003c01a807b007500d600b8011012e0ef42928bbf022630fc01a8fd900ba23a40c8811b1fb23c94794848e801f2efc00b8011077a003c2ac8fe7199a110c09c403b9fb2025c1308011002e0ef40078035023604e42ef824e806b3f64000c30b0001005e5df8ca5001e019c29e804f081203b2007c01700520a240088377010200d40d58059001d00d60088289002e39640a0830d01c9003e0dc810d001e2ecc0a1401780220a241bb8373002e15f41ea8527021a484c17f8d6b03bd005e0d382888023005c04b8261002201dc5d2803501b6030402e830b061e3c940c0807e806b00448d7801700ee2efc0338035225a44cc02f8387013e28ac18784d0806b46bc03b853d0069005e00b8fd900a221e200bc017007a0044018809704be098403b8bbf0d1600ec0ec81df00da01541c3803d0062184202ac03100ee036c0608e5900ba3c941858021000201bc0cf8170802f46bc008c011010e025c12f826100aa005c779820f0a6a14dc3f8830d060a023c04591bb03be07241658520811f2e6c61684ab03be0b2c0e4408b80ee1ddc09b81711452027c67d408981f2008200bc009012e09840e1801100aa052c02f80890412005c04b800b0012097c77782290a7e150407e8384811300340058097177e083401683110a6e0c0a043c08b007e02fa02ac0110616005c617401180aa0304185801080ab019c02a80778052017c06c4055977e2cfa026c15f0616082a01ac03512210006008820b03760c3c0108e5900ba00bc324803d0166000406d8f2500de01340aa84d301121752000c6e9037600840008835009a015403b828f1a62349c1ad8c0321da1b6203bc0551a1634541ad8c0121da475202ac2910536110c6c8404d809a0a4414d8d96809b34bc1478d128003192434586e903760084688829b051e00046978f2521aa015408c4001837600bc026824f028e46e40d780771a36091c0ce85f7000101de374842b1a3e34b41238f25133a005408a9017066e119a026cd731896353a008c20b037606bc18780211cb2017411188350eee004403b808f010e0134049408fa02e40040678eb4810f3964010830f041606ec02e8223106a1ddc008807708da03b418790011d6a04944ce840b1c8101de06c81a1012500460dd8e5900ba00841058223106a1ddc0d7830f0022036c06c8131145212dc2a2893a802302c405c805d061e082c0108e59044606ec41a87770ab200440698f5d00ee020612f809680ef008472c820b0446017418781bb106a1ddc2ac8011016648948008490802303b40598021050a32dc6a0813303360044150861d1afe369413185a9151101c6503866c80bb0174183813e80bb0174182820a80bb01741838309060a046c07f802105aa01c4313800700ee025c040808706920bcc16d4087860a0c240438c6f0dd20cda043c2f906561002040c0ed01fe030404c8969015a277437e80b513aa1ab411c9003181101de04b83050042020416d80771ddd0206182802c80ef0c14807802d1e5101c61828021012e0c1c18480df0236088c0168c6f0006094c060838b0a9a01c403b80811fce004478e82a10f2a35ec39282191b4502061cd8175053e0d6c6eb40778a9a15641cd817506b606a2038c30712d20c14010830900e235444ee862f13a101c609789d080bb01740c5808723ca3f6202ec6b71fb1013682b8028806b03b4027840300ba013401a805f124100d601a804d061e2592026c071120e16ac01a807712360e2c35880d90ce213b4185804c80ff0084323912d00dd0136358804d122901de483804f00fe020403b8912810301fc0388701120e16ac027894726161ffc48a87fb245501fe48c8907012e013c052840316ca20a43d58771019101c6038807280ef1bf42d5836680e300d401e891a806b013c01a80a503d601c449589330dc602f201ac0770b56013c201838b0a2e00a407581031e8a00d203bc38b00e204ec49585a7009e100c0f585e50fbe1ea41db836507721f743d78b311246145c01480eb1e12040c7a2892718be46f41a785f880e30c3c027840300bb0e2c051404d89ba06b2010c04d00424004078404d8042011e02f803d0c920b3a011cf750fbe3c0c0f5805d024e3eda010c9c713fe011c0cb80ed00fe172401080c3062220cc25e826509862b247ff86db156e0d940de402193fe03b43828047032e00a41848071004201dc062817f011e01341b99009042613bc040915d031e05cc04c8023018d023e1848077018a03b403f8047032e27fc0948188810327fc01480cd140611ec0634077812e00844ff804701da20cc26c8071200627d2010c071061227fc076870500fe011c03b80c5004205fc34f8845093a1f741b2878520723c24047407181da011c4ff8071015201de41984d51b6501c60238071014202a2038c0a913fe011c076883309b200a426a814f155e058c404404781da011c4b6830f1409))) (q (q (ReplayFast.packedGroup 5 0x14dc10484108013019c0108ef300120ce40388320802319b4190829100b5003e00180cb18e1001e0018bd700a6044a001c02900be001c1828003012e0004637808500d5000e014809700be03ec12d825d0b2a024438d8f0700f10006008801d0c4e017c01280fb0336005c007809704be3c24001830b000208a40e4800917d23a6a000c011004a003c02f80d9012e3c24001830b060a00743138199262e065412f8261180e066c00b8001003200ac08682a91b9600b437882cb03be12cc022402d80be0b4423981d51c6213a425a402b843a00d408e8b9908e638c402180e0804b301c00b8001182a0074008803d004900760008017003a00ac01c802d0332004402f802e805b003c04b8f09003a00ac00b800100ea4c5c66f8341130d00ae00b801100be0004015803d1fae00843248224803b005c0088001003a00b4603806100670acc02f803d0c9100b6008805f003a001c0078097032a3c24159931712e10076016801d0022149c01580170022017c000802f007100b600e8017005600044c3807506a629e2015c2f305d900760088017006a017c00e828d0c26007400b8001180e00b435c82911829007600b803500420c2c09a8001001e00740ca83c6803b025c1308001001e3f6400e802b078d0076000800f0789005e008805f012e097c00b80d920263e7c2b2812101f60a9c004800b001a08a479482cb03be35ac274801c802f004401e89970002003c8d78017007e00ea00bc00f0002339c8d78429012e005c3f889970096041c02381a3009a00cc732404d9e3a1e5c3fb87950ebe2e3c716814d1bc1012e008803d0002003c01fcce7078e05ba01dc0f31a0100e60338b3e805b05ec0b3806e80230044000800f00520f1a012c04b18350046008852f001e0092008c00f0022009601280e3119500960148001001e32940758067235e1fc408580971fb2339c23480171a560084186830b060a163c08780a1014e0094577803880230964134823d027a05640738fc680030044016803b1cb20174176803f009a036c06080d51e4a0c3c1858001004215647f38ccd00de110c0d0404d805a00fc0078cb105aa025c130825f191900fe014905702f100ee8cb8fd8805b004404b8c071cb20174130825f006a04742398119005a0a2c1628b99043e2e9c01d8d6b01d215a42928028807736ec06b4035856a088c010401180ce3f647a885351f96025c8c8820b007e003c0088035036202ea01ac25f03be07240ae8b79092500461e1830b0181003e007804d0021005e12f82a7023200b2008c00f006a025c13080671fb2004482d8c2f1de62de400682c71c650046007830b0022) (ReplayFast.packedGroup 4 0x14060807d1e1202145eb800900be097401391b880230034003800b002200540338012802b0e6c0d44013801a001c7ec80090016008418580150182004c03e8f0904720d644f04015801a001c00580058006333c00783550009004e076800b000603041c580130b5237544d28e9c8027017c5254011801a001c00580031fbe28947328da30ab2399c02e91b904b61c6c1508545008205a471e400d8012149c3f891af00ce001c0058001187e08e40098021060a0a9c2318c391916114c4f08139028a319a004c0090259002e3388036801343c4003c0070fe2001c72c800900062cfc837833c8013001c72c807300120acc010810500163e4c3498fd9001a198c12a400d800638e4669877d051e092c0848e2b0696388a005c2b30d162f3c046800b175d002603980030d1e493c93d85690cbe19847d592fd0471001e0338009001a01cc018803d0002025c7ec811f0d16001c5e7805704ba006c2df8f25132a00444b380dc8023008437492130021003600480730006000403391910ace0ac486c800d002a1c74792895100d226d417b86bd10ea484a00ac00905620084033880f1bce0a4461f400980e6306493d868f16f2197c00480350382331c11c401380ca2d7a004c06700e61a3c330927b249e025c00483050a92004c00a91150002)) (q (ReplayFast.packedGroup 3 0x7c091802324ed001e0018001000a0c2c0b04003807a000a002c30d061e0014003805f0295001e02f802900621b52002c05f000a19c40038048800b0f8c0a0800f01121562001c0030002019c0028037033a393c04e40058016019c0028c730296017c00080090c522772004c00113a100160a5800500120034007c001120d0036000808323fa218c0be818c8013019c61f400580ce30fc0008ae8800703bc000c09700ce0014003800b0006003472c8fdf001200cc02f8fd9001e03b4003800b0ce2000c00084930272489450a85a9016d0016004805f000e19c400886490022003400480070016000c182830b00ce) (ReplayFast.packedGroup 0 0xc0038001000a003c07689d712d202b4423884b13ba2b140b080630e0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24587 : (runProg 6 (evenMask 217) (s24587,get4 s24587 0) p24587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24587 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z886 u20 20),(R (R Z5232 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2045,Z6731,Z2045,Z2045⟩,⟨(R Z2884 u24 24),(R Z7469 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1264,(R (R Z5399 u86 86) u106 106),Z1264,Z1264⟩,⟨(R u36 Z2257 36),Z6895,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3091,(R (R Z7750 u98 98) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z391 88),(R Z4912 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1493,Z5806,Z1493,Z1493⟩,⟨(R Z2399 u106 106),(R Z7035 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5072 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1918,(R Z6131 u98 98),Z1918,Z1918⟩,⟨(R u36 Z2664 36),(R Z7192 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,(R (R Z5255 u20 20) u84 84),Z962,Z962⟩,⟨(R Z2133 u106 106),Z6762,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R Z7602 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,(R (R Z4776 u20 20) u84 84),Z261,Z261⟩,⟨Z1308,Z5529,Z1308,Z1308⟩,⟨Z2327,(R Z6936 u98 98),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z7768 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R (R Z4936 u20 20) u76 76) u84 84),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5828,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2479,(R Z7079 u116 116),Z2479,Z2479⟩,Z3392⟩,⟨⟨Z693,Z5164,Z693,Z693⟩,⟨Z1935,(R Z6459 u92 92),Z1935,Z1935⟩,⟨Z2753,(R Z7234 u92 92),Z2753,Z2753⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4106 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5292 u20 20) u84 84) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,(R Z6828 u92 92),Z2153,Z2153⟩,⟨Z3004,(R (R Z7651 u92 92) u98 98),Z3004,Z3004⟩⟩,⟨⟨(R Z297 u86 86),Z4822,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1364,(R Z5571 u106 106),Z1364,Z1364⟩,⟨Z2351,(R Z6980 u92 92),Z2351,Z2351⟩,⟨(R Z3203 u30 30),(R Z7821 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5027 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u36 Z1821 36),(R Z5849 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2531 113),(R Z7117 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u15 Z728 15),Z5189,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1970,(R Z6567 u98 98),Z1970,Z1970⟩,⟨Z2793,Z7264,Z2793,Z2793⟩,Z3703⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4259 u86 86),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u88 Z1162 88),(R (R Z5310 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,(R Z6863 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R Z7683 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4883 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5693,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2367,(R Z7009 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7851,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,(R Z5051 u76 76),Z567,Z567⟩,⟨(R u36 Z1837 36),(R Z5991 u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2551 49),(R Z7156 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3522⟩,⟨⟨(R u15 Z759 15),(R (R Z5209 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2028 u104 104),(R Z6647 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),(R Z7420 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,(R (R Z5239 u20 20) u84 84),Z910,Z910⟩,⟨(R u36 Z2049 36),Z6739,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2912,(R Z7473 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R Z4747 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,(R Z5403 u86 86),Z1286,Z1286⟩,⟨Z2261,Z6904,Z2261,Z2261⟩,⟨Z3096,(R Z7755 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5811,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7041 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z646 79),Z5106,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1923,(R Z6159 u116 116),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z7198,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5278 u20 20) u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2140,Z6784,Z2140,Z2140⟩,⟨Z2977,(R Z7617 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z270,(R (R Z4782 u20 20) u84 84),Z270,Z270⟩,⟨(R u94 Z1320 94),Z5555,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2331,Z6942,Z2331,Z2331⟩,⟨(R u127 Z3162 127),(R Z7781 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,(R (R Z4949 u76 76) u86 86),Z471,Z471⟩,⟨Z1737,Z5832,Z1737,Z1737⟩,⟨(R u49 Z2511 49),Z7098,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3399⟩,⟨⟨(R Z697 u30 30),(R Z5173 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1939,(R Z6536 u98 98),Z1939,Z1939⟩,⟨Z2768,(R Z7248 u98 98),Z2768,Z2768⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1086,Z1086⟩,⟨Z2159,(R Z6843 u98 98),Z2159,Z2159⟩,⟨(R Z3014 u106 106),(R (R Z7660 u92 92) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4845,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨Z2355,(R (R Z6994 u98 98) u104 104),Z2355,Z2355⟩,⟨(R u94 Z3212 94),(R Z7825 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z512,(R Z5032 u76 76),Z512,Z512⟩,⟨(R u36 Z1825 36),Z5854,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2538 113),(R Z7132 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3464⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1975 u98 98),(R Z6591 u116 116),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2802 u86 86),(R Z7277 u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4498,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1171,(R (R Z5333 u86 86) u106 106),Z1171,Z1171⟩,⟨Z2242,(R Z6867 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3057 127),(R Z7687 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R Z4888 u106 106),Z353,Z353⟩,⟨Z1464,Z5793,Z1464,Z1464⟩,⟨Z2376,(R Z7016 u104 104),Z2376,Z2376⟩,(R u63 Z3242 63)⟩,⟨⟨Z577,(R (R (R Z5057 u20 20) u84 84) u86 86),Z577,Z577⟩,⟨Z1892,(R Z6004 u104 104),Z1892,Z1892⟩,⟨(R (R Z2593 u98 98) u116 116),Z7161,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3536⟩,⟨⟨(R u15 Z765 15),(R (R Z5218 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2033,(R Z6679 u116 116),Z2033,Z2033⟩,⟨(R u127 Z2847 127),(R (R Z7431 u92 92) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u86 86),(R (R Z5244 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2084,Z6746,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z7487 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4761 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R Z5414 u86 86),Z1291,Z1291⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6910 u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7759 u98 98),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5817 u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7047,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z659 79),Z5112,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1927,(R Z6267 u104 104),Z1927,Z1927⟩,⟨(R u113 Z2731 113),(R Z7217 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1045,(R (R Z5284 u20 20) u84 84),Z1045,Z1045⟩,⟨Z2144,(R Z6808 u98 98),Z2144,Z2144⟩,⟨Z2987,(R (R Z7643 u92 92) u98 98),Z2987,Z2987⟩⟩,⟨⟨Z282,(R (R Z4792 u86 86) u106 106),Z282,Z282⟩,⟨(R u94 Z1332 94),Z5561,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2341,(R Z6959 u92 92),Z2341,Z2341⟩,⟨Z3177,(R Z7795 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z480,(R Z4975 u76 76),Z480,Z480⟩,⟨Z1809,(R Z5839 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2519 49),(R Z7104 u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3420⟩,⟨⟨Z706,(R Z5177 u106 106),Z706,Z706⟩,⟨Z1943,(R (R Z6544 u98 98) u104 104),Z1943,Z1943⟩,⟨Z2775,(R Z7253 u98 98),Z2775,Z2775⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4202 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5302 u20 20) u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2214,(R Z6849 u104 104),Z2214,Z2214⟩,⟨Z3018,(R (R Z7668 u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),Z4872,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5624,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2359,(R (R Z6998 u98 98) u116 116),Z2359,Z2359⟩,⟨(R u94 Z3222 94),(R (R Z7830 u104 104) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5040 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u36 Z1829 36),Z5859,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2543 49),(R Z7136 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3489⟩,⟨⟨(R u15 Z739 15),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2002,Z6615,Z2002,Z2002⟩,⟨Z2806,Z7288,Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4660 u106 106),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5345 u86 86) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u36 Z2247 36),(R Z6881 u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3071,(R Z7739 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),Z4894,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1471 u30 30),(R Z5797 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2383,(R Z7020 u104 104),Z2383,Z2383⟩,(R u127 Z3253 127)⟩,⟨⟨Z582,(R (R Z5061 u20 20) u84 84),Z582,Z582⟩,⟨Z1897,(R Z6019 u116 116),Z1897,Z1897⟩,⟨(R u49 Z2598 49),(R Z7167 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5222 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2037 36),(R Z6707 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2855,(R (R Z7446 u98 98) u104 104),Z2855,Z2855⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R Z5250 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R Z6754 u98 98),Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R Z7588 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R (R Z4770 u20 20) u84 84),Z247,Z247⟩,⟨Z1298,Z5504,Z1298,Z1298⟩,⟨Z2295,Z6915,Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z7764 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5822 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,(R Z7070 u92 92),Z2475,Z2475⟩,Z3357⟩,⟨⟨Z676,Z5159,Z676,Z676⟩,⟨Z1931,(R Z6339 u116 116),Z1931,Z1931⟩,⟨(R u113 Z2739 113),(R Z7224 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3982 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R (R Z5288 u20 20) u84 84),Z1065,Z1065⟩,⟨Z2149,(R (R Z6819 u92 92) u98 98),Z2149,Z2149⟩,⟨Z2991,(R (R Z7647 u92 92) u98 98),Z2991,Z2991⟩⟩,⟨⟨Z291,Z4817,Z291,Z291⟩,⟨Z1343,(R Z5566 u106 106),Z1343,Z1343⟩,⟨Z2345,(R Z6974 u92 92),Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R Z7801 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z491,(R (R Z5022 u76 76) u106 106),Z491,Z491⟩,⟨(R Z1815 u100 100),(R Z5843 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2527 113),(R Z7112 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R u94 Z716 94),Z5184,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1950,(R Z6555 u98 98),Z1950,Z1950⟩,⟨Z2782,(R Z7258 u104 104),Z2782,Z2782⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4238 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R (R Z5306 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2223,Z6855,Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R Z7674 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4878,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1398,Z5678,Z1398,Z1398⟩,⟨Z2363,Z7004,Z2363,Z2363⟩,⟨(R u63 Z3233 63),(R Z7837 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5045 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1833 36),Z5866,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2547 49),Z7144,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2022,(R Z6635 u104 104),Z2022,Z2022⟩,⟨(R u63 Z2815 63),Z7292,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4702,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1236,(R Z5385 u86 86),Z1236,Z1236⟩,⟨(R u36 Z2253 36),Z6886,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3084,(R (R Z7745 u98 98) u116 116),Z3084,Z3084⟩⟩,⟨⟨(R Z378 u24 24),Z4898,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1481 94),(R Z5801 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2390,Z7029,Z2390,Z2390⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z618,(R (R Z5068 u20 20) u84 84),Z618,Z618⟩,⟨Z1905,Z6071,Z1905,Z1905⟩,⟨(R u113 Z2634 113),(R Z7171 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z2041 36),Z6722,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2880,(R Z7454 u104 104),Z2880,Z2880⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R (R Z5233 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2046,Z6735,Z2046,Z2046⟩,⟨(R Z2885 u24 24),(R Z7470 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4737 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1282,(R (R Z5400 u86 86) u106 106),Z1282,Z1282⟩,⟨Z2258,(R Z6898 u116 116),Z2258,Z2258⟩,⟨Z3092,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4915 u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1499 u95 95),Z5807,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2400 u106 106),Z7036,(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z630 15),(R Z5074 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1919,Z6139,Z1919,Z1919⟩,⟨(R Z2669 u20 20),Z7193,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3585⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R Z964 u84 84),(R (R Z5256 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2134 u106 106),Z6763,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),Z7603,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,(R (R (R Z4777 u20 20) u84 84) u106 106),Z262,Z262⟩,⟨(R Z1310 u30 30),Z5531,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2328,Z6937,Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z7777 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,(R (R Z4937 u76 76) u86 86),Z460,Z460⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7080,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3393⟩,⟨⟨(R Z694 u30 30),(R Z5165 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1936,(R (R Z6467 u92 92) u104 104),Z1936,Z1936⟩,⟨Z2757,(R (R Z7235 u92 92) u116 116),Z2757,Z2757⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4122 u20 20) u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1075,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1075,Z1075⟩,⟨Z2154,(R Z6839 u98 98),Z2154,Z2154⟩,⟨Z3006,(R (R Z7653 u92 92) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z298 u86 86),Z4823,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1366,Z5572,Z1366,Z1366⟩,⟨Z2352,(R Z6981 u92 92),Z2352,Z2352⟩,⟨Z3208,(R Z7822 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5028 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u36 Z1822 36),(R Z5851 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2533 113),(R Z7128 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨(R u15 Z730 15),Z5192,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6575 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2796,(R Z7274 u104 104),Z2796,Z2796⟩,Z3706⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4406,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u88 Z1165 88),(R (R Z5311 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2235,(R Z6864 u104 104),Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R Z7684 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4884 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1418 u20 20),Z5702,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2368,Z7012,Z2368,Z2368⟩,⟨(R u63 Z3238 63),(R Z7852 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z568,(R Z5052 u76 76),Z568,Z568⟩,⟨(R u36 Z1838 36),(R Z5992 u98 98),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2572 113),(R Z7157 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3524⟩,⟨⟨(R u15 Z760 15),(R (R Z5213 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R Z6651 u104 104),Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R (R Z7424 u92 92) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2050,(R Z6741 u104 104),Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z7481,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4751 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z5408 u86 86),Z1287,Z1287⟩,⟨(R u36 Z2262 36),(R Z6905 u92 92),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3100,(R (R Z7756 u98 98) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5813,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7043 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u79 Z647 79),(R Z5108 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1924,Z6163,Z1924,Z1924⟩,⟨(R u49 Z2707 49),(R Z7199 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5281 u20 20) u84 84),Z969,Z969⟩,⟨Z2141,(R Z6786 u104 104),Z2141,Z2141⟩,⟨Z2978,Z7625,Z2978,Z2978⟩⟩,⟨⟨Z272,(R (R Z4783 u20 20) u84 84),Z272,Z272⟩,⟨(R u94 Z1321 94),Z5556,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2338,(R Z6943 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z7787,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R (R Z4951 u76 76) u86 86),Z472,Z472⟩,⟨(R u36 Z1770 36),Z5834,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2514 49),(R Z7100 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨(R u94 Z703 94),(R Z5174 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1940,(R Z6539 u98 98),Z1940,Z1940⟩,⟨Z2769,(R (R Z7250 u98 98) u104 104),Z2769,Z2769⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1095,Z1095⟩,⟨Z2162,(R (R Z6845 u98 98) u116 116),Z2162,Z2162⟩,⟨(R Z3015 u106 106),(R Z7663 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4868,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1387,Z5581,Z1387,Z1387⟩,⟨Z2356,(R Z6995 u98 98),Z2356,Z2356⟩,⟨(R u94 Z3213 94),(R Z7826 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5036 u76 76) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u36 Z1826 36),Z5856,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2540 113),(R Z7133 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3465⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6592 u116 116),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2803 u86 86),Z7279,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4606,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1174,(R Z5336 u86 86),Z1174,Z1174⟩,⟨Z2243,(R Z6868 u104 104),Z2243,Z2243⟩,⟨(R u127 Z3061 127),(R (R Z7734 u98 98) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,Z4889,Z354,Z354⟩,⟨Z1465,Z5794,Z1465,Z1465⟩,⟨Z2377,(R Z7017 u104 104),Z2377,Z2377⟩,(R u63 Z3244 63)⟩,⟨⟨Z579,(R (R Z5058 u20 20) u84 84),Z579,Z579⟩,⟨Z1893,Z6007,Z1893,Z1893⟩,⟨Z2594,Z7162,Z2594,Z2594⟩,Z3538⟩,⟨⟨(R u15 Z767 15),(R (R Z5219 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2034,(R Z6680 u116 116),Z2034,Z2034⟩,⟨(R u127 Z2849 127),(R Z7432 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z5245 u20 20) u84 84),Z917,Z917⟩,⟨Z2104,Z6747,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z7488,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R Z5417 u86 86),Z1292,Z1292⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6912,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R Z7760 u98 98) u116 116),(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7049,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩,⟨⟨(R u79 Z660 79),Z5114,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1928,(R Z6301 u92 92),Z1928,Z1928⟩,⟨(R u113 Z2732 113),Z7218,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨Z2145,Z6809,Z2145,Z2145⟩,⟨Z2988,(R (R Z7644 u92 92) u98 98),Z2988,Z2988⟩⟩,⟨⟨Z284,(R Z4797 u86 86),Z284,Z284⟩,⟨(R u94 Z1333 94),Z5562,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2342,(R Z6964 u104 104),Z2342,Z2342⟩,⟨Z3182,(R Z7798 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z481,(R Z4976 u76 76),Z481,Z481⟩,⟨(R Z1812 u100 100),(R Z5840 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2524 49),Z7105,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨(R u94 Z707 94),Z5178,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1944,(R Z6547 u98 98),Z1944,Z1944⟩,⟨Z2776,(R (R Z7254 u98 98) u116 116),Z2776,Z2776⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4206 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z5303 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2217,Z6851,Z2217,Z2217⟩,⟨(R u63 Z3023 63),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4873,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5643,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2360,(R Z6999 u98 98),Z2360,Z2360⟩,⟨(R u94 Z3223 94),(R (R Z7831 u104 104) u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5042 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1830 36),Z5861,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2544 49),(R Z7138 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3491⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R Z6619 u116 116),Z2015,Z2015⟩,⟨(R u63 Z2808 63),Z7289,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4694,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5349 u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2249,(R Z6882 u116 116),Z2249,Z2249⟩,⟨Z3075,(R Z7740 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z375,Z4895,Z375,Z375⟩,⟨(R u94 Z1478 94),(R Z5798 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2384,(R Z7021 u104 104),Z2384,Z2384⟩,(R u127 Z3254 127)⟩,⟨⟨Z587,(R (R Z5064 u20 20) u84 84),Z587,Z587⟩,⟨Z1899,(R Z6020 u116 116),Z1899,Z1899⟩,⟨(R u49 Z2610 49),Z7168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5223 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2038,Z6714,Z2038,Z2038⟩,⟨Z2859,(R (R Z7450 u98 98) u116 116),Z2859,Z2859⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2121,Z6755,Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z7590 u98 98) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,(R (R Z4771 u20 20) u84 84),Z249,Z249⟩,⟨Z1302,Z5516,Z1302,Z1302⟩,⟨Z2318,Z6916,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7765 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2476,(R Z7072 u98 98),Z2476,Z2476⟩,Z3372⟩,⟨⟨Z682,Z5161,Z682,Z682⟩,⟨Z1932,(R Z6411 u98 98),Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z7225,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R (R Z5289 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2150,(R Z6820 u92 92),Z2150,Z2150⟩,⟨Z2992,(R (R Z7648 u92 92) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),Z4818,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1345,(R Z5567 u106 106),Z1345,Z1345⟩,⟨Z2347,(R (R Z6975 u92 92) u104 104),Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R Z7802 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z502,(R Z5023 u76 76),Z502,Z502⟩,⟨Z1817,(R Z5844 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2528 113),(R Z7114 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R u94 Z717 94),Z5185,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1958,(R (R Z6559 u98 98) u116 116),Z1958,Z1958⟩,⟨Z2787,Z7260,Z2787,Z2787⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4242 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R (R Z5307 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2224,(R Z6856 u104 104),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R Z7675 u92 92) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4879,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,Z5683,Z1404,Z1404⟩,⟨Z2364,(R Z7006 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z7839,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5047 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1834 36),Z5868,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2548 49),(R Z7152 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3498⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z6639 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z7355 u98 98) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4710,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,(R Z5386 u86 86),Z1248,Z1248⟩,⟨Z2254,(R Z6889 u92 92),Z2254,Z2254⟩,⟨Z3085,(R Z7746 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R Z379 u24 24),Z4900,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u94 Z1482 94),Z5802,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2395 u106 106),Z7032,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5069 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1906,(R Z6075 u104 104),Z1906,Z1906⟩,⟨(R u113 Z2635 113),(R Z7176 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5229 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2042 36),(R Z6724 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2881 u24 24),(R Z7458 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R (R Z5234 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z2047 36),(R Z6736 u92 92),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u88 Z2889 88),(R (R Z7471 u104 104) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4744 u76 76) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,(R (R Z5401 u86 86) u106 106),Z1283,Z1283⟩,⟨(R u36 Z2259 36),Z6899,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3093,(R (R Z7752 u98 98) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z406,(R Z4918 u76 76),Z406,Z406⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5808,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2401,Z7038,Z2401,Z2401⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5081 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1920,(R Z6143 u104 104),Z1920,Z1920⟩,⟨Z2700,(R Z7195 u104 104),Z2700,Z2700⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R (R Z5257 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2135,(R Z6772 u104 104),Z2135,Z2135⟩,⟨Z2961,Z7604,Z2961,Z2961⟩⟩,⟨⟨Z263,(R (R Z4780 u20 20) u84 84),Z263,Z263⟩,⟨(R Z1311 u30 30),(R Z5552 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2329,(R Z6939 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R (R Z7779 u104 104) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z465,(R (R Z4943 u76 76) u86 86),Z465,Z465⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7095 u92 92),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3395⟩,⟨⟨(R Z695 u30 30),Z5166,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1937,(R (R Z6483 u92 92) u116 116),Z1937,Z1937⟩,⟨Z2766,(R Z7236 u92 92),Z2766,Z2766⟩,Z3665⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨Z1082,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1082,Z1082⟩,⟨Z2155,(R (R Z6841 u98 98) u104 104),Z2155,Z2155⟩,⟨(R Z3012 u106 106),(R Z7655 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z299 u86 86),Z4825,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1381,Z5577,Z1381,Z1381⟩,⟨Z2353,(R Z6992 u98 98),Z2353,Z2353⟩,⟨Z3209,(R Z7823 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z510 u106 106),(R Z5030 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u36 Z1823 36),(R Z5852 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2534 113),(R (R Z7130 u98 98) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6576 u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2800,(R (R Z7275 u104 104) u116 116),Z2800,Z2800⟩,Z3708⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4417,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1167,(R (R Z5312 u20 20) u84 84),Z1167,Z1167⟩,⟨Z2238,(R Z6865 u104 104),Z2238,Z2238⟩,⟨(R u127 Z3051 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4885 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5789 u106 106),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2369,(R Z7013 u116 116),Z2369,Z2369⟩,(R u63 Z3239 63)⟩,⟨⟨Z573,(R Z5053 u76 76),Z573,Z573⟩,⟨Z1871,Z5995,Z1871,Z1871⟩,⟨(R u113 Z2574 113),Z7159,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3527⟩,⟨⟨(R u15 Z762 15),(R (R Z5214 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z2031 36),(R Z6663 u116 116),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2841 127),(R (R Z7427 u92 92) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5242 u20 20) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2054,Z6742,Z2054,Z2054⟩,⟨(R u49 Z2921 49),Z7484,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1288,(R Z5410 u86 86),Z1288,Z1288⟩,⟨Z2274,(R Z6907 u98 98),Z2274,Z2274⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7757 u98 98),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5815,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7044,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3321⟩,⟨⟨(R u79 Z648 79),Z5110,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1925,(R Z6195 u98 98),Z1925,Z1925⟩,⟨(R u49 Z2719 49),Z7201,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5282 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2142,(R Z6790 u116 116),Z2142,Z2142⟩,⟨Z2981,(R Z7630 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z275,(R Z4785 u86 86),Z275,Z275⟩,⟨Z1324,Z5558,Z1324,Z1324⟩,⟨Z2339,Z6944,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7788 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z475,(R Z4970 u76 76),Z475,Z475⟩,⟨Z1791,Z5836,Z1791,Z1791⟩,⟨(R u49 Z2515 49),Z7101,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨Z704,(R Z5175 u106 106),Z704,Z704⟩,⟨Z1941,(R (R Z6541 u98 98) u104 104),Z1941,Z1941⟩,⟨Z2773,(R Z7251 u98 98),Z2773,Z2773⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4194 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5299 u20 20) u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2197,(R Z6846 u98 98),Z2197,Z2197⟩,⟨(R Z3016 u106 106),(R Z7665 u92 92),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4869 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5583,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2357,(R Z6996 u98 98),Z2357,Z2357⟩,⟨Z3220,(R (R Z7827 u104 104) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5037 u76 76) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u36 Z1827 36),Z5857,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2541,(R (R Z7134 u98 98) u116 116),Z2541,Z2541⟩,Z3467⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5199 u20 20) u84 84) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,(R Z6603 u104 104),Z1977,Z1977⟩,⟨(R Z2804 u86 86),(R Z7284 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4610,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1181 u95 95),(R Z5337 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u36 Z2244 36),Z6873,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3062 127),(R Z7736 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z360,Z4890,Z360,Z360⟩,⟨(R Z1469 u30 30),Z5795,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2378,(R Z7018 u104 104),Z2378,Z2378⟩,(R u63 Z3245 63)⟩,⟨⟨Z580,(R (R Z5059 u20 20) u84 84),Z580,Z580⟩,⟨Z1894,Z6011,Z1894,Z1894⟩,⟨(R u49 Z2596 49),(R Z7164 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2035 36),(R Z6691 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2850 127),(R Z7433 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,(R (R Z5246 u20 20) u84 84),Z937,Z937⟩,⟨Z2105,Z6749,Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R (R Z7571 u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,(R Z5493 u106 106),Z1296,Z1296⟩,⟨(R (R Z2293 u76 76) u100 100),Z6913,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z7761 u98 98),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7050 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨Z669,Z5122,Z669,Z669⟩,⟨Z1929,(R Z6311 u98 98),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R Z7220 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,(R (R Z5286 u20 20) u84 84),Z1048,Z1048⟩,⟨Z2146,(R Z6811 u104 104),Z2146,Z2146⟩,⟨Z2989,(R (R (R Z7645 u92 92) u98 98) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z286,Z4799,Z286,Z286⟩,⟨(R Z1338 u92 92),Z5563,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2343,(R Z6968 u116 116),Z2343,Z2343⟩,⟨Z3188,(R Z7799 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z483,(R Z4978 u76 76),Z483,Z483⟩,⟨(R Z1813 u100 100),(R Z5841 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2525 113),(R (R Z7108 u92 92) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u94 Z714 94),Z5180,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1946,(R Z6551 u98 98),Z1946,Z1946⟩,⟨Z2778,(R Z7255 u98 98),Z2778,Z2778⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4222 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R Z5304 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2218,(R Z6853 u116 116),Z2218,Z2218⟩,⟨(R u63 Z3024 63),(R (R Z7671 u92 92) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4875,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1393 u95 95),Z5674,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2361,(R Z7000 u98 98),Z2361,Z2361⟩,⟨(R Z3224 u128 128),(R Z7832 u104 104),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5043 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1831 36),Z5863,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2545 49),Z7140,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,Z6623,Z2016,Z2016⟩,⟨(R u63 Z2811 63),(R Z7290 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3742⟩⟩,⟨⟨⟨Z194,Z4696,Z194,Z194⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5356 u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u36 Z2250 36),Z6883,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3079,(R (R Z7741 u98 98) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z376 u24 24),Z4896,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1479 94),(R Z5799 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2388,Z7026,Z2388,Z2388⟩,(R u127 Z3257 127)⟩,⟨⟨Z588,(R (R Z5065 u20 20) u84 84),Z588,Z588⟩,⟨Z1900,(R Z6063 u98 98),Z1900,Z1900⟩,⟨(R u113 Z2632 113),Z7169,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5226 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2039,Z6716,Z2039,Z2039⟩,⟨Z2860,(R Z7451 u98 98),Z2860,Z2860⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R (R Z5253 u20 20) u84 84),Z960,Z960⟩,⟨(R Z2130 u106 106),(R Z6757 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z7594 u98 98) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z255,(R (R Z4772 u20 20) u84 84),Z255,Z255⟩,⟨Z1303,Z5523,Z1303,Z1303⟩,⟨Z2319,(R Z6925 u104 104),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z7766 u98 98) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,(R Z7075 u104 104),Z2477,Z2477⟩,Z3375⟩,⟨⟨Z689,Z5162,Z689,Z689⟩,⟨Z1933,(R Z6423 u104 104),Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R (R Z7228 u92 92) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R (R Z5290 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2151,(R (R Z6822 u92 92) u104 104),Z2151,Z2151⟩,⟨Z2995,(R (R (R Z7649 u92 92) u98 98) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z295,(R Z4819 u106 106),Z295,Z295⟩,⟨Z1349,(R Z5568 u106 106),Z1349,Z1349⟩,⟨Z2348,(R Z6978 u92 92),Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z7819 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R Z5024 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u36 Z1819 36),(R Z5847 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2529 113),(R (R Z7115 u92 92) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3454⟩,⟨⟨(R Z719 u80 80),Z5187,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1959,(R (R Z6560 u98 98) u116 116),Z1959,Z1959⟩,⟨Z2790,(R Z7262 u116 116),Z2790,Z2790⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4246 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R (R Z5308 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2225,(R Z6860 u116 116),Z2225,Z2225⟩,⟨Z3042,(R Z7677 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z340 79),Z4880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R Z5689 u106 106),Z1410,Z1410⟩,⟨Z2365,Z7007,Z2365,Z2365⟩,⟨(R u63 Z3235 63),(R Z7841 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5048 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1835 36),Z5870,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2549 49),(R Z7154 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3500⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2025 u104 104),(R (R Z6643 u104 104) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7380 u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4718,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R Z5393 u86 86),Z1259,Z1259⟩,⟨Z2255,(R Z6891 u98 98),Z2255,Z2255⟩,⟨Z3086,(R (R Z7748 u98 98) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z382 88),Z4902,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1483 94),Z5803,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2396 u106 106),Z7033,(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z620 15),(R (R Z5070 u20 20) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1911,(R Z6091 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z7189,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨Z864,(R (R Z5230 u20 20) u84 84),Z864,Z864⟩,⟨(R u36 Z2043 36),(R Z6728 u116 116),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2882 u24 24),Z7459,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z889,(R (R Z5238 u20 20) u84 84),Z889,Z889⟩,⟨(R u36 Z2048 36),(R Z6738 u98 98),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7472 u104 104),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4745 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1285,(R (R Z5402 u86 86) u106 106),Z1285,Z1285⟩,⟨(R u36 Z2260 36),Z6900,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3094,(R (R Z7753 u98 98) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5809,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z645 79),(R Z5084 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1922,Z6147,Z1922,Z1922⟩,⟨(R u49 Z2701 49),Z7197,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5277 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2138,(R Z6783 u98 98),Z2138,Z2138⟩,⟨Z2965,(R (R Z7615 u104 104) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z267,(R (R Z4781 u20 20) u84 84),Z267,Z267⟩,⟨(R u94 Z1319 94),Z5553,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2330,Z6941,Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z7780 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z470,(R (R Z4944 u76 76) u86 86),Z470,Z470⟩,⟨(R u36 Z1723 36),Z5831,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7097 u98 98),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3397⟩,⟨⟨(R Z696 u30 30),Z5168,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1938,(R Z6535 u98 98),Z1938,Z1938⟩,⟨Z2767,(R Z7237 u92 92),Z2767,Z2767⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4189 u20 20) u84 84) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1083,Z1083⟩,⟨Z2156,(R Z6842 u98 98),Z2156,Z2156⟩,⟨Z3013,(R (R Z7657 u92 92) u116 116),Z3013,Z3013⟩⟩,⟨⟨Z300,Z4840,Z300,Z300⟩,⟨Z1382,Z5578,Z1382,Z1382⟩,⟨Z2354,(R Z6993 u98 98),Z2354,Z2354⟩,⟨(R u94 Z3210 94),(R (R Z7824 u104 104) u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5031 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u36 Z1824 36),Z5853,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2536 113),(R Z7131 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3462⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6579,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2801 u86 86),(R Z7276 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4419,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1168,(R Z5331 u86 86),Z1168,Z1168⟩,⟨Z2241,(R (R Z6866 u104 104) u116 116),Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,(R Z4886 u106 106),Z349,Z349⟩,⟨Z1447,Z5792,Z1447,Z1447⟩,⟨Z2370,Z7014,Z2370,Z2370⟩,(R u63 Z3241 63)⟩,⟨⟨Z576,(R Z5055 u76 76),Z576,Z576⟩,⟨Z1873,(R Z6003 u104 104),Z1873,Z1873⟩,⟨(R u113 Z2576 113),(R Z7160 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3531⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2032,Z6667,Z2032,Z2032⟩,⟨(R u127 Z2846 127),(R Z7430 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5243 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2083,(R Z6745 u116 116),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z7486 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R Z5412 u86 86),Z1290,Z1290⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6908,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z7758 u98 98),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5816,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7046 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3323⟩,⟨⟨(R u79 Z657 79),Z5111,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1926,(R Z6207 u104 104),Z1926,Z1926⟩,⟨(R u113 Z2727 113),(R Z7215 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5283 u20 20) u84 84),Z1025,Z1025⟩,⟨Z2143,Z6791,Z2143,Z2143⟩,⟨Z2984,(R Z7631 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z277,(R Z4786 u86 86),Z277,Z277⟩,⟨(R u94 Z1331 94),(R Z5559 u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2340,Z6945,Z2340,Z2340⟩,⟨Z3175,(R Z7794 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z478,(R (R Z4972 u76 76) u106 106),Z478,Z478⟩,⟨Z1808,(R Z5838 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z7103,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3418⟩,⟨⟨(R u94 Z705 94),(R Z5176 u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1942,(R (R Z6543 u98 98) u104 104),Z1942,Z1942⟩,⟨Z2774,(R Z7252 u98 98),Z2774,Z2774⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4198 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5300 u20 20) u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2212,(R Z6847 u98 98),Z2212,Z2212⟩,⟨(R Z3017 u106 106),(R (R Z7667 u92 92) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4871,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5585,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2358,(R Z6997 u98 98),Z2358,Z2358⟩,⟨(R u94 Z3221 94),(R Z7828 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5038 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u36 Z1828 36),Z5858,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2542 49),(R Z7135 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3488⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2001,Z6607,Z2001,Z2001⟩,⟨(R Z2805 u86 86),Z7285,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3733⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4658 u106 106),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5339 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2246,(R Z6875 u116 116),Z2246,Z2246⟩,⟨(R u127 Z3063 127),(R (R Z7738 u98 98) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,Z4893,Z366,Z366⟩,⟨(R Z1470 u30 30),(R Z5796 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,(R (R Z7019 u104 104) u116 116),Z2382,Z2382⟩,(R u63 Z3247 63)⟩,⟨⟨Z581,(R (R Z5060 u20 20) u84 84),Z581,Z581⟩,⟨Z1896,Z6012,Z1896,Z1896⟩,⟨(R u49 Z2597 49),Z7165,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z2036 36),(R Z6703 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2852 127),(R Z7444 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z939 u20 20),(R (R Z5249 u20 20) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2108,(R Z6752 u92 92),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z7576 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,(R (R (R Z4768 u20 20) u84 84) u86 86),Z244,Z244⟩,⟨Z1297,Z5494,Z1297,Z1297⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z6914 u116 116),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3124,(R (R Z7763 u98 98) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z7051,Z2454,Z2454⟩,Z3351⟩,⟨⟨Z671,(R Z5158 u106 106),Z671,Z671⟩,⟨Z1930,(R Z6323 u104 104),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z7223,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,(R (R Z5287 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2147,(R Z6815 u116 116),Z2147,Z2147⟩,⟨Z2990,(R (R Z7646 u92 92) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z288,Z4814,Z288,Z288⟩,⟨Z1341,Z5565,Z1341,Z1341⟩,⟨Z2344,(R (R Z6972 u92 92) u98 98),Z2344,Z2344⟩,⟨Z3194,(R (R Z7800 u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z484,(R Z5021 u76 76),Z484,Z484⟩,⟨(R Z1814 u100 100),(R Z5842 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2526 113),(R (R Z7111 u92 92) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨Z715,Z5182,Z715,Z715⟩,⟨Z1948,(R Z6552 u98 98),Z1948,Z1948⟩,⟨Z2781,(R Z7256 u98 98),Z2781,Z2781⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4230 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R (R Z5305 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2219,Z6854,Z2219,Z2219⟩,⟨(R u63 Z3025 63),(R (R Z7672 u92 92) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4876 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1397,Z5676,Z1397,Z1397⟩,⟨Z2362,(R Z7002 u104 104),Z2362,Z2362⟩,⟨(R u63 Z3232 63),Z7835,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5044 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1832 36),Z5864,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2546 49),(R Z7142 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2019,(R Z6631 u104 104),Z2019,Z2019⟩,⟨(R u63 Z2814 63),(R Z7291 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4698,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R (R Z5383 u86 86) u106 106),Z1235,Z1235⟩,⟨(R u36 Z2251 36),Z6884,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3080,(R Z7744 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R Z377 u24 24),Z4897,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1480 94),(R Z5800 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2389,(R Z7028 u116 116),Z2389,Z2389⟩,(R u127 Z3260 127)⟩,⟨⟨Z590,(R (R (R Z5066 u20 20) u84 84) u106 106),Z590,Z590⟩,⟨Z1901,Z6067,Z1901,Z1901⟩,⟨(R u113 Z2633 113),(R Z7170 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5227 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,(R Z6721 u98 98),Z2040,Z2040⟩,⟨Z2871,(R Z7452 u98 98),Z2871,Z2871⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R Z5254 u20 20) u84 84),Z961,Z961⟩,⟨(R Z2131 u106 106),(R Z6761 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R Z7596 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z258,(R (R Z4775 u20 20) u84 84),Z258,Z258⟩,⟨Z1304,(R Z5525 u106 106),Z1304,Z1304⟩,⟨Z2326,(R Z6934 u92 92),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R (R Z7767 u98 98) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R (R Z4935 u20 20) u76 76) u84 84),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5827,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z7076,Z2478,Z2478⟩,Z3378⟩,⟨⟨(R Z692 u30 30),Z5163,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1934,(R Z6439 u116 116),Z1934,Z1934⟩,⟨(R u113 Z2745 113),(R (R Z7231 u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R (R Z5291 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2152,(R (R Z6826 u92 92) u116 116),Z2152,Z2152⟩,⟨Z3002,(R (R Z7650 u92 92) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R Z296 u86 86),Z4821,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1357,(R Z5569 u106 106),Z1357,Z1357⟩,⟨Z2349,(R (R Z6979 u92 92) u116 116),Z2349,Z2349⟩,⟨(R Z3202 u30 30),(R (R Z7820 u104 104) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5026 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u36 Z1820 36),(R Z5848 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2530 113),(R Z7116 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R u15 Z726 15),Z5188,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1960,(R Z6563 u98 98),Z1960,Z1960⟩,⟨Z2791,Z7263,Z2791,Z2791⟩,Z3701⟩⟩,⟨⟨⟨Z141,(R (R Z4250 u20 20) u84 84),Z141,Z141⟩,⟨(R u88 Z1161 88),(R (R Z5309 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z6861,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R (R Z7679 u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5692 u106 106),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2366,Z7008,Z2366,Z2366⟩,⟨(R u63 Z3236 63),(R Z7843 u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5049 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1836 36),Z5871,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2550 49),(R (R Z7155 u104 104) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5208 u20 20) u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z2027 u104 104),(R Z6645 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),(R Z7411 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4733 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1260,(R (R Z5397 u86 86) u106 106),Z1260,Z1260⟩,⟨(R u36 Z2256 36),(R Z6894 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3087,(R (R Z7749 u98 98) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1492,Z5804,Z1492,Z1492⟩,⟨(R Z2397 u106 106),(R Z7034 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5071 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1912,Z6095,Z1912,Z1912⟩,⟨(R Z2645 u116 116),(R Z7190 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3581⟩,⟨⟨(R Z885 u20 20),(R (R Z5231 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2044,Z6729,Z2044,Z2044⟩,⟨(R Z2883 u24 24),(R Z7468 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24587 ok24587)
