import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s23694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155823800387) (lf 57349) (lf 57349)) (node (lf 19596607492) (lf 117659824472128) (lf 19596607492) (lf 19596607492)) (node (lf 1540295949585793046) (lf 127555295051826) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 1720445434587955310)) (node (node (lf 110511187370119) (lf 136347495596048) (lf 110511187370119) (lf 110511187370119)) (node (lf 1098981675319574676) (lf 102262098264122) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990851) (lf 1720402) (lf 1990851) (lf 1990851)) (lf 3309863)) (node (node (lf 14161436819) (lf 1116976278525575192) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 81372987424776) (lf 581699) (lf 581699)) (lf 16846250155) (lf 3342697)) (node (node (lf 12550627467) (lf 100059853537326) (lf 12550627467) (lf 12550627467)) (node (lf 8634004080183119200394) (lf 129751768203276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986896951) (lf 1008895937198424092))) (node (node (node (lf 1204363) (lf 981868287690473488) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 113261777944654) (lf 32438747488267) (lf 32438747488267)) (node (lf 1126020867820241098) (lf 120958896275516) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105569)) (node (node (lf 13624270987) (lf 83568521232408) (lf 13624270987) (lf 13624270987)) (node (lf 135252212596902) (lf 1008918473160097856) (lf 135252212596902) (lf 135252212596902)) (node (lf 15638241477) (lf 8560280157574954451026) (lf 15638241477) (lf 15638241477)) (lf 3178809)) (node (node (lf 702645114753925252) (lf 918833290499686428) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026932878649893058) (lf 108860778528776) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7584211047) (lf 3424633)) (node (node (lf 86322065875085) (lf 112155286831150) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713566560397) (lf 107762072190996) (lf 112713566560397) (lf 112713566560397)) (lf 13872528070710259515496) (lf 12080930880))) (node (node (node (lf 9463472261) (lf 136347495284752) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 918834384642506806) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101305051) (lf 115461874925636) (lf 15101305051) (lf 15101305051)) (lf 3293449)) (node (node (lf 10537246853) (lf 7527091320773662916632) (lf 10537246853) (lf 10537246853)) (node (lf 67623924949035) (lf 8265060189303468556360) (lf 67623924949035) (lf 67623924949035)) (lf 16040911015) (lf 3162439)) (node (node (lf 14429659287) (lf 1008892084880932892) (lf 14429659287) (lf 14429659287)) (node (lf 7896134315035445444742) (lf 8707908112678497615880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7852679219) (lf 10939293760)) (node (node (lf 221199) (lf 117653516222510) (lf 221199) (lf 221199)) (node (lf 131405532684431) (lf 6936741474914936373286) (lf 131405532684431) (lf 131405532684431)) (lf 2056411) (lf 900827140072210486))) (node (node (node (lf 13355786375) (lf 900822184887795728) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 963870383332311094) (lf 102816619585683) (lf 102816619585683)) (node (lf 140752589652128) (lf 111063962566726) (lf 140752589652128) (lf 140752589652128)) (lf 3473693)) (node (node (lf 10035172900632860393480) (lf 7527172385566955733016) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738222026781) (lf 113257214541902) (lf 35738222026781) (lf 35738222026781)) (lf 16712016101) (lf 3359067)) (node (node (lf 87971199107220) (lf 1116978477548601372) (lf 87971199107220) (lf 87971199107220)) (node (lf 127556839325832) (lf 7453367388276404027404) (lf 127556839325832) (lf 127556839325832)) (lf 66528306045013) (lf 89620398587928)) (node (node (lf 4362346521) (lf 1008906384169500726) (lf 4362346521) (lf 4362346521)) (node (lf 1089990970752647314) (lf 134151559610406) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17248919773) (lf 113260637044800)))) (node (node (node (node (lf 155655) (lf 119857707090010) (lf 155655) (lf 155655)) (node (lf 1324114368627269638) (lf 136351522422848) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 135254360342678) (lf 107764756545596) (lf 135254360342678) (lf 135254360342678)) (lf 2056439)) (node (node (lf 13490004101) (lf 810733705034432536) (lf 13490004101) (lf 13490004101)) (node (lf 3691405335) (lf 1116994970223247418) (lf 3691405335) (lf 3691405335)) (node (lf 7315726437) (lf 134154512400466) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 46731190542357) (lf 85766202310684) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 7305676339897124077576) (lf 1630403) (lf 1630403)) (lf 62129722712141) (lf 3342701)) (node (node (lf 1286173) (lf 1008906378532012078) (lf 1286173) (lf 1286173)) (node (lf 51132458688581) (lf 127552744914956) (lf 51132458688581) (lf 51132458688581)) (lf 16712130791) (lf 12080144430))) (node (node (node (lf 1597587) (lf 98966515712016) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 136351522422868) (lf 12550758539) (lf 12550758539)) (node (lf 1810525) (lf 8707854098070271393852) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 7453250302387237781643) (lf 837768496938434584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362526745) (lf 119852807913536) (lf 4362526745) (lf 4362526745)) (node (lf 1099008067021611204) (lf 134155988795496) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3391803)) (node (node (lf 810733705035423876) (lf 1008905283047260188) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1026932878448541828) (lf 1114120) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943823) (lf 3219847)) (node (node (lf 121506840682645) (lf 136347495432238) (lf 121506840682645) (lf 121506840682645)) (node (lf 121509793800333) (lf 111060607123476) (lf 121509793800333) (lf 121509793800333)) (lf 1153058410315284712) (lf 112162266964044))) (node (node (node (lf 13221601413) (lf 109963242962960) (lf 13221601413) (lf 13221601413)) (node (lf 1360147563759878158) (lf 100063074844726) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 15101305037) (lf 129755526299716) (lf 15101305037) (lf 15101305037)) (lf 3326221)) (node (node (lf 1171471) (lf 819738702581776408) (lf 1171471) (lf 1171471)) (node (lf 11585104750433446215706) (lf 1008916274136907848) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 9076870068535266164902) (lf 3391821)) (node (node (lf 14429642887) (lf 8043681221830785957916) (lf 14429642887) (lf 14429642887)) (node (lf 1646665) (lf 8707529812508821061644) (lf 1646665) (lf 1646665)) (lf 16577896691) (lf 10939121680)) (node (node (lf 1319063) (lf 1117010363385823278) (lf 1319063) (lf 1319063)) (node (lf 130855776862350) (lf 7453331373773036159014) (lf 130855776862350) (lf 130855776862350)) (lf 16846250203) (lf 107214866481210))) (node (node (node (lf 13355901063) (lf 109955995140112) (lf 13355901063) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 918836583665762362) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 876645) (lf 120959567364166) (lf 876645) (lf 876645)) (lf 3473695)) (node (node (lf 1224996691971784712) (lf 8043699234030272217112) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399665309) (lf 123152819290196) (lf 103916399665309) (lf 103916399665309)) (lf 1925227) (lf 3408225)) (node (node (lf 1269787) (lf 102266661453870) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 8560172032700990390284) (lf 58829979639883) (lf 58829979639883)) (lf 16712114419) (lf 1008895936929988632)) (node (node (lf 6510092321) (lf 900822192135667770) (lf 6510092321) (lf 6510092321)) (node (lf 64327135158341) (lf 7305793452179133595690) (lf 64327135158341) (lf 64327135158341)) (lf 16443613373) (lf 117660831105088)))) (node (node (node (node (lf 1138821) (lf 702645106632753168) (lf 1138821) (lf 1138821)) (node (lf 15503515783) (lf 109963243290696) (lf 15503515783) (lf 15503515783)) (node (lf 67626206978123) (lf 111063291478076) (lf 67626206978123) (lf 67626206978123)) (lf 2105473)) (node (node (lf 2885787659) (lf 7526974227183351070744) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 981894675969933376) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 1998964) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 86321931657363) (lf 85767544487964) (lf 86321931657363) (lf 86321931657363)) (node (lf 46734412161093) (lf 8707709954294892953608) (lf 46734412161093) (lf 46734412161093)) (lf 1639370194860933196) (lf 3457393)) (node (node (lf 51131384569877) (lf 900822184887795758) (lf 51131384569877) (lf 51131384569877)) (node (lf 51132458688525) (lf 8707908114877520871436) (lf 51132458688525) (lf 51132458688525)) (lf 16577880247) (lf 109964249595950))) (node (node (node (lf 1409359877) (lf 1116978477548142608) (lf 1409359877) (lf 1409359877)) (node (lf 1548459) (lf 1117015864970772576) (lf 1548459) (lf 1548459)) (node (lf 51133398294605) (lf 108864805060676) (lf 51133398294605) (lf 51133398294605)) (lf 3293443)) (node (node (lf 42333143932939) (lf 98966247735320) (lf 42333143932939) (lf 42333143932939)) (node (lf 171531867439128) (lf 1008926169741606976) (lf 171531867439128) (lf 171531867439128)) (lf 7047274535) (lf 3408193)) (node (node (lf 3691192343) (lf 7379517370382741323804) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821732469624815622) (lf 134149546344456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 70926084186217) (lf 3408255)) (node (node (lf 6936696433977169445004) (lf 109958679560238) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1062970472097464460) (lf 127553281785876) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140754200461544) (lf 123157383241824))) (node (node (node (lf 1006706695) (lf 123157382692880) (lf 1006706695) (lf 1006706695)) (node (lf 63225878470707) (lf 900819988549009462) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843297) (lf 120959433146436) (lf 1843297) (lf 1843297)) (lf 3457297)) (node (node (lf 5301739535) (lf 9150422813661565763608) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109995) (lf 1117002666804641864) (lf 138001260109995) (lf 138001260109995)) (lf 66528037642341) (lf 3539279)) (node (node (lf 1677910037) (lf 7896125283639350624284) (lf 1677910037) (lf 1677910037)) (node (lf 57729259970569) (lf 97865930522636) (lf 57729259970569) (lf 57729259970569)) (lf 16577880275) (lf 10939269136)) (node (node (lf 1237135) (lf 1117015860944044078) (lf 1237135) (lf 1237135)) (node (lf 63227757764691) (lf 107763280150566) (lf 63227757764691) (lf 63227757764691)) (lf 16846332125) (lf 981886984287633466))) (node (node (node (lf 13745036271623) (lf 136347495432208) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061901273685835922) (lf 1116994970222854202) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13060808272824844976194) (lf 115462277578826) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3195173)) (node (node (lf 5570207763) (lf 9150512885654113337368) (lf 5570207763) (lf 5570207763)) (node (lf 12685058205) (lf 1117012562409291866) (lf 12685058205) (lf 12685058205)) (lf 7181262891) (lf 3514795)) (node (node (lf 3959644179) (lf 113261777895470) (lf 3959644179) (lf 3959644179)) (node (lf 120410416455883) (lf 111060070252556) (lf 120410416455883) (lf 120410416455883)) (lf 16712114357) (lf 819744752848519196)) (node (node (lf 123156108116120) (lf 981886985428484154) (lf 123156108116120) (lf 123156108116120)) (node (lf 51132995510293) (lf 1392682) (lf 51132995510293) (lf 51132995510293)) (lf 1153058959936815292) (lf 123158389325888)))) (node (node (node (node (lf 1138823) (lf 83567178874896) (lf 1138823) (lf 1138823)) (node (lf 15637733513) (lf 981896881033134156) (lf 15637733513) (lf 15637733513)) (node (lf 121510733439179) (lf 127555966140476) (lf 121510733439179) (lf 121510733439179)) (lf 8657969249)) (node (node (lf 9597722763) (lf 837753097467314200) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 927853678659469376) (lf 100617327796375) (lf 100617327796375)) (node (lf 958565) (lf 129757942218856) (lf 958565) (lf 958565)) (lf 3522863)) (node (node (lf 99516339658901) (lf 819754098697355292) (lf 99516339658901) (lf 99516339658901)) (node (lf 125907840344261) (lf 107761266884616) (lf 125907840344261) (lf 125907840344261)) (lf 1941733) (lf 3277173)) (node (node (lf 85837127663781805736280084) (lf 1008908577555300398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59928551661581) (lf 103364025614356) (lf 59928551661581) (lf 59928551661581)) (lf 9150697582724241866934) (lf 136350381572142))) (node (node (node (lf 106501) (lf 4295344144) (lf 106501) (lf 106501)) (node (lf 1941693) (lf 7527109351664846848054) (lf 1941693) (lf 1941693)) (node (lf 53332555767837) (lf 111063828348996) (lf 53332555767837) (lf 53332555767837)) (lf 3383707)) (node (node (lf 9887797105876965343236) (lf 98966247964696) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33539064422427) (lf 136347495825472) (lf 33539064422427) (lf 33539064422427)) (lf 16577798375) (lf 3547567)) (node (node (lf 5838921751) (lf 7527109337371195686940) (lf 5838921751) (lf 5838921751)) (node (lf 127008023060679) (lf 127552476479496) (lf 127008023060679) (lf 127008023060679)) (lf 1657395039200723048) (lf 3539327)) (node (node (lf 8117414155484147122316) (lf 113255335444526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1504262753983479822) (lf 120956211920916) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 8255266875) (lf 136352529547384))) (node (node (node (lf 4765048839) (lf 900819985864507408) (lf 4765048839) (lf 4765048839)) (node (lf 100617462112403) (lf 9150512902146787754038) (lf 100617462112403) (lf 100617462112403)) (node (lf 1585337444088905760) (lf 8560280149878373056580) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3293461)) (node (node (lf 13892706443) (lf 83568521379864) (lf 13892706443) (lf 13892706443)) (node (lf 1126003273486450842) (lf 1117004865827668044) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 136904835915977) (lf 3408215)) (node (node (lf 84122774184073) (lf 9150503880653881835548) (lf 84122774184073) (lf 84122774184073)) (node (lf 127556839325892) (lf 103363488743436) (lf 127556839325892) (lf 127556839325892)) (lf 16309182643) (lf 119857706909712)) (node (node (lf 2214830097) (lf 900819993112412214) (lf 2214830097) (lf 2214830097)) (node (lf 133605361344659) (lf 129753513033766) (lf 133605361344659) (lf 133605361344659)) (lf 16846135485) (lf 109955995164736))) (node (node (node (lf 40133852274697) (lf 1117002666804314128) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859460757) (lf 918836584202731578) (lf 134702859460757) (lf 134702859460757)) (node (lf 1925351) (lf 134153975529546) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 12013707411) (lf 1116976278525345816) (lf 12013707411) (lf 12013707411)) (node (lf 8657575997) (lf 7305541231908302716936) (lf 8657575997) (lf 8657575997)) (lf 15906726059) (lf 3309923)) (node (node (lf 12550643867) (lf 123157382692910) (lf 12550643867) (lf 12550643867)) (node (lf 120410282221707) (lf 115458116829196) (lf 120410282221707) (lf 120410282221707)) (lf 2023543) (lf 918823944650850332)) (node (node (lf 2392068) (lf 109963242963008) (lf 2392068) (lf 2392068)) (node (lf 12544308438262509879316) (lf 8117414167024857743410) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153055660864929980) (lf 1008916280780783688))))) (node (node (node (node (node (lf 90117) (lf 1008918477656555596) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 119858847760448) (lf 1368103) (lf 1368103)) (node (lf 135804116164807) (lf 129754318340146) (lf 135804116164807) (lf 135804116164807)) (lf 2105595)) (node (node (lf 13490004103) (lf 1117015860944044048) (lf 13490004103) (lf 13490004103)) (node (lf 134153036538004) (lf 1116994970223018042) (lf 134153036538004) (lf 134153036538004)) (node (lf 1990819) (lf 120960372670546) (lf 1990819) (lf 1990819)) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 98966515859484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 8707529810309797806088) (lf 614467) (lf 614467)) (lf 15772246187) (lf 3178861)) (node (node (lf 14698111115) (lf 900819985864507438) (lf 14698111115) (lf 14698111115)) (node (lf 8634058123378647646346) (lf 134149814779916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986798647) (lf 89620667564060))) (node (node (node (lf 1335435) (lf 1008889885857349648) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 119858847760468) (lf 58827831894059) (lf 58827831894059)) (node (lf 1126020867820241050) (lf 127555966140476) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249018081)) (node (node (lf 11476885643) (lf 1008889885857529880) (lf 11476885643) (lf 11476885643)) (node (lf 135252212596886) (lf 112157702848576) (lf 135252212596886) (lf 135252212596886)) (node (lf 16443613413) (lf 9003056058540317540434) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 810733705035423890) (lf 98966516170780) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 918844288368394372) (lf 8707754990291166740488) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584211023) (lf 3449251)) (node (node (lf 121506572230805) (lf 5637668910) (lf 121506572230805) (lf 121506572230805)) (node (lf 130306960629963) (lf 8560172037099036901396) (lf 130306960629963) (lf 130306960629963)) (lf 136905775554793) (lf 12080144448))) (node (node (node (lf 10000343173) (lf 100067638165520) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 927841584031465526) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832853197) (lf 1605700) (lf 14832853197) (lf 14832853197)) (lf 3178765)) (node (node (lf 13758472325) (lf 7600878297068635340824) (lf 13758472325) (lf 13758472325)) (node (lf 67623924883483) (lf 918844282663174216) (lf 67623924883483) (lf 67623924883483)) (lf 16577781959) (lf 3293511)) (node (node (lf 12282159251) (lf 1116978477548437532) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 81373255860236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986896947) (lf 112161125400643)) (node (node (lf 188431) (lf 123151745450030) (lf 188431) (lf 188431)) (node (lf 130855776895174) (lf 6936777503711955402790) (lf 130855776895174) (lf 130855776895174)) (lf 2056379) (lf 918834390481076278))) (node (node (node (lf 11208351879) (lf 918836583665713168) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 9150593966940080570422) (lf 133603213631667) (lf 133603213631667)) (node (lf 140752589652128) (lf 115462009143366) (lf 140752589652128) (lf 140752589652128)) (lf 3490077)) (node (node (lf 10035172900632860393480) (lf 900803495874592792) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 173726931304476) (lf 1008926169741606996) (lf 173726931304476) (lf 173726931304476)) (lf 15638241481) (lf 3391835)) (node (node (lf 84122707067016) (lf 8265123215508996046876) (lf 84122707067016) (lf 84122707067016)) (node (lf 127556839309448) (lf 107761535320076) (lf 127556839309448) (lf 127556839309448)) (lf 1675405039932162148) (lf 89620398735384)) (node (node (lf 6509830169) (lf 100067638640694) (lf 6509830169) (lf 6509830169)) (node (lf 51132995625029) (lf 6936777505910978658346) (lf 51132995625029) (lf 51132995625029)) (lf 17248919741) (lf 10939433024)))) (node (node (node (node (lf 155659) (lf 123156241973344) (lf 155659) (lf 155659)) (node (lf 1324114369164140550) (lf 918844287226576968) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 135254360244374) (lf 8707746011679214305340) (lf 135254360244374) (lf 135254360244374)) (lf 2056431)) (node (node (lf 13490135177) (lf 6715317487938654404632) (lf 13490135177) (lf 13490135177)) (node (lf 3691307031) (lf 918844280247222336) (lf 3691307031) (lf 3691307031)) (node (lf 7852597349) (lf 1802332) (lf 7852597349) (lf 7852597349)) (lf 3260715)) (node (node (lf 10182728842672787832836) (lf 900805692213280796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663171) (lf 8560054936911655288840) (lf 1663171) (lf 1663171)) (lf 62129722662989) (lf 3285391)) (node (node (lf 33537051025421) (lf 100063074762798) (lf 33537051025421) (lf 33537051025421)) (node (lf 59928551710789) (lf 8560280119092047478796) (lf 59928551710789) (lf 59928551710789)) (lf 16712130775) (lf 102265520603182))) (node (node (node (lf 7158066364012550996100) (lf 85766202163216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 1008926175378800730) (lf 15772115115) (lf 15772115115)) (node (lf 53332555817045) (lf 8707908141265799938108) (lf 53332555817045) (lf 53332555817045)) (lf 3219847)) (node (node (lf 1155085) (lf 98966247571480) (lf 1155085) (lf 1155085)) (node (lf 8120705079) (lf 123151745450048) (lf 8120705079) (lf 8120705079)) (node (lf 1892455) (lf 8707908158857985982556) (lf 1892455) (lf 1892455)) (lf 3277117)) (node (node (lf 1237015) (lf 98966516400156) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 120955406614536) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 3416479)) (node (node (lf 121506840682637) (lf 918844280247222318) (lf 121506840682637) (lf 121506840682637)) (node (lf 130305886822541) (lf 115458653700116) (lf 130305886822541) (lf 130305886822541)) (lf 140754200477940) (lf 112162266251331))) (node (node (node (lf 13221666949) (lf 112162266251280) (lf 13221666949) (lf 13221666949)) (node (lf 1360147563759845390) (lf 7527172402059630149686) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 15101304989) (lf 134153572876356) (lf 15101304989) (lf 15101304989)) (lf 3375377)) (node (node (lf 1140973579) (lf 837753097870065688) (lf 1140973579) (lf 1140973579)) (node (lf 11585104749883086422042) (lf 1117002666804412488) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1908841) (lf 3359055)) (node (node (lf 14429905047) (lf 900805694897848348) (lf 14429905047) (lf 14429905047)) (node (lf 57729259987013) (lf 6936723446222775697420) (lf 57729259987013) (lf 57729259987013)) (lf 16846332147) (lf 12080930832)) (node (node (lf 1319055) (lf 1008926169741606958) (lf 1319055) (lf 1319055)) (node (lf 1071970524325265550) (lf 103365233573926) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846250171) (lf 918836589504331834))) (node (node (node (lf 13356032135) (lf 112155286831120) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 102260219052090) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 876647) (lf 127556637229126) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 1224996691971768328) (lf 8265060162915189489688) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12685107381) (lf 1117015860944044116) (lf 12685107381) (lf 12685107381)) (lf 8255283307) (lf 3440993)) (node (node (lf 1946378259) (lf 12080119854) (lf 1946378259) (lf 1946378259)) (node (lf 50033081278475) (lf 8707745985290935238668) (lf 50033081278475) (lf 50033081278475)) (lf 136905641320629) (lf 89620399128600)) (node (node (lf 10805813401) (lf 918836590645182522) (lf 10805813401) (lf 10805813401)) (node (lf 46734814781461) (lf 8560172049193664806954) (lf 46734814781461) (lf 46734814781461)) (lf 16443482301) (lf 119857706909760)))) (node (node (node (node (lf 1204357) (lf 98966247243792) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 927853685504589900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133398212635) (lf 8707773033276978577468) (lf 51133398212635) (lf 51133398212635)) (lf 8658034801)) (node (node (lf 5033271307) (lf 9150287705672744402968) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 1008916274136809536) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 127558113624156) (lf 7315693637) (lf 7315693637)) (lf 3440943)) (node (node (lf 99516071190675) (lf 1008892084880785436) (lf 99516071190675) (lf 99516071190675)) (node (lf 97926681079912863791333380) (lf 7305793433487435923464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726093) (lf 3482023)) (node (node (lf 51131384569869) (lf 918836583665713198) (lf 51131384569869) (lf 51131384569869)) (node (lf 59928551710733) (lf 91269397528596) (lf 59928551710733) (lf 59928551710733)) (lf 16577781975) (lf 112161125400622))) (node (node (node (lf 73733) (lf 12079972368) (lf 73733) (lf 73733)) (node (lf 1400973) (lf 136351522422896) (lf 1400973) (lf 1400973)) (node (lf 51133398294557) (lf 8117459212916736180292) (lf 51133398294557) (lf 51133398294557)) (lf 3318163)) (node (node (lf 15944059559941) (lf 963869286505037848) (lf 15944059559941) (lf 15944059559941)) (node (lf 1531963) (lf 1117012562409111616) (lf 1531963) (lf 1531963)) (lf 7986798631) (lf 3473729)) (node (node (lf 5838675991) (lf 7527091322972686172188) (lf 5838675991) (lf 5838675991)) (node (lf 118211393167559) (lf 8117513223126915891208) (lf 118211393167559) (lf 118211393167559)) (lf 13577380161132323242088) (lf 3441023)) (node (node (lf 8117288054694580748428) (lf 1117002666804314158) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8707854107422429315212) (lf 129752305074196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056315) (lf 12080930928))) (node (node (node (lf 2617319431) (lf 12080513040) (lf 2617319431) (lf 2617319431)) (node (lf 1378164161762451474) (lf 9150485880549023481910) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 193522637217884) (lf 127556503011396) (lf 193522637217884) (lf 193522637217884)) (lf 3490065)) (node (node (lf 3154239499) (lf 900803493190172696) (lf 3154239499) (lf 3154239499)) (node (lf 138001260109979) (lf 981896874993287244) (lf 138001260109979) (lf 138001260109979)) (lf 66528037642313) (lf 3162451)) (node (node (lf 1677910025) (lf 8043699236229295472668) (lf 1677910025) (lf 1677910025)) (node (lf 128106595147973) (lf 7231970430594467725324) (lf 128106595147973) (lf 128106595147973)) (lf 16577880243) (lf 13086752784)) (node (node (lf 87971266216078) (lf 136347495825454) (lf 87971266216078) (lf 87971266216078)) (node (lf 63227757748243) (lf 107763280150566) (lf 63227757748243) (lf 63227757748243)) (lf 16846332093) (lf 1008908582051905594))) (node (node (node (lf 40133315338247) (lf 918844280247222288) (lf 40133315338247) (lf 40133315338247)) (node (lf 103915996995733) (lf 7527172404258653405242) (lf 103915996995733) (lf 103915996995733)) (node (lf 1892581) (lf 1654858) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 5570453523) (lf 981868287690965016) (lf 5570453523) (lf 5570453523)) (node (lf 1548469) (lf 1117015860944175200) (lf 1548469) (lf 1548469)) (lf 16040960235) (lf 3539297)) (node (node (lf 6107389979) (lf 12080283694) (lf 6107389979) (lf 6107389979)) (node (lf 129206509478091) (lf 111060070252556) (lf 129206509478091) (lf 129206509478091)) (lf 136905641205941) (lf 837759151358033948)) (node (node (lf 1368227) (lf 1008908583192756282) (lf 1368227) (lf 1368227)) (node (lf 64327672045589) (lf 134151828045866) (lf 64327672045589) (lf 64327672045589)) (lf 1153058959936684220) (lf 10939662400)))) (node (node (node (node (lf 1204359) (lf 918817891967762448) (lf 1204359) (lf 1204359)) (node (lf 1908873) (lf 1008918478797406284) (lf 1908873) (lf 1908873)) (node (lf 121510733439131) (lf 129754989428796) (lf 121510733439131) (lf 121510733439131)) (lf 8657969217)) (node (node (lf 10403029131) (lf 83567179055128) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418983) (lf 112155823800384) (lf 135801968418983) (lf 135801968418983)) (node (lf 827461) (lf 134155988795496) (lf 827461) (lf 827461)) (lf 3162419)) (node (node (lf 99516071190661) (lf 837768497206870044) (lf 99516071190661) (lf 99516071190661)) (node (lf 112713432342661) (lf 8117450172732132589576) (lf 112713432342661) (lf 112713432342661)) (lf 1941709) (lf 3309941)) (node (node (lf 85837127663781805736280076) (lf 102262098051118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59929625468941) (lf 103364025614356) (lf 59929625468941) (lf 59929625468941)) (lf 2039929) (lf 136347495456814))) (node (node (node (lf 4630618117) (lf 109955994992656) (lf 4630618117) (lf 4630618117)) (node (lf 1941645) (lf 837769591886659638) (lf 1941645) (lf 1941645)) (node (lf 53332555702301) (lf 111063828348996) (lf 53332555702301) (lf 53332555702301)) (lf 3178761)) (node (node (lf 9887797112474035109892) (lf 1116991673835913240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 67624059232299) (lf 7600977402648716738632) (lf 67624059232299) (lf 67624059232299)) (lf 15638257863) (lf 3195205)) (node (node (lf 10268893331) (lf 900805692213428252) (lf 10268893331) (lf 10268893331)) (node (lf 118211393151111) (lf 129751499767816) (lf 118211393151111) (lf 118211393151111)) (lf 1657395039200706664) (lf 10939293712)) (node (node (lf 8117414157133615890572) (lf 963883575726948398) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1504262753983447054) (lf 127553281785876) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 8255135803) (lf 837769597188259894))) (node (node (node (lf 9597689991) (lf 100061195714576) (lf 9597689991) (lf 9597689991)) (node (lf 133602945179827) (lf 1008906378532257846) (lf 133602945179827) (lf 133602945179827)) (node (lf 193522637217824) (lf 8707854102468317904964) (lf 193522637217824) (lf 193522637217824)) (lf 3424537)) (node (node (lf 13892706439) (lf 1008889885857677336) (lf 13892706439) (lf 13892706439)) (node (lf 1126003273486385306) (lf 8265123241897275113548) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16712016103) (lf 3424599)) (node (node (lf 88520954912905) (lf 981870486714220572) (lf 88520954912905) (lf 88520954912905)) (node (lf 110514207752328) (lf 8117414146134136815628) (lf 110514207752328) (lf 110514207752328)) (lf 9224480056519836713138) (lf 123156241842192)) (node (node (lf 4362346525) (lf 918834391621926966) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970954113218) (lf 134151559610406) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 17248985325) (lf 112161125400640))) (node (node (node (lf 9740205138888510980100) (lf 112155823800336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103366241173652) (lf 8265060181606887161914) (lf 103366241173652) (lf 103366241173652)) (node (lf 1990887) (lf 115462277578826) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 14161191059) (lf 9150566928849641881624) (lf 14161191059) (lf 14161191059)) (node (lf 1441222253865304096) (lf 76974940848136) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 16040943819) (lf 3342691)) (node (node (lf 14698127515) (lf 12080513070) (lf 14698127515) (lf 14698127515)) (node (lf 129207314800843) (lf 1146892) (lf 129207314800843) (lf 129207314800843)) (lf 8121147507) (lf 918820090991370268)) (node (node (lf 2392164) (lf 112162266251328) (lf 2392164) (lf 2392164)) (node (lf 12544308438262509764628) (lf 8707709977384637136946) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1056879) (lf 109964249923656))))) (node (node (node (node (node (lf 155653) (lf 112161125695564) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 123157382692928) (lf 56628540203047) (lf 56628540203047)) (node (lf 135254360342726) (lf 7453367414664683094076) (lf 135254360342726) (lf 135254360342726)) (lf 2105591)) (node (node (lf 10268778629) (lf 136347495825424) (lf 10268778629) (lf 10268778629)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 127557442535506) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 1220629) (lf 819740897712652316) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 9002677715489687502856) (lf 680003) (lf 680003)) (lf 9224444023324234301610) (lf 3195245)) (node (node (lf 14698373275) (lf 927841584031383598) (lf 14698373275) (lf 14698373275)) (node (lf 8634058124478159274122) (lf 8117513225325939146764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986667575) (lf 1116982328255512604))) (node (node (node (lf 1597579) (lf 1116976278524854288) (lf 1597579) (lf 1597579)) (node (lf 1342130966160039946) (lf 123157382692948) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1126020867820175514) (lf 129754989428796) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3162371)) (node (node (lf 13624369291) (lf 1116976278525034520) (lf 13624369291) (lf 13624369291)) (node (lf 135252212498582) (lf 1117004865827602496) (lf 135252212498582) (lf 135252212498582)) (node (lf 15906676933) (lf 127558113624156) (lf 15906676933) (lf 15906676933)) (lf 3326265)) (node (node (lf 810731505810817156) (lf 963869286773473308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8412634141899923931268) (lf 111059801817096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584210991) (lf 3473785)) (node (node (lf 121506572230797) (lf 123151745286190) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793849485) (lf 108861583835156) (lf 121509793849485) (lf 121509793849485)) (lf 141303956283625) (lf 13087703104))) (node (node (node (lf 13221568645) (lf 102266661453840) (lf 13221568645) (lf 13221568645)) (node (lf 1360112928808026126) (lf 100061195796534) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 121510733389981) (lf 120959433146436) (lf 121510733389981) (lf 121510733389981)) (lf 3244301)) (node (node (lf 13758603405) (lf 819738700702728216) (lf 13758603405) (lf 13758603405)) (node (lf 11584825526706189451290) (lf 9150503904843137646664) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16577781927) (lf 3162443)) (node (node (lf 14429642899) (lf 7527172387765978988572) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 81373255860236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8255332435) (lf 89620398407696)) (node (node (lf 1288047087359016974) (lf 7516880942) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 113813011087502) (lf 97867675353126) (lf 113813011087502) (lf 113813011087502)) (lf 16846315739) (lf 100066497790006))) (node (node (node (lf 13355835527) (lf 1008908577555300368) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 1116992771199991862) (lf 133602945163411) (lf 133602945163411)) (node (lf 17181712544) (lf 1622086) (lf 17181712544) (lf 17181712544)) (lf 3522845)) (node (node (lf 1224988445433233416) (lf 9150485864056349065240) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 173727132655644) (lf 119854284357716) (lf 173727132655644) (lf 173727132655644)) (lf 16712016073) (lf 3318163)) (node (node (lf 87971199107208) (lf 9150593952646429409308) (lf 87971199107208) (lf 87971199107208)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 13724918087124272316500) (lf 918823944382414872)) (node (node (lf 4362346513) (lf 1116992775226589238) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045651) (lf 103365502009386) (lf 64327672045651) (lf 64327672045651)) (lf 17248788669) (lf 13086916672)))) (node (node (node (node (lf 9518817189505810874372) (lf 1117015863829921888) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12282290311) (lf 109963243061320) (lf 12282290311) (lf 12282290311)) (node (lf 1108003719927611542) (lf 108864268189756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023663)) (node (node (lf 900803497552822404) (lf 702645109048705048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7986405415) (lf 109956800512064) (lf 7986405415) (lf 7986405415)) (node (lf 7047258181) (lf 1900648) (lf 7047258181) (lf 7047258181)) (lf 3309867)) (node (node (lf 10182981044251920580612) (lf 918820090991198236) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1728707) (lf 103363220307976) (lf 1728707) (lf 1728707)) (lf 1639371844329750628) (lf 3375473)) (node (node (lf 33537050976269) (lf 1116992771199516718) (lf 33537050976269) (lf 33537050976269)) (node (lf 42336231399437) (lf 8707854071681992327180) (lf 42336231399437) (lf 42336231399437)) (lf 16712130743) (lf 10939269166))) (node (node (node (lf 1089541) (lf 918820090991050768) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1117012566435889242) (lf 15771984011) (lf 15771984011)) (node (lf 53332555817037) (lf 108864805060676) (lf 53332555817037) (lf 53332555817037)) (lf 3227907)) (node (node (lf 15944059559947) (lf 900818891721736216) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120623129) (lf 7516880960) (lf 8120623129) (lf 8120623129)) (node (lf 7986815079) (lf 9003056064037875679324) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 1677910035) (lf 1116991674104348700) (lf 1677910035) (lf 1677910035)) (node (lf 47834058006599) (lf 127552476479496) (lf 47834058006599) (lf 47834058006599)) (lf 131407344877774) (lf 3359103)) (node (node (lf 121506572181645) (lf 109956800512046) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062970472097464516) (lf 1212436) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136905708437736) (lf 12080283715))) (node (node (node (lf 882786900221427845) (lf 12080283664) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1466419) (lf 900819986669961270) (lf 1466419) (lf 1466419)) (node (lf 14832738461) (lf 115461874925636) (lf 14832738461) (lf 14832738461)) (lf 3408145)) (node (node (lf 1140973575) (lf 7527109335172172431384) (lf 1140973575) (lf 1140973575)) (node (lf 103916399648923) (lf 1008916275210747976) (lf 103916399648923) (lf 103916399648923)) (lf 66528037642343) (lf 3457359)) (node (node (lf 7896026202252887867526) (lf 9150485866255372320796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 40136939708425) (lf 91268860657676) (lf 40136939708425) (lf 40136939708425)) (lf 16443662547) (lf 100066497314832)) (node (node (lf 1269911) (lf 1117012562409111598) (lf 1269911) (lf 1269911)) (node (lf 1728595) (lf 8707709970787567370278) (lf 1728595) (lf 1728595)) (lf 16846119099) (lf 927843788759089210))) (node (node (node (lf 7305658333200028598407) (lf 5637668880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1008908577555349562) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942183) (lf 9003002008747719229510) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 1204243) (lf 918817894384107544) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 136347495825492) (lf 1548475) (lf 1548475)) (lf 7315742795) (lf 3473761)) (node (node (lf 3959660571) (lf 109963242962990) (lf 3959660571) (lf 3959660571)) (node (lf 99740291179273090748661770) (lf 108861046964236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16443662517) (lf 89620667023388)) (node (node (lf 15100813469) (lf 102266661666874) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158293) (lf 8560181056392919564330) (lf 64327135158293) (lf 64327135158293)) (lf 15906611389) (lf 119859854393408)))) (node (node (node (node (lf 1335429) (lf 819738698689216528) (lf 1335429) (lf 1335429)) (node (lf 1368201) (lf 112162266316876) (lf 1368201) (lf 1368201)) (node (lf 12765696388745191374874) (lf 1540156) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658034785)) (node (node (lf 2885902347) (lf 98966247424024) (lf 2885902347) (lf 2885902347)) (node (lf 65424633258007) (lf 109958679560256) (lf 65424633258007) (lf 65424633258007)) (node (lf 893029) (lf 129757136912476) (lf 893029) (lf 893029)) (lf 3457327)) (node (node (lf 99516339626131) (lf 85769423536156) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681115941660810297348) (lf 107761266884616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941739) (lf 3506545)) (node (node (lf 85835946946058649289785356) (lf 927843783054671918) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 59929625468997) (lf 93468420816916) (lf 59929625468997) (lf 59929625468997)) (lf 16577781943) (lf 10939433006))) (node (node (node (lf 4630585349) (lf 100059182383120) (lf 4630585349) (lf 4630585349)) (node (lf 1941675) (lf 837769590544482358) (lf 1941675) (lf 1941675)) (node (lf 51133398229021) (lf 8707755023276515573828) (lf 51133398229021) (lf 51133398229021)) (lf 3350935)) (node (node (lf 42332338626565) (lf 981883685014552600) (lf 42332338626565) (lf 42332338626565)) (node (lf 33539064487979) (lf 123152819290176) (lf 33539064487979) (lf 33539064487979)) (lf 6912794663) (lf 3506497)) (node (node (lf 3691175955) (lf 819740899725983772) (lf 3691175955) (lf 3691175955)) (node (lf 127007486189767) (lf 9002956938666584981512) (lf 127007486189767) (lf 127007486189767)) (lf 1657386792662171752) (lf 3473791)) (node (node (lf 8117414157133615939732) (lf 1008918473160097838) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1062970472097415308) (lf 134150351650836) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8255332443) (lf 136351522775160))) (node (node (node (lf 4764803079) (lf 136351522422800) (lf 4764803079) (lf 4764803079)) (node (lf 1378164162030886930) (lf 918834385179476022) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 193520556802080) (lf 129755526299716) (lf 193520556802080) (lf 193520556802080)) (lf 3522833)) (node (node (lf 3154239495) (lf 918817891968090136) (lf 3154239495) (lf 3154239495)) (node (lf 846779546229620890) (lf 1008918473160163404) (lf 846779546229620890) (lf 846779546229620890)) (lf 13282160193960349040712) (lf 3391829)) (node (node (lf 1677893641) (lf 8265060165114212745244) (lf 1677893641) (lf 1677893641)) (node (lf 110514274869385) (lf 7453331359479384997900) (lf 110514274869385) (lf 110514274869385)) (lf 16846315731) (lf 112161125400592)) (node (node (lf 1318945) (lf 837769598329110582) (lf 1318945) (lf 1318945)) (node (lf 102158438020456222141603906) (lf 108862791794726) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846266589) (lf 102265521045562))) (node (node (node (lf 40133852209159) (lf 109956800512016) (lf 40133852209159) (lf 40133852209159)) (node (lf 134702859460787) (lf 900822187572265018) (lf 134702859460787) (lf 134702859460787)) (node (lf 1925349) (lf 120959835799626) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 10134659219) (lf 1008889885857841176) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 5460866824533992112136) (lf 12685058205) (lf 12685058205)) (lf 16846266603) (lf 3162467)) (node (node (lf 10537361555) (lf 117659824472110) (lf 10537361555) (lf 10537361555)) (node (lf 113813212455051) (lf 8117477196528920117260) (lf 113813212455051) (lf 113813212455051)) (lf 16443547829) (lf 89620667170844)) (node (node (lf 1400995) (lf 102266661896250) (lf 1400995) (lf 1400995)) (node (lf 64327135043605) (lf 120957688315946) (lf 64327135043605) (lf 64327135043605)) (lf 1153058959399813308) (lf 13087146048)))) (node (node (node (node (lf 1335431) (lf 83568521052176) (lf 1335431) (lf 1335431)) (node (lf 15570616456) (lf 112162266546252) (lf 15570616456) (lf 15570616456)) (node (lf 138003542139083) (lf 134153036005436) (lf 138003542139083) (lf 138003542139083)) (lf 8657838145)) (node (node (lf 13624254603) (lf 900803493190025240) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418967) (lf 963882476215304256) (lf 135801968418967) (lf 135801968418967)) (node (lf 15906709733) (lf 134156257230956) (lf 15906709733) (lf 15906709733)) (lf 3195187)) (node (node (lf 99516339626117) (lf 98966516006940) (lf 99516339626117) (lf 99516339626117)) (node (lf 125907571875973) (lf 8707745983091911983112) (lf 125907571875973) (lf 125907571875973)) (lf 1957999) (lf 3342709)) (node (node (lf 85837127663780156267462668) (lf 1116994970222805038) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12249124504285601103884) (lf 8707709960891962720276) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 8121147497) (lf 100067639058486))) (node (node (node (lf 172037) (lf 5637521424) (lf 172037) (lf 172037)) (node (lf 129754989936780) (lf 9150422830154240180278) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995575837) (lf 8117477227315245695044) (lf 51132995575837) (lf 51132995575837)) (lf 3211529)) (node (node (lf 10537246859) (lf 6863008534118911098904) (lf 10537246859) (lf 10537246859)) (node (lf 67624059232283) (lf 918844280784126024) (lf 67624059232283) (lf 67624059232283)) (lf 15638257831) (lf 3293509)) (node (node (lf 10268893319) (lf 918820090991345692) (lf 10268893319) (lf 10268893319)) (node (lf 127007486173319) (lf 134149546344456) (lf 127007486173319) (lf 127007486173319)) (lf 1990771) (lf 89620667195420)) (node (node (lf 270363) (lf 981897974504865838) (lf 270363) (lf 270363)) (node (lf 131405532717255) (lf 129752305074196) (lf 131405532717255) (lf 131405532717255)) (lf 2056435) (lf 100066497396790))) (node (node (node (lf 10134560903) (lf 1116992771199516688) (lf 10134560903) (lf 10134560903)) (node (lf 102816485367955) (lf 100063075008566) (lf 102816485367955) (lf 102816485367955)) (node (lf 17181712604) (lf 8707908145663846449220) (lf 17181712604) (lf 17181712604)) (lf 3375389)) (node (node (lf 113259295359110) (lf 83570400428056) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126002723126591642) (lf 9150593979034708475980) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638257865) (lf 3473751)) (node (node (lf 720660063086346376) (lf 1008892084881096732) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1044945627757707400) (lf 8707709956493916209164) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007157) (lf 10939662352)) (node (node (lf 6509830173) (lf 100067638411318) (lf 6509830173) (lf 6509830173)) (node (lf 981902380672499858) (lf 120957419880486) (lf 981902380672499858) (lf 981902380672499858)) (lf 17248985309) (lf 112155286855744))) (node (node (node (lf 9740205143286557491204) (lf 1117004865827602448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134153036538034) (lf 918836586081779770) (lf 134153036538034) (lf 134153036538034)) (node (lf 1892547) (lf 120959835799626) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 12013723795) (lf 1008889886931681304) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 8559919828922833928200) (lf 1597507) (lf 1597507)) (lf 16040943787) (lf 3211625)) (node (node (lf 12550627475) (lf 136351522422830) (lf 12550627475) (lf 12550627475)) (node (lf 129206509461643) (lf 120955675049996) (lf 129206509461643) (lf 129206509461643)) (lf 8121147479) (lf 927831143905607708)) (node (node (lf 19596607492) (lf 113261777895488) (lf 19596607492) (lf 19596607492)) (node (lf 1761367) (lf 107764085456946) (lf 1761367) (lf 1761367)) (lf 1007727) (lf 1117002671837872200))))) (node (node (node (node (node (lf 90119) (lf 10939662420) (lf 90119) (lf 90119)) (node (lf 1324087980348203014) (lf 12080513088) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 118211594469526) (lf 107764756545596) (lf 118211594469526) (lf 118211594469526)) (lf 2105583)) (node (node (lf 110511187370117) (lf 702645107840745496) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691405351) (lf 9150593969139103825978) (lf 3691405351) (lf 3691405351)) (node (lf 1876069) (lf 129756465823826) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 46731190509587) (lf 837755296490569756) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 7231889363602151653384) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 3244397)) (node (node (lf 8043618171440365453450) (lf 100061195714606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1679437) (lf 120955675049996) (lf 1679437) (lf 1679437)) (lf 16712130803) (lf 12080930862))) (node (node (node (lf 1335443) (lf 85764994203664) (lf 1335443) (lf 1335443)) (node (lf 1342130966965346314) (lf 12080513108) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1126020317460381850) (lf 134153036005436) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3187075)) (node (node (lf 13624500363) (lf 819754098428919832) (lf 13624500363) (lf 13624500363)) (node (lf 1107986125593821334) (lf 1117005965339246656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443547845) (lf 129757942218856) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 981883685282988060) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026930679425286276) (lf 115457848393736) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449731119) (lf 3187075)) (node (node (lf 88521223348365) (lf 7516717102) (lf 88521223348365) (lf 88521223348365)) (node (lf 130306960629957) (lf 108861583835156) (lf 130306960629957) (lf 130306960629957)) (lf 1153058410315284712) (lf 109964250480712))) (node (node (node (lf 10000375941) (lf 12080119824) (lf 10000375941) (lf 10000375941)) (node (lf 1360147563759878182) (lf 1008906378532094006) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14832853149) (lf 127556503011396) (lf 14832853149) (lf 14832853149)) (lf 3293453)) (node (node (lf 918820095354028164) (lf 8264961083723387158552) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11585104750433446281242) (lf 981894675970031688) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15503777959) (lf 3342667)) (node (node (lf 12282159239) (lf 900805693018800156) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 8117234002149041668108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7718199347) (lf 89620666875920)) (node (node (lf 1319067) (lf 136347495596078) (lf 1319067) (lf 1319067)) (node (lf 130855776895118) (lf 7231970444888118886438) (lf 130855776895118) (lf 130855776895118)) (lf 16846315707) (lf 102265520652346))) (node (node (node (lf 11208417415) (lf 1116994970222805008) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 900822184887844922) (lf 133603213598867) (lf 133603213598867)) (node (lf 843877) (lf 134153707094086) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 1224996691971784716) (lf 918817892505059352) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685107381) (lf 1117012562409111636) (lf 12685107381) (lf 12685107381)) (lf 1117020816129425608) (lf 3375457)) (node (node (lf 87971199090824) (lf 100067638165550) (lf 87971199090824) (lf 87971199090824)) (node (lf 50033081294923) (lf 8117450174931155845132) (lf 50033081294923) (lf 50033081294923)) (lf 1675403390463279188) (lf 918817891968114712)) (node (node (lf 6509830161) (lf 102266661503034) (lf 6509830161) (lf 6509830161)) (node (lf 51132995624981) (lf 8707709972986590625834) (lf 51132995624981) (lf 51132995624981)) (lf 16443613405) (lf 117658683621440)))) (node (node (node (node (lf 1106053) (lf 136350381572208) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 1008916279774150728) (lf 15503646887) (lf 15503646887)) (node (lf 1794139) (lf 111063291478076) (lf 1794139) (lf 1794139)) (lf 140754267586798)) (node (node (lf 1138699) (lf 7379400274593406222360) (lf 1138699) (lf 1138699)) (node (lf 7986405399) (lf 963880277192015936) (lf 7986405399) (lf 7986405399)) (node (lf 860261) (lf 1933420) (lf 860261) (lf 860261)) (lf 3359023)) (node (node (lf 10182981046450943836164) (lf 927827290380156956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613893) (lf 103363220307976) (lf 1613893) (lf 1613893)) (lf 13429734148749317144652) (lf 3441009)) (node (node (lf 51129237020685) (lf 102258876825646) (lf 51129237020685) (lf 51129237020685)) (node (lf 59929625469003) (lf 9003001976861882023948) (lf 59929625469003) (lf 59929625469003)) (lf 16577880279) (lf 13086752814))) (node (node (node (lf 872488965) (lf 1008892084880637968) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 123157382824032) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332555816989) (lf 7748524331441874059332) (lf 53332555816989) (lf 53332555816989)) (lf 3285391)) (node (node (lf 42332338626571) (lf 918833290231250968) (lf 42332338626571) (lf 42332338626571)) (node (lf 8120705049) (lf 136347495596096) (lf 8120705049) (lf 8120705049)) (node (lf 7047274567) (lf 9003074085033454960744) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 1677910023) (lf 819740898383806492) (lf 1677910023) (lf 1677910023)) (node (lf 98531217785703672605851654) (lf 129751499767816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856946281) (lf 3383707)) (node (node (lf 121508719730837) (lf 1008916274136809518) (lf 121508719730837) (lf 121508719730837)) (node (lf 1062962225558880396) (lf 120956211920916) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140754200477928) (lf 119858848358490))) (node (node (node (lf 1105927) (lf 119858847760400) (lf 1105927) (lf 1105927)) (node (lf 32439284424723) (lf 8265042165009354391606) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008927827197264028) (lf 8560235113882099269700) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3440913)) (node (node (lf 3154255887) (lf 837753099212242968) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 9150593976835685220424) (lf 102816351084699) (lf 102816351084699)) (lf 62129454243913) (lf 3490127)) (node (node (lf 1253401) (lf 918820091528314908) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 6936777489418304241676) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515) (lf 102265520603152)) (node (node (lf 1269903) (lf 123152819290158) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 7305793449980110340134) (lf 50033618231379) (lf 50033618231379)) (lf 16846332141) (lf 102265520816186))) (node (node (node (lf 1122313) (lf 123151745286160) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 102262098100282) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 942187) (lf 8707908146763358076998) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 3422724115) (lf 9150503878454858579992) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 1117010363386036310) (lf 12685107357) (lf 12685107357)) (lf 7315742763) (lf 3490145)) (node (node (lf 6107144219) (lf 112162266251310) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233316286277107722) (lf 8560181039900245147660) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712114405) (lf 98966986522652)) (node (node (lf 15100813465) (lf 963872586918969402) (lf 15100813465) (lf 15100813465)) (node (lf 64327672045637) (lf 115460130095146) (lf 64327672045637) (lf 64327672045637)) (lf 1153058959936815324) (lf 123156241842240)))) (node (node (node (node (lf 1597573) (lf 837753097467133968) (lf 1597573) (lf 1597573)) (node (lf 1908903) (lf 963882482523619404) (lf 1908903) (lf 1908903)) (node (lf 12765696388745191309338) (lf 120958896275516) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8658034753)) (node (node (lf 5033517067) (lf 819738698689396760) (lf 5033517067) (lf 5033517067)) (node (lf 65424633159703) (lf 1117002666804314176) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852564549) (lf 134155183489116) (lf 7852564549) (lf 7852564549)) (lf 3506479)) (node (node (lf 86321931657349) (lf 1116978477548290076) (lf 86321931657349) (lf 86321931657349)) (node (lf 97926681115943859833552900) (lf 7748515291257270468616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676941) (lf 3539313)) (node (node (lf 85837127537679366701088780) (lf 102260219002926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458639373) (lf 97866467393556) (lf 51132458639373) (lf 51132458639373)) (lf 16577650871) (lf 10939662382))) (node (node (node (lf 1409392645) (lf 102258474074128) (lf 1409392645) (lf 1409392645)) (node (lf 1548429) (lf 7379535399074901999670) (lf 1548429) (lf 1548429)) (node (lf 53332555767885) (lf 9002902928456405270596) (lf 53332555767885) (lf 53332555767885)) (lf 3482023)) (node (node (lf 42333143965709) (lf 1008905282778824728) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232307) (lf 1117015860944044096) (lf 67624059232307) (lf 67624059232307)) (lf 16040927463) (lf 3522881)) (node (node (lf 5838659603) (lf 9150404801462079504412) (lf 5838659603) (lf 5838659603)) (node (lf 113812943986823) (lf 120955406614536) (lf 113812943986823) (lf 113812943986823)) (lf 1657395039200723052) (lf 3506559)) (node (node (lf 8117414157133615939724) (lf 1117004865827602478) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 115458653700116) (lf 1695823) (lf 1695823)) (lf 8255332411) (lf 136351522422851))) (node (node (node (lf 2617434119) (lf 100059853537296) (lf 2617434119) (lf 2617434119)) (node (lf 102816619602099) (lf 9150503894947532996662) (lf 102816619602099) (lf 102816619602099)) (node (lf 1585337444088905760) (lf 134153572876356) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3277077)) (node (node (lf 5301985295) (lf 927825091357048856) (lf 5301985295) (lf 5301985295)) (node (lf 1126003273486450858) (lf 112157702914124) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 13282196222757368004680) (lf 3424597)) (node (node (lf 10330320810210796666888) (lf 918820093407363100) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 128106595131529) (lf 103363488743436) (lf 128106595131529) (lf 128106595131529)) (lf 16846315699) (lf 10939432976)) (node (node (lf 2214830105) (lf 100067638247478) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020455122562727954) (lf 1359910) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846266557) (lf 1116994973108994106))) (node (node (node (lf 13745036271621) (lf 109958679560208) (lf 13745036271621) (lf 13745036271621)) (node (lf 134702322573461) (lf 9150485882748046737466) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 129755928952906) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 10403094675) (lf 83570400591896) (lf 10403094675) (lf 10403094675)) (node (lf 1548445) (lf 7231754255613330292744) (lf 1548445) (lf 1548445)) (lf 15906726091) (lf 3228003)) (node (node (lf 10537361547) (lf 119858847760430) (lf 10537361547) (lf 10537361547)) (node (lf 129207314784459) (lf 8707773006888699510796) (lf 129207314784459) (lf 129207314784459)) (lf 1117027414004498612) (lf 107212853215260)) (node (node (lf 1466531) (lf 1116994974249844794) (lf 1466531) (lf 1466531)) (node (lf 12544200348022960848916) (lf 103366038880306) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1126034063100707004) (lf 136350381572160)))) (node (node (node (node (lf 1597575) (lf 963853888912556048) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1117004869854494796) (lf 1400875) (lf 1400875)) (node (lf 121510733373595) (lf 115461338054716) (lf 121510733373595) (lf 121510733373595)) (lf 2105593)) (node (node (lf 11476787339) (lf 918817891967942680) (lf 11476787339) (lf 11476787339)) (node (lf 100617260679318) (lf 981896874993221696) (lf 100617260679318) (lf 100617260679318)) (node (lf 16443580645) (lf 134154512400466) (lf 16443580645) (lf 16443580645)) (lf 3227955)) (node (node (lf 6641530511650192507012) (lf 900818891990171676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 125907840311429) (lf 9002893888271801679880) (lf 125907840311429) (lf 125907840311429)) (lf 7584211051) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 109955995140142) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121509793849541) (lf 107762072190996) (lf 121509793849541) (lf 121509793849541)) (lf 8121131113) (lf 102266662314042))) (node (node (node (lf 565253) (lf 123151745138704) (lf 565253) (lf 565253)) (node (lf 25841409253391) (lf 900819985864589366) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709890977997) (lf 8707773037675025088580) (lf 123709890977997) (lf 123709890977997)) (lf 3227913)) (node (node (lf 13758472331) (lf 7379517368183718068248) (lf 13758472331) (lf 13758472331)) (node (lf 32439015923739) (lf 8043699260418551283784) (lf 32439015923739) (lf 32439015923739)) (lf 16040911047) (lf 3342661)) (node (node (lf 12282175639) (lf 85767544635420) (lf 12282175639) (lf 12282175639)) (node (lf 8486466157489772093634) (lf 9003001974662858768392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7852679251) (lf 10939293742)) (node (node (lf 270351) (lf 1117005965339246638) (lf 270351) (lf 270351)) (node (lf 113813078204559) (lf 8707854076080038838292) (lf 113813078204559) (lf 113813078204559)) (lf 2056427) (lf 107214598045750))) (node (node (node (lf 11208302727) (lf 102258876825616) (lf 11208302727) (lf 11208302727)) (node (lf 133603213615283) (lf 1116992771199762486) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101296800) (lf 9003056050843736145988) (lf 15101296800) (lf 15101296800)) (lf 3391773)) (node (node (lf 9346855575561) (lf 1116976278525181976) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 1117004865827897420) (lf 1548349) (lf 1548349)) (lf 136904835899593) (lf 3539287)) (node (node (lf 720660063086346376) (lf 85769423847452) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1044945627757707400) (lf 7305793435686459179020) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 66528306159701) (lf 136350381572112)) (node (node (lf 2214797329) (lf 981884786405228598) (lf 2214797329) (lf 2214797329)) (node (lf 1089988771729391762) (lf 127554489745446) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17248985277) (lf 112163272884288))) (node (node (node (lf 10268778631) (lf 7516880912) (lf 10268778631) (lf 10268778631)) (node (lf 134152566751380) (lf 9150503897146556252218) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990891) (lf 8707854105766852788298) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 81372987424776) (lf 565315) (lf 565315)) (lf 16846250187) (lf 3260777)) (node (node (lf 14698111123) (lf 837769590141796398) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478226456770) (lf 127552744914956) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8121147447) (lf 981874339434151964)) (node (node (lf 19596607492) (lf 12080283712) (lf 19596607492) (lf 19596607492)) (node (lf 1540295949585891350) (lf 1458226) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 974959) (lf 112161125466188))))))
set_option maxRecDepth 524288 in
private def p23694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd430047318e721802396c7310c011bee39b86008df31ccc30046f58e5a1802238c6f508e119b637d84708cd71be423841c58cd60712334c6690389199e33681c48c63199c0e2400d8c620032316c62d001918a6314800c8c4b18940064dab876a0e0a6d4c04b0d810dbe181836e87af0c141eb4327860e0c9a680c3071a0135960fa8d649abf0c346af4da783ce351a691c30b1a45369624a820096e30c2c5b84d038092340a679c30719e5330e2238cc2864b0c1c1924321860e0c821c2c30b07090dfe185837e87b70c341ed421383e6084a65fc1f5197d09a60fb826884db07dc13643dd861a0f721a2c309068909c60fb827084d707dc135426f83ee09ba117c1f5045d0d1e184834686870c241a1433f86120cfa1a0c30906810e06185838087070c2c1c143e1861a0f8265bc30b196d365e1848d969a2b07dc68a4da3809633626d0c1af0245196e37587230cb52e4e5c98be09b3f0c5438dc6bd0e35367632c871a9b37060c0944d9980be01ac1af4d9780d6131c1a34d9583ee170c2de8270862b0bfc18a4d938b1a364609f82a29b1f187421c81091ada34cc6c24d8d85c2361a6c5cd8b07da0fa45d04d8b976e0fd46264d898b82111c2f943df861a0f7a5c9cbd307ea2e4a6c3c4391afd36160ed82e11b0705b40cc4d818c2a10e46b6866583ba1bcc0cc86b90cc935fe0f48d669afb05cc2dd8d7b879e10526bcc5c305ad35de6958196864f01141934d7598a62eec1f88ca49ae704fc14f4d718c2a115c2d08d6f8dd61c8639187209adb077421c84569ad7181430485ee87bf15641ef4d6982ee02f40d843df82020f7a6b3c61d08ae346417d4d658616140c242446183de18842304d01809234026b1c1ef08c10ca61cf83289ac3356c0f581cd0369357e07d83e09abb1314260860e9ab707ac0ae4d5992c22a0c1708aae9aaf0c3407d83de9aab170c16c4d53954a25641708a7e99c70c341ef46418dca1902347c5390c6b338c3474543819e092a259c4b30a860a4c238820b0c6a1bea6a8c5c305b52dde0bc81b696eb02441134b6b86a20d346354b6196c22dac5b3838b17192dae5b08b7507122daa5bac38f16c32ddc5ba839516c1229e4538d5113ae0abc4f24d5185520ab450448a79176229c15588aa9a9f182430185ae9a9b05042044c5b87220e3462d4d4b838e07340af4b338a96153c16b46bd8dca1af237bc1c7039a059232cc6e50cb11a265998b3f07d22c6a328c1e70c32149406782b30dce1bb439787130cce1a3c39686510e22352412580e701d214dc29c821f0962014c048802f09de1224113868d0d121b9438f86310dee19fc0068471041604d42c081c50c0205a42d982da9a93149406782489a8f186422c4067818a02f403380630055351601981fc892312442884d439a5a187c307469b8e4e1a6a6a0cd411892125c64e4d418922124c62541678ad212120b1c1630392059a35dc5b10d7534fe01a83129a7b310c1ca8c8a84cb00ac6638265054534ee621839916f534e63578d378e5e1a3a69ac459032e34ce374865f8e56197a698c14102c934be30c8523077614e467186ca9a5b16fc2de84849a4b13ec2964b71813a0e02597cb2f1892349461c4b2f965e0e341c58b80965f31dc1cc8b70964b2c54597838b164934ae0e080e69a53170422385f49a4f05bc20b4d2587260e2c5b14d23813a0e0a690c44705ee17da68fcb15165e0e6457d4d1d9a3a31241cb8b809a3b0e541cd8b629a372df464a83991889346635a86ef8de21bba68bc5bb02e60b1a68ac559020209b20ddc549090a16242bb41b98372071c0dd4d0d88e2343428841ff891e07fa689c1fd0e5301ec31ec6710b631ca431e45ad8b6218142d64d118e0e19ca687c047035a031a686c7030e4e1bd2100c0390401342e0f581609a1319ec38147078e3e1c1a319c6bd0c6619dc0fe462f8c5e1c642b34d078b2e052c1514d0582b605640e94d03890211dc680c3a9065133fe1f680f1021d33f624c820099f7165c0a5840899f307740e284570cce1cbc3734cf7821e195e33a870b0cad33d62d185a50c1d33ce02483248253170421141238252004c0914cef861633ba678c4ed071e1442677c503014e0e02676c00519cd03d607b80f503a533ae15584d686470c1c1914ce989ae17e6236856280cf06840d380bd03a603d403345f78bee180c2fc406783e6031c01581a1034e019a65ec1f704ee32f2673c54104a51a0e09f815c8c6b18d43414ce58d021b0e37286c299c71cbc38646c58e4e1b12360c3070651189e31386c099b30c1c66c46858e4e1a1266fc4ef19bd1a9631a86a48dfb12bc197462b8c561bf2670c307064d19f633e87290d39337e381851099bb144436287270e05336e394867c99b3129c1944cd781f2049a343c67d0e521a1a33dc7270cf51a8633d87270d411a7e34f8cd58e3e1a22669c4b109ad334607d8126999f03ac666c6ed19971c4c3284cc9828a05240154cc7828e050c0154cc5827a04ec0154cc38b8233060bd84228c73033c07446378a4a186406781e708b21b9c37686390c6e1b843288711082e039c1c98536997f027c1174cb385de32ca65ec0f90a9e09b265dc1c9039a06da65cc1eb027e059265bc17702f60e0a602c399180932d60e581cf036d32ce301817905b1019e03381d2996300cc01e803915e9) (q (ReplayFast.packedGroup 6 0x43432b81fe9ceb12941d3832086630d3c2578055066139ce25383269ce3022c0b24e6f807a0434736c65703f939ae25d83449cd303ec0924e6786ae12841934d5f8a9a357a732c5250a6d398e30d8dcb83ca372a70cc5571c31398601e81f89cbf02dc0ec819a9cbb149429c4e5b814202641d743b983ce03441dc845a8c7b01f431e81fc9cb306142e684229caf188c2d54e5583de215631088549ca70bb46a84e518892188428d82ed0be9393e30e8e4a9c9b079c3dc4e4b83ce116a724c1330afa0ffa723ccc7005609641514e4584ba0b6263fc19103262d1261ecb610dfa30f41cc8c7e9c8705e40e94e4182f60ddc21246b180960492354c2c90d521ac2714c2ef1c51371e0f48dc69bd316ec6f44e3f82f23552348c54f0aed0b2e6a48691059538ae37a8e2a9a57076432986631a5538f666680e68cd319a40734cfd826633f422d4e3b80a6082a71cc043011938de0a1829e87730ee4366c6cd0dd938d60a5840a9c67050420549bf81a2033c4df4e3182f206d21bcc37903061092703c1390b0a1ce26ecc06f01d136b66d680e88d231aa43484dd78d4e18c4163812b049a0a8a6e4c16f082932ce1138053001a1a32519c043024928c62e5822b05b528b60218ccf005528a60228322943f17046eb4a0988ea11fc2bb4261845209824fbc6db0dd5279670383b892fb127c2bb48558892118a3dac7110a69105e4be841710aa1ed450481e5015636dc518861d018a287c7028ccb0dda372422c4417882e28ca382c1eb036d105e3da8855082e287c6db8a31141227944be44179b6e28c4382851b089a17dc1da83b1094e0d9451485770b7a153c2a685f51966330c51989f7145a16ec0b9842b082e369c3dbc6e30dd11ed651987b704661ed2684c2fb033624b633186b48f73034407347b59412186c0558855125a076438287b90f6a25f40678e051c1614946f8864b0ca60b8469b871513ee35242a185391aa213bc10184cb091212c40b4817d0302087402080c7005618c41c3804f05161444684820a8f6f28cc504861b0f6e287c496870510aa02dc0ec897d1c0a382c32585071a6e35246ddc21f04791ede496851b146625f43828dbb14621edc5044dbb8c4211242fb83b50bea129c2de85768f6f21540ec87050f6e376417089f70ca236ec6d343158d7e0c52130c261005538be0ba8177005538b62a68d568cd3332c3344e2b8e1a14da714c1791aa1389e253857693cb389c3828cbb1b92149430c81e70e0a1edc6d38d670dce194469b89f71a92150c15d82030dea15e414689e49c4f1c143db8429088e369c516865113ee38960b986378b7618da711c6050c1217d2324c6490e113886117823c9c3f18842e185f49c3b163c307452786ce149c1dc4e1b8b8e0b6470cc5530c1d385e29382489c2b135c709c62b0ce13846280822e9c1f172c16d4e0d8b8211042fa4e0b819e149439b4e0982da0b840cd4e079b5a039a702c0cf01cd380e6a8821f1a9138062538ce09bff045c088802a8e0b0bdc3824db78c4237826dac07901d122ee6da85368e0b28cc42a892d03b20b7c5048dcf0d6a194c3318705143e02dc6db8d2a8e0b37fc5188621089224b4504861b05be373c35a86530d661c4423181ef11760e1c3578d3705da27dc4be85251bda1ae46a485430a7201e411184b10912144426b862b0e0937fe519892d0c32077416f8a091b9e1ad4377845a9bfb012419146bf8cf21afa6fdcccd08b537e669b864a9bef331c1524df58e6a039a6f9c585027210024f2c2a513c9370e2918dc29be3033c6e54def808e031a6e5c2fb1b96039a6f6c5251b9e1c5c29b4deb8336198633080e69bd305cc20b4de784c20a7a6f2c13f054934ae695819a9bc712941904de183da112c2314ddf82f610926eec5230771376e26383449bb336ec6b34dd786e210926eac4951b4a374e68885108bf706142e684248a77183420545358a7617ec29a4dd183ba11626e7c1db1b9b186c17d4dcb8ca61ad26e4c4371451371e30e82fa9b8b1bbc34b4dc381a20ee26e0c237076936fe66580e89b7b1c4429c4dbb887228a2699c19b1a66116238bc6b70e2d36e60f784649b6f10f45144db59b62116a6d9c4591b631bbc38a4daf8e6a03a26d6c6cb0c9534fe293824a9a6b03a439a85388cc3332c3304d1d83a2059268dcda71a2733340744cfd8c621b9a667c05b00ba074a62dcccf1b4d1ce60e286fa8e6f039c29b87358caa1c5a399c33308151cbe06880e88e5704042ac826e8e4f003c00d812680cf011c03341678946059a31bc42d0c6d1c8e0ee8d348e3f00cc68947199b16315a389cd1d1a351bf61c98c5a86530c2c19446f185fe34fa372c3010df91b3e01e8cfc8d73079431c433186020cc21b6c30306d90c4e17f8312862f0bfc18b432f86020cba1eac30507a9199e35c86668d6f1ae435b46998d721a6232ac6b90ca9071637881c48cc71bc433146ad8de21b3a329c6f10ca519e635686788c931ab4324400d8dca0032323c6e50c8d1c4638987108d9b1c4c36646958e261a5236bc7230dad1b6e39186da8dc71cac37146d58e561b52364c72b0d911aa639586a88deb1cbc37a46318e5e18c2370c72f0dc11b2e39786ca8d4f1cbc353470b8e161c62355c70b0d551a8e38586a28c8b1c7c32244718e4e11c2312c7270c491b4e39386d28c03) (ReplayFast.packedGroup 6 0x2d8a7a2c3cf07fd3d0e15782a914c93d060a283e0974f2e845d3834b17753cfe12b84ce8c53073415345b18b6218a2210c425084205fc6714f3589a607a479a439d862210f41ce4f3d8afa100279dc61908b5114e30c84528777070c1dd4f39895e385279bc0f502993cd630c853308b53cce199852c9e630f842044ed182960a92637ced10cdd2d0600d808c8c672d0462e834d18dd0b3601f8632800b001433940e3999a038a0dec1c90815067e07f82cc833b06740de819e9e5f05b46c04f2d91c22a2c1578ac49e572a5452882a911c529765768aad05562972794c4430bdd0b760c282dc859b0b341374f238c2a1a1e0f1845a84131a1c1044d6f80223c8a67cc0f904d930d61a7835118691bc60b68cf88d771aec3784b559ade116a299c6ed0e2214ca5a9cb5507162d4a793c38d16b93c8e00c808c9e2701841a1406783e6019a12ac54704a90f5e01c83d699fb078c67e448189f636aa132c48104c9159624585648f6f10ac3db431f80720c7a26ac49309a939de01e8e769d7f149475f4ded8c3637b26f8c1e51be12dae25b8f1296432dac5904efd83ce3bf271dc49b1c750c5e01d83168a4f035c2934e0583ca38126b3c1e71acd3b5e24d8f22965b051c5964e51807e3b5a720c5c31ca111162228e40943f110c50f4f2583de34c2791c03f06253b9e2468ee699ff0fb467f4f2188320e0a78fc0f5024d3c761ba80d9078938d62cb8e349e3712dc25c860e9e33189433781f89d0312847404cf3894233ca78bc4590d9a0eea0d9c1cd039206ca78ac4fb07093c4e279849d09093c4625f83429e1f18340a4840b1e1b01940e94b2d841a0a92589cb13165a2dac1a78c46965b2c8458a4b13965a2c845894b2d96d630b2590cb2d06962c82785c1db03ca07844084f09923a27fc783c10911553c164e880cf11053c0e1708928924b0b844924f018a06029c226844707053bfe29484849dfb033c71e8da69df7034429183ba9df3029420f83828b4f187c2d34ef78b86095c17582d9039a0a7a77ac42d1b4d3bce29188748f6f35f43db84549de307740cd4e0983b6382247fc2ab055223fa67fc03d19fd3bbe253850c9cdf03c47374eb780623ada776c03300a618f2775c04919c1316e0f38c5a9d6312247584e999d323b32774c0f9023d3b9e1a886f09dcb37ec0744ee381f209ba770c54f01f209dc1374d9d80b212d41974cff8a7e367467f4edf874e3b762528da8862f0e3418b43dd80260f7276dc0a70a060e1274dc54f04dd39b600c83849c7700fc74d4ddb81f204926cecd9d0acd36f615182a504b633de1078484960b035c70b4b0383ba2bd6322845890eb18646d386459b6214e205cc0b90c8a18b2372cdbd0d651b4e07d83dc8d9f13dc1bf45638b9a061416d450f80d6376a267c2eb1aa90ff625d834287af33dc6d243d58b82108218fc18d1cd90c7627b83808163140c1c140758092011402584a7094a0c7c18e84a100ea00b405883ed192102c65d88bb5090e14fc0fe86750e16167c2b14075805a004400786cf00ea1b945a18bb308ea121c2398bb503fa19cc383866f060a14fc0588ba909da0e4c238850f099e2af2058c53f03fa19bc369862707060e0420783b707ae0f5400483fd068a02c45d2410d812613b408646e5890e2c0c5828af50a7e369433a870b0ac901d60168075090e18be29f862f03f90db62588e3a80eb01d45c1410f895e0d3c26b40759662121c078802d060a01d40fe410d87260db2058c34f0dc901d633b8659021a02c4038807510e902c633b8659021e19bc0588625015a21ea367cbb11936121c29f862f0d9d3b6630486050aea17c266ec09309da0e4c66e836c9daf00e40198af69dab08a40c082d484ab03cc12a8ed503f91a4613b86909dab1a6c3374d0983b63422736ce6d021d3b4e24d803f03f9374e6e981fc9d1f0e947474a39926629041708a389da319ec1044ecf88f611dc2734e9f80823a7a522c2ad055e2912317c62f0ce93b362778510912f0aac15788968acb167c2b24ecb84063b26037821c9d8f14fc2b34ec5802600840634e999d321c2235fc6bf03fd000e15a800299e302ec3248cf08d1b1a343238e7a9d8715346714e97947e0ab454b46c388fe08ba335c6c30cd51c0674b87009d8303e41384ebf9cca18d42a14ebd80aa01f275dc59f082d3ae6007801b02493ade02a815500f919b674c866c8c6718cc18949e588f2084a26ac035069e19dc35e86f107320e2c257834f00aa19bc33b86710c4e190431586e500fa01ec26a81df01a214bc4f24eb58a06029c1174eb3806607fa758c4ef08e13abe278836c9d5b23bc755ca5705520ab45524ea98426003c3604e15891e38540ff4ea7842e0d82752c8150556206273bc0ef1ced02c633786770c4a1964058810e9d47131c03582129d430d541934d11892a07f46888cf09d3f023474ec019018d3a6e31983169d3319e40fe4e978cf207ea496c92d03313a562508da89d27024c748c6770c8e02ea747c4191a453a3603083449d17025c278836e9d1300441174d01894e3402743c6750e16158a4c0c981055a226a742c4a106413a0e080855904e13a061ab8e7f808a0c9234fc4a10a1b012436040058e0e1432001c003000a089c34f825494932ae41568a489cfb153c1354e7b812202ea5bac4ef16e939e62a6897c9cef))) (q (ReplayFast.packedGroup 6 0x5c63428095044e05c431242538a8e094a7f6c44d1fd94076276836e93ef148c21c8b0288033cec4fb840097d715a42b78efe97d3163430740b1814e02c25c4c2f50bed2c1e5f48beb069e2c1a5b6cb6516da0d2c5c445558b26102a2a8c5550aa2183a206c58f0c1e1554206501b8a961524307410385b2040c2e685c707b534fe06b8d3ea033127427350178b12161c2424e5d8c361ae439a8e5ca02b14942a14fb58be23cf628a8fb49a6b0794068861b0a4634d2399c3330e6607441e444df82663cf226cc4d909bd0ce62e085bd0c12169c2b78f41067234b2809c6191c95137e26f8d2ca023187c2f7500f8c26392c37586ed0e421c442d085ff0a7140362c5840aa0170f6421350098c461172803c049200b12846704f81867e3e04801c4c30c1d400678d84e69fff12946704ffd8c46118a651c3e307de328a7fdc1e50e2d3fe62928f609fef079417d4ff585e204640dc46358a4a092c31a8f618c263d82196c5230c26134c29c870f0e2a1b6c1964657807a07f432b810a82bb086c0ae432d8d5a0cb27f9c54d07b53fc625d84e69fdf153c1384065867e0d1403283c69fdb0bdc28d85f69fd7012c191437f89fe0dfa7e2c6131f893fa610a815c9fcf15c47f2c2f30bed3f8e0f78fe18c461192737c49b07d639ba7efc0531e312c0e30c8b029faf0c247eb4e45814e3ad4722802a99ff126467f4eaf84523aba7eec5c31f7520ae0ef882a91bb184c46e4f598b223d626efc5c11bbd3b462cb8ed0888b17242224e3f85de38fa7edc03d1e312b4e5698f3a9fb317b42f382829faf12fc2424fd58c2a115a63ecc51170e0e3463e415783c6055a53ecaa314fa0b844ab4fd387d60c527e8cc43072e2dea7e7c2cd18113f360308f109f972dec639838d188512de25b852c9f830ccc71a4ae3886a10ec5714997932e268c17089109d5f06047dd4c63990a318c1a78b2694f70b8453d4db38c3236cc29b4d9b9f7635e413b8d4a95fb095c6bc45338c3214cc22c47178e2e373257ccaf906962bf238bc7171f85025e04b8eae863b366c18e4b3587de0f8c59a43159da6126c01f83149f630a0c7e0827c9e1f123c24a849b18b9290e1708a4295eb186457a4ee78ae2169a531c33f1e22298c773841b1e1d230e15588c2892712242498c529a4b0ef46924165998a0592773cf1114c6006c1f04d118ab23ec2615c49503f9302e13d85eb04fd2c4601e8d108d7f2c446158c0b006a1afc7734fc98aea12a27e3c2af11d52b4e30c86448dcb186c3728dce95a310bc5694a5195a20aac5284a4382da3422449c2ad1485222e44982af11153f1679d84d30c893d86269853894c7183425f8f611f0123fe0f481e10ed1231e47f8a63055e231a166c49b0599230615582af11813f0e30d853688a7114c6d8cdb10a693f0607c812096df0d345b74fb98c3222ea68cc1e90c3a116c68c8dc69f3712c470a4f5b8e2e3732799c015004e07dc7dc4dbd9ed236f267bcf6902963b447ad8cf6926f0c24183835a912724dc154889294c723fc5314a3d91a20aa451e4d33897e3cca61fc2f71a5130f627e822f1f36027c0e94b6183ce34ca37ecb61187a1bf41cd8397187d34ce05b843b1a653efe02c820a96b702dc21a8b5a905707840eb882a9f7b32442cf8c8c9f770b9c16d4fb9824209ea7dbc1e908b53ed628c84849f67038c22c4fb182020f827d7c4410bdd3eb620b8847055e204a7d5cc4b18ce0d345984fa98556259a7d3c847082e0aac4214fa58232356a7b8c2f102320a0a752c2571ee20b620dec1bd08c92176020808c90af217475282af055a215a42ec871104a0aa442e433b867601b27d1cc8f165200cc24a8bd50c793e866218c8f071631ca7c2c0150046031a74ec00f1d39232e7c28b2891172234155888a917b232c15588bc968b00e45a24f9f85ce095c76a4f9d8ada096c13e4f9b81463e327ccc03f007a2e827cbca0113ce280c6be89fe9f2b153c1364f439256281a46ec6150c2e2ad2464c8c905562372524cf4314911ca6019872903f12f5602a805317a93e4e5948c65069e3232471ca9515a20abc4714a618afa15fc5304f9183d207740f1888c9f1f2cb47234f8d89fa08ba7c5cb2918860d346324f89885e10e45634f879652310c1a88c8c9f0b05545d64f83893e3d9a7c0c4bf067d007600e8019001e0834663806c97532ea45d9838b173d099659682649eff12c45ea4f7d855e22b27bdc6170c362b42542c49d1ecd27d60b7816d150924ae49582e113e93de6305860702ed3dde27d83808137026c04c81d2877701941a1432d8afa0cb41dd840082ef3574109417583d604646b081b5010a01fc0ba817700563dd60fb827a9ee7095c2678f71839a0a8a7b7c02102413db623d847f0a59047e023811e9ed7095c16c4f6983e607dc150472d8dc61cb27b3c4b709cd3bfe2958efe9e4f097c16c465b8872042422a81578cb6055a609cc131e4e302a7b2c56b1cad3d8e02381209ec31024202814906853d7e0fb830d0ab212127aec6070c1a01ee27285ae80a3014403d4f5b84b60a8a7acc25b1b213d5e2dd817308293d560ee882a9e83102c7a084049ea7338c2134f51991a310c1a58c649e9f04244814ddf888e377a7a6c61508b53d2e12b8d069e93052c1534f4782720ffa5b1c92b0212289a332c66508b12bee57d8b7f06a2) (q (ReplayFast.packedGroup 6 0x35f22dbc6f50b6e16e46864791879e3d1a3c7c1e71a250ba61748e308eef07ac0d881cd02c11d4e045835e8cdb186c29c439183de1884232430d925a3fda185c0b71df906660ed816f03310c261f383f118990c1e2c682a0803f0a1c079869d19b6112a00bc017003e0c1c1848f50821f1254276866c81c7079c0718454805331f4012c10f18760e445b2401780520c2c18a8ed30cee1af476b875320ee0c3400b81ad1915005e1859077070e009400b80c6861b0c3438fc71f1901007e10d801e8e3f0fac5d64029860e0c24618801f0052086c10a8c5317a612bc24781fb0cde19c433d862b19d6112a233c03908cd043e1c4839716e5007e18383091f1624dc184810f003e0a145948c65093600d40fe866f0cf60b3402a844b0e3e00a43fd87910c3614942a18ebf0d2e0e643298e0488fb095c150829f0c12417200fcb29126e043c3e0801f0612085c5ea803503f200a433b8641055201f200fc01f08fa1ca6109821c821f1ddc014830716320c246188055126e00cc39481f90ff61e4433b86411d6e3af45d082a9055e1f043fe810f0b1a314c82c82170ff20a8413b8e568eef24dc3d3475386160c341c483e318f51aee35d807c89e3182430185aa889712d47df43d58b520bf630485f080530c1c185844b0052146c1d6402980521fc417e8025002e36dc063402988960f543f682fd01561fd43c787530052007c01280171dfa10b42179057018a1dda225c2fd01561fd43a9878f085213c477e87f085fb1d4c17e87f10f4a1efc224844b20e11efe3d282fd0fe21d4c3df87df016e36dc3bb47bf8a3642ba3d2c2fd0fe213c4857851b0f4a0bf43f890b10fda1f7c21887e48f4b0bf43f88b7d09e342c43f687f50f1e1d4c067842908961ddc3f281d902de039c334864b0c9a42ac69b86e10cbe1fa46a4819b1afa04e410f82df0f921efc57e87a485fb1fd43a9878f1bba10a477e8753061a0bf43f68cc3088641c217ec7530fea079c3c78525085236cc2788da710ea122466e86e71a6e150c2588d4909de1b8417e909f070e113468687770b6a349a84fc40f0f1e1fd43a984291b4e1b9c69b8d49043e11443ef844f1c4a38a43e450718fbe02dc3bb4ddd8fea0f5485787ed0a0e427c85644f18ea6079c3fa86190f1e14940678029003e009417e8017085236cc6d388751e2e1b9c3768489095e34dc36586e1199635246ee80e9012213c41c9802f1a1a415c288844d08861c0c3bb87ed0fca0f4c83850b5819e42ce0f380e69c7b02ac0734bef83ce38f422c4b9597de0fac5ca50ad8f1e14948568752a15704ac85550b188820f52857c30706160ecc37e87dea15b079c6d950ab86120c3420350a9992a3114853c38b18e9429632980e887ab0c2c18683d4a147148c7dc50a184ae09f27fec1ef1ff9427e21587e4a13b02dc62d509b839a07240da4b1b98b22c6c1a78c32960b39346fc8b04862f125c18b4e9b9d361cac07f81289c8707ac72150998bc217543075097854a425626185971d19424e6218c9107ea2eb2848cbb507d632224adc42d087610dc4ad508f8986162c74644f389e613d43074b6396c622e2846cc17180e0e5c5ab508b8b1a422630f85aea10f110c09450858c463782841c9e311720aa45034145828a41ca722ceb505ce3912840c54d07c141fe30686070b5d0df606c837ca0fb15a42b78484a0a705142044d9fa0a62dfa2b3cd9f0acd41ee310844908b941de83b8c72a0f302f47b75077871a2dea1bec37d078d01d61918075064141d60a090738b161022838c5b50dc541be0ee842f08b141b621d8db29e9b079c7a64f498b2e3d22346c68d16e90f4e02a83050c4e18941e98330a0d7131c6838212883b13fc20e8382a0d33ad411882d88aa315441f0437f883a0dfa833c54d20cb10641f04e7183de04fc73850638b1a3792830c1d9016e382a347c5250d1e352282fc2e11b9d0b160b682c4a043292448040eb80864082072c0e5037e03aa098c1310ccd41760e682d88dab115c1fd86d50dd136b60688dad1df51aa61708dcf02da1aa21bbc37708413c9e2e38f269b6336c46d3505b8b1a16ba82cc5250c8b18643229012a0af1f7c3ed802a84a7105c15788ae81e703cc1295055891e07ea829cc4707323262828c4f70705413e26d84e109093cde79b81d2a09b07d411e504b9a22357c13e4a2994521b041aa84771e8141266478c7307262dea81ccc9107d23202763c47908ea139a759c259053d02ee0458162806f00dc0c680ba9c2703d40218f1f024a068c682471b83c20794411462f8ae240e218bc3e9062e1c6c763446b893218ba234c3a12055119e048820988d611a42338209044911ae0fe8c6f0cde11ac3428224821f123c7598e13021d31be63781fc9b9307bc0b046e38866372236cc6e30db1411e2a68d4ca08b1884220845ca0771104094437988860de20c1c183207540960209024a087344467d454b8a9615346605041830a173416c502f86b240bc1b0503f894e0c8281ec49f09cd1cce30386050e6540ee0bf802aa073187c2d55037839e109a81ac5c1084d40ce2e285c9090940c60258ce09edf00447b7458f8972163c242502f808a1b02816c62108b940ae02480c6a053006c09043bf877e0eea6d2c6791b49409e020901ea04b02740155023813202741e3502181f600aa80fc09d018d) (ReplayFast.packedGroup 6 0x1e1c3bf861d01721dcc3b887830576149479d86e70dea15e415040b983ee07d46bc80970f0e18743bf820705c21f5429280b90a0e22ea05cc1f703ea35e404b82e10f0e08f405c84390f9d02e605582070faa3bf43b64097833606fc04b87710f7a187410381f5044a1f0c28d823d015637c43a64097837e1dfc16481f703ea35e404b877301721f1c10380d7047e18740fb81f51af208943e5851b047a02ac6e5874e81af07dc0fa8d79040e371c11282410d6a1f2c0e080cf01aa034c33180ee817307dc0fa8d79040e14943ea4097837e1dfc164820703ee07cc1028bc3057e025c29282430fe6371c35a82890389025e0fb81f3040a2f0c16482c1057e081c11181bf0efe02e404b824b09661a5c34a81c5052a180204bc1bf0efe081c06780970a0e146c3ed874720da1d7204bc1f3040e0b2406b802303ea08f45e684950442144438187090d8a19e404b8ed3179211a45e3422183ea160411e40b983ee07cc1028bc3049e094416482c1057e081c1108223037e07d430e8dc704821ad435780cf01aa198c37a8583017208f45e682930b030e1c7c24293892a06fc3bf82c91a1a1cf40778742817307cc283851b04762f045a58039044a1d0c05c42419b8e34e412542058592081c11181bf0efe07dc120823f040a0a4c3ca861d1b8e1abc3e6862d02da0b0c1c3851b0e7a1bd45fd8581092a34323e6cdc70d6a1dfc14581c48f2b1dfc3f986190f290a4e103823f04820afc25982928eff07a40ee87748967187430c87f2837f1e040df82070fde1d6c40580cf1cc506fe0fa80ab047a146c40180b70eb5066e0df875b037e1fbc3c0819b100607dc0fa8d790fa60b2410381f3016e3e145a58241101612cc82f419b83ee07cc0ed81f51af21f4c0b682070a3608f4055875b019e066c35a8ff70c2e0c1c406419b83ee07cc33181c5033604ac3f141bf83ee07d46bc81bf02d21cec316851b047a02ac6e386b50ca61f343b9874702e639343bf8a1f0ef91f360b481f703ea35e40b6816f0e9e1f447268a1f0f9918b60fb81f51af218b43e5816d0ef118b60fb81f51af21cec30e81c10c5a372c6bf80b707362f0239dc7c702da1dd2316c62d02da1d1a316c1f703ea35e43a741bf840e2d3c0678751040e2d3c0678747040e0b245a78dc70d6a198c11f80d301aa033c0df80ef044a081c067875481df07cc0fb8bc303ea0e1c28d823d179a02ac2778495032a1cec28880ef007a1c1c3164b4f969e146c5f18d7f0eea1fcc3ed861916c21d425e0c1e91782081a5f1cb4f0a36141c1038bcb03d22f8c5e0cbc10f052f8e103843b1bda20125e5c77508761f6a5a7c1f703e607d411e80ab169e10a45f24b4f969e2f2c3ba8d670e8d2f2e0fb81f303ba1ed43184b4f8cba1abc7788b4e9783149438b4b4f9b8e1dd23f1c2a70852388a334c207019e07dc0f98b4b169e0a4433447598a4a41b2164cbcb05921fbc3c082070eb6202c6a48d3920bd0b265e5820703ea0b243a887750fe6033c0ec86191a921a5c69b86530e1a039c3f18e648593081c0fa81e905921d1c3c180cf0a4a352434b8d370ca61c3407387e31f850b2610381f703e607d4170816d17822f8c6e386af1a6e1a9c16485fd0b7609240678759044a1d54143851b08861d345f2ce2305412f2e0fb81f51af2081c3b987d30f8e07743a780cf0faa14946a4869709661bbc3298dc71b4e064c0734b7384f635cc09048ff8a4a12ce35987110d6a194c10381f51f861f8c7024297852e0712163c2c709660b222a3c1f703e60c1a12ac8ff0fde078c3b140038a8e000c12a4a298a0e08f23f1c507015608f2259c22309651ed6095829e857b0af437a4799828240323cbc4cb04391e560fb81f303ea2fdc5f28bcb057e0a4e160829105261ce23c9c6ed00de36fa3abc4370ead1e3621b87e28f1710e43f147878f020b843e9476d8ea21d3c17087468ec307a46d947258f6a1c923a4c61b14851b6636c8d7c840f081c0fb87870e7f0bcc13e46258b8217ca103ca29040d089621d8d7e840f08943cb87490eda07dc0fa8d790f1605b43c681db0ec2186c7fb86b50d66198c38882070f263e1405b8e5f047a2d3c0ca843d0a0e1e5473b8534840f1e343b0861b1fee1ad4329866303ee07d46bc878b02da076c39f83870a36413405581951cc6039406580cd00662dcc01881f703e607d406580cd040e2f045f180ef1fbd081e27782070e06125476642258f2e0bdc11285098a36031482642258f1a1d243b0861b1fee1ad432981f71c7e1e2c17b873f0f261e6482680ab1cc6039406580cd00662dcc2858509040e19bc0fe420783ee07cc0fa86850cf618941128bc117c6093c1034b7383e607d45e6820917cd1e663c9876105ee179c11d81b91b4642323b0c78d03ee07d416f8d790f160b843c3876d0ae21e645b9876117ab046413d4b73855e1e32514c2f30f0d1e560848794926f07dc0fa82eb1af124b60228a288f831f0472747fd835a1fee04e8dee8ff3143c3fad0951bc91fc6258848f09ad1c666c590910e311fb65ab8c17031e2e623f4c1dd03b6076443747e583b607643a847918b0a1e423d3c5250f4d1f7e0688ee48f930d445f647c1999a1ae23dfc2df1b8d01ee311807a8f4f080c12546bb8b1a0a9201ac0350d751e9630485f28b6316c403e472d85e60a0a2dcc57d0e5a)))) (q (q (ReplayFast.packedGroup 6 0x92a3bac36b03ce033c30c85251a922c1434b8d370dde194c386845920de03a47328539005e122467847718eda1d8c3f08dc30ed2081c30c85250ee21a5c38a8d491cca14e4244876b071e0e4c77e477388760c2a3b8c6ef20251dae74586c519bd1da63b580270ee21da417b877c8ee3009c17b87808ed3081c3b680cf0ec61dac292802705be1da43ba861b1ff6398c7fb850701561ad43568dc306ca0e4c3bc844907611dae3b5876d804e1d2e179874a8ed7081c3b18525004e0b7c0f9876b004e0bcc3d0476b8dca186c7fb84cb0d6a194c76486b88ed30bdc0134763804e0bcc3d9415f8582057a1ecc5c507b23302034c0691e191d7e30c8dd08ebb02dc695475b830a17341738f6a8eb307ac6a581b08eaf036c01542eb85d61c6c1158ed905791d5606080bd057d19ae0f38d1a865f19ac19747518b8217c23a7c31113691d3630686070b511d1e0ef80790e8b36bc7b0474385ee06e23a0c04b1cd11cf625f90028db31b643c84017802e391239dc01720f91c6e00b8f3c81d7005c0754709802e413a33cc017204919b600b8fb48cd3005c819458f802e163a0c1c0170305199600b8e2e89b3005c26c4339802e0ce232dc017202d18b600b8df68b07005c5f54165802e05922c0c0171b79151e00b8cf684c3005c130401d802e0072285c0171f1d05d600b81748a13005c77f44b3802e2daa242c0171c8d11a600b8dfe8747005c5164067802e019a1bec0171a85059e00b81668377005c0dd4307802e34b2164c017198d0b0600b8cc4857f005c664402b802e00aa15ec01709090a561d186ce852707dc0f98d7285231494336428980d641aa06bc48301ad099613c8da084ab18747db425183d21c6a127c09d08d1090e0a18eb282ff05fc805423f85d62bf2110c52906f906fe25f8a6283370774332419583ce3eca077c1d70cb5035e2c88264817310f457140978b0e3d9202bcce31985009e04b80d7004e1d443aa80b90eb61d5c6bf402780ae009c07780d7100a36dc04b880b1afe10dc40340ef83ca025c0df405781ae1fcc02b81e70329035e284802680af081c29281f50fb6015c11e850701721fbc3c68db280af1f6c10380cf015608ec073864b0d4e035c285805701de025c01381f71a2e1fac223820517f21e343f74057840e149469b85431a921a9c3a080cf01de025c15f82c10c62015c16386f5017218643f740d7840e149406780e70c9634dc2a18d4901de025c0fb8bfb0e6e0afc30986310fee0a4406b40ef83ea07dc6bc80ef0156081c3a780cf012e1f5473187c681df07dc0fa8d790e9e025c103823d0a0e1f542928ffb0f8d025e0138db7012e1ec43a580ef0f65065605c87ee81df079c1038525019e07d48098fb90dda141c6658e3d047902e66db8026812f009c6db8097040e07cc07780b904aa066c0ca823f0ebe0884406423f8172009c6db823f055e1da211fc23f055e1d1211fc20703e60886067821d0f26404a0cac19b017207dc0fa8d790fde1f1c3a887630fee12cc15681950f79066e0fb857104f906563f78207019e14940fb81f31e92151c3f390130fee33f42be82bd0dcd03be3f981f701721dac13e8571055e203a05cc02703ee2f5204bc4cb004e07dc13e827b0ae204646db80b9040e025c15787690e8a41643b540b9840e1fbc3a890590fe5025e103880d0ebe4164407402783ee009c3ba876f01de09f43b8857105561e12013c207004e1d740fb81f51af21d3c0b6876d0ea21f9482f86b50cc6025c7ba8105032a02ac11e85071bd9025e3a58027840e009c05c81d9019e07dc0fa8d7903e6025c11087d502da08fc31886af033508fe0fb81f30f69066e7fb8617060e203a04bc0270172025c11087c50556203a04bc0270172025c310819b0a0e08fc12188090b8211042f985710f65090e6f68206847f066c2838207004e02e46f6823b01721f1411f8b5b0a36201211fc16f0172076404b84491f0a201405b8668844307640dfc1bf1b9908163108e0c837f23fc103419b812e07d411e907b1f09009e05c81d9040e033c04b862103ee07d46bc873b0fe6066c11d8f85089217dc2fa8e230b6617047b487bd004e1fdc2b887a0804f081c2928483004e184c2bf8e070e721f9c0958f308337076410381f5047a141c28d87db20c202dc30986690fee035e2a387bc8173035c17081f703ea35e405c80970fe6066c13e85710fee184c0df8e550fb506fe10381f5070e41847c28a28833707dc0fa8d791e6602e2077c1f7004e07cc00a8b7281af07dc0fa8d790172009c0f9801501ae2dcc3dd40d783ee07d46bc80b903ee07d46bc87c704fa15c415587d681731e7c17087a0812f02e404b877503ee07d46bc87ef0efe1fcc10380d7047a02ac3b6878b1df9035e10385250a0e146c5e58db2817302e404b82c903ee07d46bc82070f0e1dfc30e80d7047a141c28d80ef0ee61e0c15d85250ede38ac2bc857f0c5e1e12077c20705c21f543ac87ca81af07dc0fa8d79012e1e1c05c82070156035c17087d50f3e1db411d8efd055610a47f387d681af025c0fb81f51af21dbc10387830f0e02ac05c876d04763bf415584291fce1e1205cc0d701721fba06bc0b90fe602e404b81f703ea35e43de876d03ee07cc7a487e703ea35e439d8619040e033c67e8d730ec502e604b82c903ee07d46bc820703e6) (q (ReplayFast.packedGroup 6 0x329630f85f2982f329460b4b578a322d5a652cb87031a2ee264fc61320c131f622381b898f70b3c361c6c304e131d6179880689f311e423a847f09f131a620c8ff29877314c5dd83f5195130de05890411d6930d675a83ae91ff0ebc47f83b498670f8c64f4b578c3e2d5a617c1f502023a0c114802a86973294628834b18d1308e1668c50981b0b346214c058c12182c2644bfb917618b25fcc31518a52f060e481b08673136419c45478b2e151a2e3c5c717811e4e294879297ef050c6f34bed8c2a35b23fec3a50ff905fe2e2817e97d710641cf84750706008423b83e097cf02240418be5825600aa186c1d90619040e0be81028ec3148c3b0426183ee0982242cf69090920261c3880897c734ec647426782fa099a586c503161a005a5eac1eb1ad21f4a5e6ce3b18850b261518f6905912bf657e81f3053d2f2e14f82a503ee22ea316cf690c59231e4ed87cf13f52276463889c9793281445b82a913c12f1e17987f684cf009c13382da978703fc0e94bc184be0b5a5bec11302c127ce5028f0313e50b5612e82d496e73f446454b6f8ea217da133c22b04ce0b625b5cc75188a2df41c68e3a91a711fc28088d30c1d2d860f188d496bf028c1174b37966e31441a88ca496b7162c84445938b26183a5abc65b0b52173c3074b539c7630225a7d01b12f92d2e30585f49677045408e802a9647306c5ab8399180d2c4608d81130055001600281fc86072eb46478c8b162231ca087c303021d2c7601381b70372010c33240a9839a02a41644b0f8cca3cda3d9c2db02fa1ecc16b4b0d83061ea207ac0f502412b6e12b8d9092b71a3456d8ad508662552346c95b0d19155621a842f15811036206855505792c2e0238f1e96130b0401580f502c1294e5298b52960f129c1924a53872630123a8c751089d23965608d7f1515234e25c8598917f294c47288bf0556234a582c55704f9294e74b82a9055e294a460cead0f42230446a47a18f423aaa57ec8bb05452be645d8d9095ef012c7ff4ae382da066a568cf4f11292b2624f85d32001260e15589829553183430385aa954f165c28545cd8c12141445d42dd8b9a0b72531c5890425145e28b8513117529661ba83c68bcb01a41a245d98bb2179252bc8bb0c1d29065208af906a22dba527cb3b18aa0d446534a498b1a3b9a523c61f17d129065af8b69069e2bda421caa9153610b455544f589ea171c15e45939c3a164c15e4813908e204c154884290db0d441a78c2f186e0f94619485b90da2204155885a913b291c44e8ab6945b078c40c4953993a167c64c48ff88323b6a2f2c5e50c1d1e863d082ad1481232639e8342917716542c882bc89ff13fc307415782ae1a1a2b2c70b0ac9178e3098615159905360e98e1d0299175e2eb85e30c1d227615688da90b3009c18387f6900b2014587480f9846167c613480d83d606c23e4c98d05522292319c633186a2c741a58b22869b2c1c1a687c916110d361a5834d1615202e5648f89128d16a632d85a8901333bc59748078fee1824773480582aa2e6a401d035089d1fde2b887f38c3e17c20dac1cf039606d2301c6090c0616a23f7c1ab034a074a133c26705791fae6068b0d069a301a3f3c65b06f91f9612f827c8fc7176c80d47e1933e227415789b28fbf19940e947db81f200aa3ebc84d1026042441447d5860e17ba3e9c2c11a151f4642c8879055621a23e7c2ab082d1f36054802a8f9711e411747c79d2207e23e2ca49119240823e1caa7055229623dec6bb054a12e427347bb9cb23ad2203ca930556293a15fc2bf080d1ed605280a11a091ece70c826c8f6313fc1c24181830205f401547af8b56161c136478d808e05640ad809b0f1a031c0d08cce8f5302941c147a185520abc52b479f827e074a3cec58d09ca42223cac5631a211e4e1bd85c9206e0f2a27ccd6509f20eba3c6c12b0136011c23480c68f171104231478783de05040b0478586a20c52245c48b19a51e0e6b987819da20f7a3bfc02102491df60d081d287fb13941fe47058146074a0bdc2f702f6111c38247798cb616aa3bac4b508e10a9e29f82a68ee3137415e476f8a7e3ac23b6c47b0aed1da61cc82cc8ec7010c093474b850e03ca15ac4bb068d000e15a800284a7094c4fd468d8d1a10e4568468d92a610ac4a7457381a2385a2b5c0c50371159e30686070a5614a41b885aa882b144c28b865a86e315cc2b582bc858f1a4407c8cbd04ee418c09242a7893600fc1f485668257009c095874a852f19bc615412b804e0bcc10380cf058e009c16f82f705da1e843b7879f03ca1ecc292861b1b9e105435a86af0d6e1ea469b851b0a8608dc09583710f5d04ae2dd81f703e605cc37a81c5052e15e409582a70f39190e1a28b12852f0a5c39845278b823ca21b8c37108860ec220ac61b004e0b7c1038413816e37c2208c6431cf50f4e2c585aa86d7186429c4369819e19aa163c02705be1d8c3b4876d06d2346416343698d961b9c80942c78ec61db43f0876903ce081c2928dc31df61dc42938fb9040e1dd41b4836b0606033c1638da70cd63bf477986e7005e015424484af0dc2144468687030b6a05c41e98414858f081c3ba81e7085e104420982c71c9a332c3768f3a858f0c0c0f38207019e1864292802705be416479d87df09121b9c01780551a6e1a9c37a868d058e) (ReplayFast.packedGroup 6 0xaac5034935926a2584155893e8d132c5c3444b67842e0a9e6cc821282ff0a0c76e817f1cc609f411a8d330f2a08ec1a48d770bc22274460888b1d2e10ec5b38b8f054e2e120bfc5190a2a0a0c13e80f90256022c08d817f1d5b04fc211c8bb0b0105fe73186f7046a354413e83491bda36543ca855302fe313421180b90b0905fe2f0817f06b53aae136826704d53a5e42b80b711153a1e10b8ed09cc70e4473186211aef09f414180f9020a141c6998fb11a86230442b888b0f8a365402181d9016e17cc2148177043a132c29a87150cc6194c6bb4e638c4236e42838c969a6704ac1418fb11f3a010c38d8cc589ba083c10e4c9784a63eb420b8bab0c26320c8308c8992d60abc44a4c83923a0abc4444bab940e0abc45c435d86ba3a8c10e44059a6610124edc8af13b60aa44fd473783b202dc39b431f975a32040788b7b063e3232295c96b108e1dcc50343f39922331464043e7878e0f14295834487cb0f9c1f983e5175531fe30c8ab8975f14241e34b45807a2d123f6cc7f0fd927be1f38c8307da2eba492c9ef124a28025dac9e71406275c36c8a0087cf2ed464483e7192d20c64188870857f03ec15f4b4180262d0264fc0d90791296601580d914b130f62a089bd9d0e07ea18fc48f063d26ee0e58464932b2e7c5d8835115fd26164c28995137a1b644dd458f8b1e38ca587ceb518792b1e2e785db200118a645d82630c523552036c06d005528ae7318a2a9293077422d4947823a2c3a21ac41712f224a45178a1b193e2142218c431128a2af42198abe886310c45638435128d10c6218843d12912dde2f3846096bf06dc5bb8b5e9d230c546044e8b9d22350a628c0bd018200aa0afc0bd0182057a4f4c5cf0bb615b40c1415f83d611a40af49638bb6333c2bb48f393d227e4170891e8d1b143c67d8ea281731a344b180b8919f233c47a88f311ee3894450455b8e360c1c2ad4a61839e072c0d8475789a6403a37dc5250df5036606c87568f9b018c1e44295877a0a523d2c3151885161618a8c5089e718143d243c194c229942c28aee863b0c7436741839aba1c6a0bfc4f30472009c11a823b0a32146c84c8e8b089e0f041de8509066e05fc0c187cc9d2306a40d181d29d17175484c873d0a591dfe008877e9cef312c1c682cc993712e484c4c4789323a1c0fe4965950e2adc170896487d3311c64283e9193532b64588ca3855e27fa1f7cc8b19220fbc6214ca19cee308262fc0270a320c1c2f942d383a60b4c5db4c4f893612642478c5e966b328c59a4c4d9432396259acc4f07ca317a58fccad18b20fa46504b17966a2c5c1f28b1e9867288c2168a1494572894491843b0a36285250cca1907de313250ccc3318ad256e5158a190856286a05cc68d0172256a73bcc2707de3022723c1eb1c8d05060a084090b2718142c94e639cc610dc21c851b1241398e494843d0a36286a4b1c95b086210f44b14e599906325c1f48c44945710dc2188a2a99cb33946884e4783722ddc7714ce58ac61caa3d4c0b701c900de672844a8017002c01b45938c1218342c944f789ee1ea2626c3e518991e563ca8e829c8b0e1c828844f00510b4605382d1045d20c643382e1106138f612b8adb0c120b5a53dcaa114f625524e6c9cd0f6e26726c5ca0f1a3227e24a6cd8b0eb119a63348426835f06bc6b54407880e2b3a498c9310556253252dcaab14b60aac57549e1882e281415589e096ab18545aa86150b41386e20b89ff055627726bece1b1bee35f2715ce2b1c3138c60f786829c5f0c1c2f84ac594962a2c1558ac49c330bc470c406d858201b2715c1191b15387645d8de49c3304643ac4d8b818202f41608d5a8e0b027c38249d9882e276415589f89afb386c6be4c1b89da375251ac2ad1469061e1a285e50032061a58dc63314820e6c1cc8b1a981f2cc41f48b2694bf297c1548aae960b16246c5433b82920cea580cc07181e0e2c60d4943960a37b2497c9f91efa105a1facb0107ea2cf219dc0db0675222e445892f111a0ab44a140a983a202a21ffc0a103a504de09b83fe95bb2a847e38adc9c2f105c50282af116d383666684549c0f09c474190528c5b030405e862c94f3026c063494f929e2a6c1708a78983f309c60483e9183d37fe1158fba9bef08ac15e4ded84fa3b041414067822a019a6f3c91313320b844d24ddd991e2dec1cd8c8a881b05042c9840d0c1a411c7eb4dd18872359a6e5c011024d34760e58d1c9b7b183c78d852c9b5f3c6c15e4da191760a926c5c58b068935f670782bc8b33183c39e85989a87003c8144d3b91760a82280c4fd0a0233d269cc7811d0534b63fb86090c5d34ae5e18270859f0b3c0c34d278096401268dc12501f22ffa689c5a306f92ee62928fb8976f2f0c13743c38a120f0a5d0c8dd15e525763018bc687c72e845db83e317710b7616e8231208102e605c895c995f12646574cff8a4a148c4874b578a2a2d5a67bc5db0b9e295a678c33506e60af25e0c1cd178133ae0c184268b9b18342e64bc381fa2f0a0b3c5cf1aba059a66fc62320b53376790847f20c9334e27f8382999f3db480d44ff89f613fa3d8c7b11e2a2fa21c6cc79071a2e0a664c2af082d331e2e986028baf0df42eb8026987b0f141e181cb03a230f229dc58d09e5103629d840c998b33fc5d64cc18a3216a2653c61f0b51))) (q (ReplayFast.packedGroup 6 0x6f619986070c1a06f25b2cf690542153c15e4b6189fe36f23f9c4d90fe52d2e7ad829083c32d2c55081e111d52d2e0f48b60966b12644de4b33a0722f3214bc67b052d0e3e6248c39071e31121cac395214d2c7e1c58c60963b181c5a548439cd6210a578cc0d15df34f46474acb999a03923f3c49d0fce4062436c27319ad18f6019863c8f031e043ca47cd889a06e2344cea30f9a084a06ec05b01b912d625a8f7f18d50c56344886d0629065e0ec80b7032d2b2622685f683c7078c45b81e114092afe3f58e90864b128419249ef990e0e2c63843ab87560ea42fb44bf897e34921f2c3e513dd078e0f181e911552a362c585a6896b12bc25a8bde896312c41054a89845a08f2543c6070c1617c209dc13b16f929962e18a558c4217c2529c5d119e9293639e8344945b3b3c4be47cb804e35543e58e2e93c7113c722871292b7179c4ad40938126407213fc3df04fd258e8548c2292c3295456c82ab153523965468a4d05562b2a46bc1f300d600aa2ebc4a72061114e01384528a5b14b42eb476d88e61db2210c5c10841230e0138307194922367c38e6b1f151f3e3e789e28aab23944a28555157d0e6e5298c12872f0e5c5b48b91072a2e2a1cbc39b18ba0e5c655439b87360e6462c42cf8f3e2f0c167472988f611dc27387289087143c10e400389de000a167c0a3059d1f8e0fe8c2b195d1f2612887a48f8709443e181df10dd1f0e12888db0f4b079c51647019e1622322c2c8c311ad151e75f89a0854f3aa415344ab847202a20c1c5db0b9e14542518af91c3a153c0c142678042099c11744a5975a1e9462183eb19010f064b08a04866b3ef420b431f9906105a18ed0791a1d0c5659a8b1e83ab0c7c60a40af8a2a1f9a054c51b015212940578355043640ba057c0a9025602bc05a80251b4609ec2a78515128e1f2410e40b58ae22962057c0a9094a141c38080250bce14542ed8da302c615dc2a788a715fa072423185468153146c05487010f8608ec11a812b0bce14542e785db128e15b438d87c9043a020c0458089063a230428383490f8a02bc42b84ab062a2fe439e8b6517a630c474b80b5091e01646db8b1d18de296c0ea8bb8815f141c057420982524142057c8570f8a01bc19a8db7163a22740ea843718b619ac2c28bdd17ea02bc05a80cd04110cd64458e97087a2e1a054c51b0e021f0c251855d046a04ac28a80a90996085c10d87c90a9e2ccc69d8335114e2ddc20b884b143a403c50d43358a9a176c2e785e709461574283812b1c36229c7d38b77081a1bdc4f087e3025210dc0f3851d1b660f046b88aef1086299436c8af0815304ac3e18701066a0874044808b0a2a128c11d823512c602a445349638f861c0419a821d011614542518a8712c60ef41ac4a87894604ac67b88a68e0304ac272907f16ad135e247870109ad296627285ac9433085c19ac21506c50c7625180a90ada128c7688243066a3b0c18e49e98506012c7d847c38f861b4c272860319491f0e2f387c309ca04ac4adc5150bc233023e1c5e70da51b3e36787c2928f07cc4f44937814631ea168c50305a1234e2e58dfe8fb707dc3ed48cf83b237aa197c301065d005e0fa8016912b13f446948938bbe2b22175c93705d519b6013866c90cf19443af44718a3e1484238484395122a1c6d8886686df024c1b743ef87de2f323f6c21d1d460d823e4c49d0ee10cde19b8a588f8f0fbc65640a981523682369c51b00491b3e15788928c4b1f244d44337866e327a2c2c89d17721f122c0c0390f8d156e3f68c168a8f105c70b8fad086a2eac0f38bb88983030c026448b87de1e92216c26d04d603fc6a844058c42110431243ff89ee0ffc82841b792b630cc512417f9dc633e409f8e42804b06dc0bf8f7102fe36dc012414d889630b202bc59f091500960db827d02fe08d4714823b09823b7408e83490a0e04ac02b814d0a7a096c73b88c1113a215c3e280251b6212642cf89bc829b146428a871b1bda1654054858080af05fc0db827d046a38a428c851509823b7408a83490256015c12d855919860534626858514b6230442b8843085a233c1578ae6829b06dc13e812b02fe130408a85150a3208d4714805704b61564661905100321b3c2a985bd03521784095811d022a036465b814d080a251a02bcded066a151c02b86ce89830a0c0db44359912105a0dbc17f1b6e06dc21a808b1dba058a21ac1b71dba05fc11d85190a2a141c5e088a7025622ec1528203086906de0bf8db7036d10d670b8fad03ce22520dbc17f0a0e08d411d8e29098207ac04586f71a6205ec65c81b7085210d2260c23504762e1420b817f1c5204ac3bf8cad143213042798cbb0546229a260c5e10baa111c45385190a2a22ec6838a5705421b4c260855a9433105c283872b01f228645f38e171f5a2eac1b184cb1b612e1605d8b17882e424c6564435882e278470d8fa7176a079c1558434912b105c46e8e171f5a2eac44a8ebf055e25aa4b0c1e7108d225645c8bb9112913d66ac8961155e2bac1128ad8899310ec84e433591760af428484dd041e0cd4264435d83ce3d520bfc17f0a0e0d7464b445389ea0b6a1aec35d02fe105c22984e31f79114e0958fbd042e145470e443592ce2ee44f1435d82fe229c731808b02c63b740bf8507082e10d4515845309960d72229c45313c6) (q (ReplayFast.packedGroup 6 0x1d0c0608027017a059c711850b0ad602a463a800515de230208ac0a905ee009c08a81a9017a019c0d381a1074608720d4c16703522e2413b8e3f05ee388c0548c75000a32ec11e82a307dd06a60d481a3035a113408a80a902ce31d400282f7004e08041388d6f074509c60d6816705ee09c40b381ad000a115a138cf01047908061b18f8717c63cb20b3c0a905ee009c11d820102ce06e42f3895b0669059e100816709562d045194201847612ac0b3800501520bdc0b98043011a01841008f5116e63032100c167037f016c02e8e8a82e73f640dc4167847612ac00280a90a2a146417b8027043a059c0b985d50bce17846ae8f87066a1c6c7ce88be82e70bdc0548005043a08d47148743197605cc7c3848a82e7145428c85db0b9e251c7708d5d1d722bf410941678c3e059c6534005800a043e25582fe800b001408784a7170d043e00282f7021e06e42ee87cd047a129c3608011037e009c530903f1e0205cc63e80132102011400785d11782080439e8347057a33ec839822b04e20b02100c0a906c106fe2a7901b1c7e3e320b9c4a7078e14247c6854f1c7d043e00282f71b46012c062844d196a043c71f83b11d6a08f2087c54f04ee05fc6ed40638fb60e8c031821c800b043c17b85f71fda001411e8f011b52121c0c4904916f60804639410f821e02a47de410f85ee0bf469080a9021e344414085a7082d047624784951931043e0c483f2800b0bdc17e80a90b4e3fb46908b8708ea348c2fb8d03035a009c0c4811d0eaa10244968d1116520a045ff8c8d1922323c6398033082e15042768005099a043a08ec3db07e502a60b980a909422e1a054c2f7015204742fb8173035606b405e80c1004e06fc18b82f7015204742fb8173035a0c9458b431785ee02a408e85f702e606b4141417385ee02a408e83251a4217dc7f6823d1e0205cc1418e952096310c6408c9116f60c5c639445786922cbc6064325804e187c26d84e11c5d05ce05482f7023a17dc11e8f01209202a417b811d150e05cc53085f7047a3c041e38fed1b6e10a4192417385ee02a408e85f7047a3c047f680271b6e3a540b9809f08ae036c2348b2f04a5115e2fb8e9508522cbc192c4cb142505ce17b80a9023a17dc7f68e95047a3c042148a87099636dc1e38b2f1425047617b811d0152115c0b98cbb0e86388c19284e5042e0a9465e8e3f14122d7a22bc2f7015205cc11e8325023a139424f844d088e15dc504854f1c7e02c4744844d023a127c19285dd02e60bdc01384dd060e02a46db8cd909ca127c2bb8549141210a426e84cb042e2d94307851d165e27847d3887514390c960b9849f05ee009c08e84dd015215b411e82bd1aca13a48248c8f1baa2dea0dbc0e721661f0a0b9cdb705ee02a408e81731c4606dc10b862d09ca1574265889d0f8a215c80790590c490b0613d8a08836f127c17b811d015205cc2728db702ea2e1c2bb8a090a9603146918175069206dc4b14173817a030417b8027035a06ac0b981bf858205720b9c2331c52085c2238429017a030406280ab023a13942ae84cb05ee009c6db81730af218b42ff87c5113a21d442b41739b6e05cc19281bf10e226a455c9059156d06fe46e81bf0b4226945588a6d156a1c8429285bb0df10c966db8325037e0abc41188a311fa115c70243259b6e0944233832511a223bc47d8901104a3894452446795e63c1444189d101ce115e39a8290864b187422b82a90dda105c6658711064a38141488884864b26344e68aa7139105ce2338325055e2b645418ae71102271c0b98aed0c6e2baa233c8f7103a228477e88f4864b268c5568aab0f4a149456941bf8f9235c208ec11d0c3e02a417b849f004e136c18385f5089a0c940d581ad1d0a30fc2d18569043633d42c181bf1e823e2c7f984a4864b047405482f7004e0a54111c50104790476516849f05ee088c1928cbb0e863b1c0548027023a046413b842319c208f471f83ef8e263ad41d988c0864b127c7c18ec7004e2e2a111cf831d8e127c17b802717160314679849f09ce12ec25e84b905ee086c316822302ea28b2111cf8b117d02a617b80270a32145411185db0b9e02a480082958ad21c22111c2f701520bfc11180c10436013408e829485ff146c6f142958446030417b80a90a320a543a1804b022e0bfc46184e685ff136c3e38416852b0bdc2ea85e11e3602a42f085150a32009c3bc84e684470fbc17b851909b6230c01385150cb6146c05483250476166c384853d2132187c6c48189137a086c10b823504462cd4625422385fe125c5988b8317e62f6c0298ed30936119c048866f0cea1604355838d05c60a54111877518cd26f660e8c07092f125c4de43ef85ee02a480c84b9150a08ec28d832521322dcc1f742fd8c0a0bf23f9c0270fe50f0650289e70782280c3db8a009427287450d8a131de6212a5c5c5dd0ba2406c6d74b87818a030436040e183ca03825afc1b9047a2d7c11781eb0efd001624a80048fab239c56c82af15351dbe43589a1154a2a8c4dd88d48c9311e423a8a090fa9080601c8e93040118e673d86491d99181e0f38638860b0c143b741bd837a181a5c2c16f1af503765db826f004203721b3c3670c961b2c6e14b7d86ce370a2dbc52f0b6d2dde37681c31b7d26ee06785250e8d1cce21490088c0f0ccc39989bb0791) (ReplayFast.packedGroup 6 0xb4e2ab82d28c07317c2fb4037806e36722ffc5c11f5d111e17984468b8f188c2d78cdf14c5065605581948ac7033c05b816d119d13de0258cd087d3138c3b841d783ae07640ed881882e712ac505823b02e62a2c56188730c36141c2ff83e91fee1acc3888e65135505ce179804d023205ca1f4c23505e6009c28c8507128a0fa40c985c71fba158c11f81cf09ee2ebc5258a8b15862aec3b082a9158a2b047f188e08bff2a2c561887303ca186c2838e0b1355178e074873506d516e6019803d15fd00c61f680308b6f178c567861d152d06de0f38dfb036d16861418b111c7115ae27683931ba9156624e8a851936139a14fcc8506a22c9a0a3c147053d151e2e68d908a832794117450f85e60bdc48e4497857a12361078e1c88af128c563415f8256057a1f9c21b02c50e8e09583a302c90fc665e87ae87df324c595878518890f5e0c08d50862f3b6445d431387e60c4c17083ef11aa0e441f9831305c20c5c6a98a7d0c26253c1f4886b05be29ec4a484390dce34dc1eb43e987e60c4c17083ef11aa0c5c6a982df004e141c2558a7d1516184c26983f1147215fc1f4855d0e4a16821f4c2df004e0fcc18982e107de235453e83171aa6184c1f483f190d6145428c85071c3a080c2a343e985be0fc41f9831305c20c5c1f788d50956115c53e8a8b1aa6134c1418ded04fa3fac4a7855907d1115e767848d1bd90c4e1f882df0626354c69682df07e20c4c22b8d52862729a418982ab14710c4e24b8a7307de23342558a6914fa186c43183f305be39c453d894f1ada10e437389931a6e0c4a24bca6907de233453e83f105be143c24b8a388a1f0aac53444978692166c431848d1326124e26980cf1cba3b2c31a448d827e009c7638423093a3b6410b8de4881312ac6f143ef829e10241f7848d0956119e3b78a8a87df10246a982af07de0fcc2048d530aba253c24982ad14720b7c53e89a10a4a119c2878a7b0872125a287cd07040a410a24bcd6d0dce34dc189886a88cf29f453483f3129e04246a9849303ae0b7c54e857d08ce2a7c1028a7b087235c436a84d30599119e21984668927184c53e43ef85be053c1f983f1050609f407c824d091a29a4435816d14fa0fbc4d08f631b760b2a1f7c2df0b6629541f7448d87e60b842048d53055e29a2245c57108d71fcc4034409862e10241f8857105be111a233c5bb0b710fce49e83f105be29f42338d5307e62554310893d1b720abc44844678ae2111c22bc0270a32145432d862e888f0c94403440987e215c416f80270a32145465382a914723e7438443f39aa620b41f9894509a6416448643f3855628e441689390ef6404c37386ed1a6e1c441f989510afa1024292890c8813185c7e1836b091213342db43f3905a3b447e0890d040633fc2a143f193f6248417089ea87df078453d82df16de187c16f85f70852354c7ea86e71a6e0fbc157889105c223321f7ca7d05be17dc214886b05be0f5e18989a0862f27ec16f80270ae20c5c53d83d70fee329453e85070852146428a865b1dce132c6d8886a862f27ec2b882df062e0c944fd82df100d0c5e4fd857105be009c28c85150cb6169c30f89fb0ae20c5c1e98a9c862f0b7c53489fb0ae2101454f861f004e136c192827d18be1c6c214894f04b60c5a1ebc5bd0b7e27ec2b882df004e0d1e3848602862f1b6451c43139dfa35240558dba85cb072c0e8816085c7129c77542c18512143a159c039188e11bc6ea428189323512018c03108d509c60308355011908061a9903080ab123c1a780550c79078e2c685a68377019c7b141ab8e0e3b3209bcb3d18ae0d446544125893e2e2a05ec68b0d560b8a026c0bd02ce02a417b804d114e187c1ea804d017a229c30f816705ee04942df85f5089a276c05e804d05ee229c2b4856f024a11e42df8eab1c7e187c0b385f5085230fc6db8005004e2f243e490831a8e1bb466586e70dc2204c09b8365165e02ac1198efd1c9a14142848970826f04dc4f38de9140504de09b8de90353275415488a8826f277c15488b4824b02f402688a701520bdc2b7802703764222026c0a92116013467d81ab035202f408a800501521c7c0928ddb1c6e083c10a8eb9026d06ae05e800501520bdc00780c10356010c0448215178224bc84b8f5083570874107813786c6190c497404d817a059c00282f7026e0044060823d009a06ac68884470e260ed412941ab9c7e341c117847f1aad0136060800505ee013463e8bc1042a344414f4137817a04547348137000a02a46ba81ab187504de05e8417000a059c7348bab035204546db8e1705ee167c09b84d3184e2e6c6128fcf0ed228241f8838b16b230847478c108357111c6888d071fe504de2ce859f091a02f46db81e3079a00140c481fb1f3219dc33a8bab0d7a1aac269831305c60b9421b8d4705660abc375872b0db61b5c68383f9116604dc32b41a9817a36dc70b8167000a02a417b818918a63154604849303c6105c30a859d175607ec2978f3b0cea1b9c3558d370dea0b8c21a8fad057635220d2cdc51a9104564588ca3082d02f60028c4305ee02a40b380bd088e045413d8d11000a06a40d2821d0d1a3e4c25241a58312323c6408bad034a03c41f583d6834b12945bd8f51034a06ac034885c8353001417b80bd088e045413d8d110692129205ec11505ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc2a7827505da09bc010826b0bd63a6c77080630bbe17a42e981f717d219246d583b30dfa040605d825280c7018c259854f04ea1634176826f01fa1aec10b908880c709d4031848481db10e461140638a9e09d40cf85eb02020ffc1ef8129094e127c23a848700c6220414d829d0bbe17a42e982f705da3b8413780ed0042006c52682370a92053c0b081ef02fe063c611880b06120f8a0c7cb6d06962e9c0c786568a932d0410e40638bd2050c11b860d0202153c13a819f0bd6177c2e983ff093e0f7c09482ed04de004c010801b00c629341d986fd1416181c58941018b2e220471a827519f61cac2f5854f02020f842fd83bd0ba6177c46480191eee17a42bb84a71b8112ce13a848585da39f21ffc54f04ea15da0a1c23704ea17ac2a781f7094e0bb4137826b1d36004c010857719b2050c1d843a3892a323a174c4e512f9050e2ef85d317d2160c3d8405f85ee017a031c54f03ee120478a84a70a11017e026854f00be15d4031826b04de050c7708d0a82ff0e1c1c18b2e82f32f8c606406382f238a402f849f009a153c0fb81eb05d203e40bf8117013e018a174c233101903060428fa480bf068c02f844d0d220ba402680c114c22f04042405f8346017c34881b885eb3334809405f8346153c02f8576836f033c0db405f8a9e017c026417b8b9e176c17a860f0a3a17a42f38507034636dc11d80050a36059c7fa817b197607ac1ff802902e6287450d89fb1e6a105a17ac5e9004e179c0d1854904761c6c0b38ff50ed9068e0d185e9004e173c2b8861f05ea20f45ab42f5834617a401385690c1a12cc84441a385ee068a0daccd900263b0a0d9c00f0032006c1d18eb8834706d40d181b3009a29840428758834706d4013856f009a08f40f58111022e0bd432d8e23045a068c1d141b5836a06b471182f5815242220dac1b505d3009c4a6804c836b013406280c080bf04640f582f51c46426c0da82e91ac2026c6958041090a017c15246e59ac2426c37248818bbe174c30741b3978217ac0d948738ada15d42844871808a336241eccf5169d0b263ed82c8835f06bc17e405d80ba38e23fccbe71d191fbe3f78e9c8f87127c80d82bc8c5b18b471c47878bd21e1c01384b28f0f115c2e78cf48f0b3b8413b854f0c660bbc3c2462d80ba016c31646c789da1252159c59f056504360868da50d8d190e255822b047906860d08bd081831e3406086428e8f256c2b884f31dcd1b960da808487bb0b3462041b1962601d41ee832280eb2c4c03a8c6280ab2cfc02a8c6c82cb04ac0b2418784363d420afc12b022e05643e140858256021403f87c2827b04646ad813d1a9607ac178815f036100760c388a1003a268c1548973130e163431745a98c9a197c0cb42078e12353a0c3c9c5030e007441e820720261bb438889730c3e111c2b885070a3214542d484cb0a690f2e2c5862e867b0bc40ba432d81160d8200ec32d067a228400e808b040e38ac4b9433d938e0abc4d1432d803a268c4e382af055622844b98987011639c466289c30276265c68c413b85e63d6471e82eb15b500764e3883d135a00744dc80d1027622843a389c482770cb44e3813b13590cb600e89ad138e268c4dc883d138a134c1968d35138201bc79241878722270a00ec9ad138e007409dc9c3138a134c41e86151c961bb438889a3055e346480785350556228416f855d0a0e261c4b982fd15b63dc44cb401d938a268c4e38207055e228415581ef12e6261c09f878702763e94341811b022603643cf83cb041a051c00e833d04ae09dc1398405030d0f2e08d82070226036458880a507cd04ee4e389ad055e22844b982ab130e1e1c09f81ef040e021403f87f9027604643e180d91fd2090a09dc2af114201fc04282ab130e25cc2698911027e081c0b0813b162203647cf87b5132e0f2c28e86e48f0f1e1c7928f4b1da2341c13981190432265c770880e90c722c415489dc892b12546e947e383fe1f8a3b7c51b1fc9181e10a8de50119069e706860683432d341cc8bd880d3068459d81a700d118ce13b8cd6869b29041a6876f0c6520ae0ef8db48e8f148c3a3442d885a35e2403c04319ad1fde10b90628fe7170c5e347df83b2076c43547c98ada15d415e47c78e0a2c223e1c1eb0fbd1ebe0b1808516111e961898b98894722bc0848a1483e7128c0f9854f057a173c2ed8d5c8c8704ac5ea43958692190a1c4c39518ee0e2464a478599ae391c6ed477d9bf2039a360c4a10d811dd6013861f14920c9429d87088e9b12cc3a6477185da29923b0cc090ed23092380c07f010a0602367c6cf148a231415588d88d9f297c47c45858d9e161447841d783ae20ac380471f873e1c7a24dc07f010a00aa01dc49b007607f433987070ec11dbe2778dd48ec30e6476647558ba217746ae45af9e3616ba0c8c191173a2d240c98bbe83231d540c8818d17191d565ae818f18511d0e63c8c9d07262e0a392c52504951c86179823c8e3f2fac360801100263372001c49500051b660aa88888d573dbc06344478ae2111a1ebc02707ad12de27e84b68d1b0a4c756468b88662e120bfc11902fd17fe31085fe82e7146c0b94271808a09c216ac17d05a918de3e184510f9103fe07f89368c5b069c3be435d83d20d72314c49f1a2507d60fa8b0c8907120c3144623804e35f22abc4991879) (q (ReplayFast.packedGroup 6 0x2c6c506843d123d066e08282dd03360944494830b887a2892128c1050616094418a86b50cc624a40ce8d85016e219218ac2fb1b9a2e82185ca6d128226942b1886e83370b7418a8437033635fc48e419b844a10dc185816d1b0231fc0cd430b90be263c1858a6e862b0b7427a88dd062a0e5c1128ae314d50e5e6bf893e862b10ec68c893e85bb0f8c50d808705ba10e450a42dd9afe286a043ca9b154a3cbc534405580860874057804b008e003c1098f791d46131418a84051c36229c3b689e1029e045c04382df0472176402a83e31b0e27ea02ac437072e3aec02a4087815e0c54202804b0086003c10e8213008e0b740434405802a00440078b1116760e0e42b847511821f14445877311390b7623d8cf9085a0b7461b8e3f046a113c37e88c6810f010c10e800f0426131423d84791d463de4057804b008e00442a08e210686021c6f68b1313b10c56021821d001e084c262847b08f23a8c7bc8203015e012c0238013002216e42a083831c420d0c04390990c4210146f685511c360c544ec438388f2010c025804700220b7c11c86290eda0d7c2ff85d913b20e0c37e834c8c530054008800f16222cec42b84750d9e23043e2888b0a4a033c125843d0eba1a5a2dcc6210b8605da27dc4db088e0bcc2dc44218c5a25ba128c1db03d207941288117105d0ff628a85190cb50dfe1898fce815f02bc1fe85710096010c02380150022003c2f0861f0346048c7f189e30b82108426d86290b460ba42c1837e8843087424e907f08410ff60578043001e0ff410e849d20fe353c210ca4704250ff602580430bc215c40d181231fc615a40238015001e136c31482e90e1213f42c184fb047a0ff416f85eb1f161e6421085548bc313941b140af8b5a138426d84f115522964021804b002a003c30f80af088e02a41e985f10246223416f8fe31b1517567f181228b9f3e7438d45b9837e230a16bc22b05ad16863da8b10882b187c20a860e8a7713c40e98d4e80bb056402e452d8346048a046c08d1a0a057c07b8126893b162484441d389b618a2052ce5b014a074a246c55b07c5122e179848a890718bc30f857105e6182425c866c86ff2cbc389837f16c10f0e0c983e2871f3a5c3d0430986121e121c6c37307850bfe089841680131a6c33d828719ce002425841e382c6009c3bb80410fa506062cf8f38810f173c24640818102021c0c041bf837e146428a823b004a146c2f680270bc217542f3838d0e5a229c2cd895b0cb63c6c10d82ff0fce1c2429689db0b7214f439583bd03c50e360df804d0476009428d85ed004e3b7c319895b071e222c4608857016e2bea0f1cc47071a312a0dfc5190a2a00942f680270bc2179c3bc88be804b17b42f085d50bce078c36985590906009410e8f9d1aba19b2012c483004a17b42f381e30da6009c6b785a1037e0a0a241c0250bda179c0f186d3009a146c2838253125e3eb4241806f082e2eac64184d30a6a1cd43d44483804a17b42f381e30da624bc7d68559086a08740678203082e18d45d541e3804a013411d85ed004e17842ea85e70a0e166c0f18be90b1a14ec3a686bb093a085c10d851d165a39d429e84831f3a3b44735812303ae32c439588f313f21c5c508472b988e3eaa012c5e7004a1fdc0f140258a32009428a868c804b00942ac85e70669009628d85ed0bce009435dc4e503c50d2e1a58a0c8caf0d743f489408c6717842ea8f1b093a139c2f680270bce2aa4057462d8ca2404a174c7870ad23b3a120c2f305d108665768aad14ba0abc47b8a2708e608645748e712032139c10b821b1ae6379471882731db1086652e8aed155a0abc47b813f144e21fc0f28617003a033c3168adb1bca2a0410182191f4a257c170816d1fee090435785fd1bad18b65768a5d155a0abc47b8473144e1814304862d2002406468c82df1db118b65768aad055e23dc52e8a27027e022c7d2895f0c6618b4324c2df1a3118ce12b8a8105c23462316caad15da0abc47b84e515da21fc55681e5099618b47388d9115d215e4513827d0aba2d52316c4e514b917ee39a882a8bc7211c503896b20b228122a4c1e516950d3e1a78bb0883718842f3845c8647022c37b41b18bf6152203ac1b1162601d4191832117d6106c00984771ea5176e0f385e287332d0c5cf8399176512362ed860e88e704ac2398479091918967af8afc8713168c27f87c286970d2c1c4888e8bf722f41578a348a9328f453843ed990232441f68bac896704cc7a244858ba217743074147841a051a23ac625112e2602205c61f03460f4a1f1c93d07c60aac15789331122248423a8955081625144ab882d07c6243426981e5019e18d45a5820305be11f41894475905a255c68c901305be0c4c3738e3d1a6e087c6a4890c87c724f423a8957105a1dec7278d1905be0f8c189447592aa25644ab882d090a25142728fe3112211d449e4485921a3f8c4488079127a397426584758552337c499440b855639c449943e38ca224321ddc4cb16b50e3e6a18e3887130424456434b8212247a1a1c4ab04790c266d1804b089a18ca14ecacb1e9909d673985ac83ef0f240e8840a82930d0c1dd81490fdd067e3c6862d1d3d063e1c4838e82ff07bc3cf41438aee1634174908880c717a40a1854f04ea0bb413780fd04d6018c0bf860d054a0854174836282ff) (ReplayFast.packedGroup 6 0xbe6568801c82ff1bdc68e817e857f150c6598248838703bc0e1866a836702844a6410399c60f7c08140c19b6e28141788db701422f0453080c114090656064819514c106be29286950e22352417c8fc282bf1eec058411989ca349a08bcc0f1631008601082be82232b2c22a40dd9412388206cc34d0549028605080a90256068c2d383fd035d02860888117023236dc0f5812b036601bc045807f00ba11a40af87050142032406c8e291bbe03747d38e1b13c2066c3e081e701d2332c3768f4d08aa10ac55940dd80fe085404586071ae6164406e41b39972125c054811903d61bdc0d98d3113b2210c7c94497815200141b1448d9f4e27840cd9059072911ae1ba83ae885b3e9c4f0819b072a149443a44278ec22d621f2cc4d15ee0f9220ec52d141104ee09d8ada880b16242d742938526125a16bc5cb05ad017e0bd805e8803333c15e43ef870e278a19ac5ad06690c5e013831685d7294c4be423f847e16542c882ea869f188c040c0810ded04ee2ca813a8597007406785fb1cc9038603780e082a31d9445782f3059605442b884470a3213ec3a342cb915e013416583ef06250b2e1a788af05e60b2c0b988e7009a0f8c10288e9086605bc40d88ed11aa186c6e78d090d5e02ac69b823d043e352444f42cb91de01341f188d511da100446682cb20bd100645783ef91820e5e1798f9d1ee608fc2ca82ea869f23ac45782f31036013446a88ed0ece3464189862d113d0b2e359871111da3fe444f41518956054445782f308d505462b888ae81eb012c07a403d8596139401e840902a225720f0c47909fe19a20a8c571007b0e5c1a78da3094e0b2c01e83ef02c500f61a78397080a368c16583490b3632345d689db007a337c67d88af142e286c50e8f391c2a07840a884ad080110165ad81b487df0d54817439789ca0b2a1a7c34f00961b042d6434f869e22bc0b18e670b590d3e2d68e8111950b2e742903f0b590b161a78ba4837306e4246414d829a2f42104c387181906c60678074833b19446d34075a0b2404c26580750dcd02be06781e50c363fdc5a586af099601d669b87a704390156292864b0ca634dc38a87250a72080c3cb4015802a045c0264029940e332445c4015815e041400a8011001e01d40ce8b1103ae00a4460885708ea1b3c4458e970362033c21e80e702da16a2014c19d00aa096c014405580aa085c0ce8075015e012c02382a10b2a0b141798183046a0822162c2170542165418982f304fa40f41a48fce8053004c02a82171da2338c0078015002206745888075015e09347708273072e0a940e68029058a2a8c56f82af11d90b16023804b015e0154007801500220674588807500520c4c1f7823d043e0f8c0eb82cb1b9a1abc35382c514fe0abc46643ef8956156465087d48053012c02380110052012c02383ee8597012c023801105960c4c01483ef847a082675a8b2e805312ac2ac820900510b2e021804b008e004400782cb095615647358ca1157d0b2e11e821f1d6a3844213839b153e0f8c4358a69134205bc2dd82ca872f181430485950cd9067603a8055042e048c0ce8de5069b35cc2c88ee2833b015426580af020a386c7d3819b069a0b7c0ce83958f9e281a0cec0cf0a9224744fd81d9087a02dc330819c869b02bc02a807503363e9c265804700220d344ec84ab068638847088a0914aa278482c87cf0bc50d36057819b1f4e033c03a80550086012c023801106923b1c1178e210306141c20b84bb0fd60c4c7a185250c261cdc48c82ab123901d61768074810f0d24446407580aa085c26580af0096011c03a834d0236021c1ca823516450e561a181831d9e11cc216434d8246075c23e885708ea1f1474b80cf01ce192c3298d370e2a352429a82f9843e28a2043c07500aa085c05780470236021c6f284730c0a18243068591169e19b20c1c23d06864062043c4cb1f4e066c043821f06863b3c2164087810e060c16ec1d91239066e4b58fa9082d060e0678087123a02dc503877d1a91021e17c868f0f9d01d602a8217015e011c00a8087024601d4505864309c638744634075815e015410b808702460d2410b80750c0a37944634087802a00440078b1108fa230203acecf145a170c78d866c80ab010c025800f043a01541078183010e01d408d8e711e4a0e545054075801e00540088183015e094c59d807500aa066c1898043043a083c0258047005a005400885cf1c421afc128c4e90929066e0c180af04a601d4021821d00aa083c7ce823f05d63dca043c18300aa02bc021804b020a0054008800f0336094c56e8b3b010e1d6c22780b9166e308a043c3e306263464043419b8236060c021804b06c63e1c505418380aa066c128804b008e2f8c09f81170236010c10e820f0096005428c80250a2a060c3128a2b1cb20fba128c055033601d4021821d041e012c02380150c42094411e820501622cba128c0250306180a0cdc0750086087402a820f0096011c00a804d0246173c7e4823d009a048c7ce8d65165d01d6118823905be015405780430096011c008800f05da0bcc17b8123033639c4792884300ea0d34505407585be0414128807516263dec48f81db05f61ad4331819d1b0a02dc430407584a2048c79282df00ea2c6c16e893a80eb2cbc20e807513f10b7658d8a67133e158c43442518852))) (q (ReplayFast.packedGroup 6 0x86c01080f70b4a04ac26d800300da33d41c482071abe41d4032406d8006008407b812b1a3a169430584bf00da0f2c7c0406d8c161694050812b093e14a42b3840d0e4e0f9a001c0f700da085c8318cbd046608dc3cc8e2d05d2000a094c49f09b604ac68940f78042127c10b806d046604ac76384e708ae224c70e84b9097632f47198e2d000501b624f802100da12ec17484e70436058c050812b01ee41d4421872706e209e411140f7893e01b401084bb09ce086c0b1812b079638b2036c3f300da00842eb821b05d2085c7c58bd1169a1da45ec406d8042080c095849f0436058c37b85d701423e2c1c8806d1d8e3d9c70e858f05d232f47168893024a355438983b502520c4c2aa406d84363474095806d0b060f22036c21b02c6168c2d280210bae0e447c586f70256127c17484db00da03dc5b083ae81ef1e6471680a10bae04ac39d84ff03c22cbc4018431184501b626d849f060d0086095849f0176139407b835306ae368c02586f71a3a1a44133823305d2137410b8d730042127c183838d052d008668e812b093e163c010822d00d90a5e7169087052d0e3683483c4852f12dc76d83b10bba2254092426781ee0d4c05d8da306ae099c230849f09ca1a4410b8d731a3a012c09584cb052e02fc036811309190a5e17484cb047a09e4246426781ee17ac680834281ef02ec07b8277052e02841a482e90646133c133838d084e37bc1c38fce884f02745808fce871b0ba4050834904121fec7d0831284cf03dc05d82770646133c095849f09ba0c1c2b683e9052e0284133821b1a3a0c8c174823d20d213f41e3880909f20c4a133c2e9052e0d2421340f7852e139405d80a10256127c26580f705d2086c26e83070d2228246aa8af9071a08f41338dcb1c410e3668e80a1161607bc24640f78176028407b42978176028413c829701ef1bdc07b8762852f139424f83ff042e35cc05d85eb0bbe358c13c84cb085a139405d8279014208dc2f58e790252177c6b185e9076a02e2001cbff17e232046478003182907461c683e88397148c14b415d83a2072c0548713042e08dc0ae8e23054a0e0a2c8cb71031d120e14d8c0a829b085c166814d1891105629282978c2614e20a6cb1517a22ff40198287052e0532205c2ed1c3d0c5e2c18880835f02ac0d74219955216ac27884151ad5038621d8bee812f2ab443f809715d2187407086b50dde392a070c0e10b22257c43f812b1fee0b845408a27088e15c410c851509261c2204bc0e1144e025c0708483062d0f2e1e58b5b09ca102a2c8c563144d03860708a2682af079c3438b7702ad15ce50f8d10862f04ac10ccc7505e61d1a070c56312be2bb410c8a5d055e185c47b887f003a033c7ac847303ca04ac179813b0e362a04170816d1fee1ad435786630ca634dc35380e115c20c5c10182450496087c2fe823d1bae02ac71184291c110c5e2398de51da235cc3c1821d062e09340458e8d0f26345c57240e1819e15cc69f821f040608f410e80ab01c1158e17881e30099156649489230856249a27bc741014213da2a8c0611499122e25083531fe10d1e0d1812b09160d1c17b8ca4868f16fc2de83468917122c2f681bf04760f560508776864b187c19283d48917068c30f82f701520f52205c61f0f3241d420583d316b615342b781d30a123f34788872702c502f605e8b748597122c0a88a9b0aa2156435a86ef05962b5443d901315ad0b2e1658abd1ce207bc7f089608ab321ec0f28dcd15ad15461658abd0916054404587ff05be06cc1898a15016a04ec4b0448b95360b2c55e84ab055e28542458ad88597285400e8551059636dc56b8ad909a62a6c43d81e516960c4c1cb8960859715447f18151142a2a6c43d807915ae186c00e82cb1cba141c2658c748aa321ec56a855102a22a6c03c87c10039154656b8ad510f6154456c84d320b200722a8ca9b15ae2b5443d81e71e7634642a881a31ee228522a8c2df10020c4c328801c8a9312ac05f83b08a5b3a3437b85e489f702840b141e3814207ac6b481e285d312ac17444ad8b3a12b470a44f38e32045216ac4ab0ab101562a48a5b09e629744b082d5155e1b3c42d854914b636dc49a81d9003a0154067852500de022c3a288e485ab152452d82d500de13cc29642d58a92296c2798a5d10b6152452d8db7126a07644b087a90c96332c69b86b320be373427d8e1b05e62974367885b0256170c757801d0a5a126c06785250492087c16a45498a921b3c52e885b0116239403781e7003a033c29280e90e8a332c55786ed04a9065621481948a93216c52e81b1003914b642d801d019e25842a48a5b0aa2297430c852c8aa31b3c42d812b1c3602dc71589348a93258452e805590b636dc49a80b703b2007406780e700aa184c30d8aae8a83015470245358c36033c296c055216913ee6ac82ab147513d6095813d01420bc40f5807f05ca35a43d744f39caa1b3a262c6b5015e194c6ec449385ce1f9216ec47708f6187c17988590c0602d40df40c1872a3e9c29284d3019e124c2ed874501820b721dcc5230c320ee224bd0551da639845d1426388fe098c11744538142356a103c5c50b92081a13fcec304fd029605283ae84d737b413542db85b630142294469804e181425c87c309e50ff625c9018869b03e435880a1024d0a76055806f0539) (q (ReplayFast.packedGroup 6 0x22c10e814f0692044c7de836106463a8c46b82851eb23cfc11680a70526121c18c82b106261a8c3528c8d0e861bfc38e8ce882333ec409140f38956012c3608ac906a60d5c1a4821701e63ec40e840f3829e3e8a05cc0a10099015e621801f0bae012c02b8edf1fd60ea41cf8d2719c20e1c7de8335090e02e40fd8b350cde19cc23780f30d8a1c1c248904b170231dc207836e81e72cd429f8b79166a00e4237853f092a321a05ccc9d1706306c63c405795ee175c2fb401f988600042eb8c911a4e3ef42d6841704e6155c5ff4001800208542558c430002015c13c806317fe13dc640821706c22ca4646803303fe19bc34d801e80af000410b8c8d191e1224594834919223ef401982811c2a19d438585f8803f03cc1428ea280133a8c75340019886000405c804b191a2f5c64884a70bae09e427b82c719022ffc143801f01e6319434e835519b60db459440019886012c00082730699000611b8c43017200240008039169a2d445bf828719da19f42584009893202e40fe86710c5600246008bc516a2015c1a48feb15ee0e1c1598c02801312640fe866f017232340048bd68173128405c827904e6399c5eb8b2919222ffc14082870cde19ec225820118c902e60f080a1009604644368127091602e20f0c4f700962f5c64080031cce324459482810cde1a6c3a58d1a83a33a5456481228397098c6fb826e836b388c151418f9b861b346d340fb9c2e00a418f84350ee63eb2075c25d0b863abc24d40c18b860bcc001821d0406091c10f8d9a817303ec6328bff1902007c5eb402b843600ac1798334805702e410d807f00563fac25480ea8057086c03f812b005602fc58883348057010c03f80b905fa181c10d85ad02b2056c050806f025608f438287c70fb600ac58881cf05fe355440788f30182066a075c5f702b2056c02180a1025629e411e87050f8e1f6c07581cf186e200c31087ca8173086c11c85190a36145411d8235066a010c03f83d7042a04ac0ac8da11cfe02842d0827d12861e5467583910171057e3e880b7126224ea05cc44f017231345b5415d8c3e08620a2c1770056011410e40f79c5a0f7c13e40278c1e12fc2124023923a222415489188043186c067854080070084174821b004613741c3849f004e085c0018144804703dc174802102ba0ed4095821b0046127c013821700063b1c27384bb1f1622fc0618bfa82bb009c010838705d2086c24f82170006057426e8145825605146478b290f9200cc128415d82ba03dc01082e90046009c0018ec7200e28b444985d707621f342ad838511161d6c710415d804e03dc1748023042e000c054815d1d8e401c51688930bae38842ad847d11150576013848b004241ec0958023093e132c18d81d10ada035c24640f780420ba407b8d01073e04966478b7b0ad631ca07bc49f0ba2009c2ee900106920824010c0210ba2177478d849f004e40042f5812b0436085c001804d01ee368c0a2815d1182054477b812482bb04ac01085d10bba3c6c24f8003004e085c80080f7028a1f2468085eb05d241240a6c5030479051645381431412063a07bc003004e127c10b82e9004217ac2e885dd20020d24026821b06b60cac07b814500462f8c6f78ec51d8612920a2c25311823bdc1bf402185d2086c0138217000605347638349009a051457782531182008477b827906fd0516001821b05d201340118da3004240ac6ee40f78256086c01382170006132c768814501ed0536174812b0436127c01382170006053458e846902ba094c46081511ee634ec77088ca82bb0ba4095814d163a11a4011802702ba0e040e58713091607dc11e81b502bd072e0ae82e9000601341278aee82bb0ba4095814d163a000c026902d0046009c0e58def018e01240ae83c70b21072e1749048829b127c013821700060ffc44984dd029907160e286970e490516013849f028a0d6c7638f670b2607da0a2c4bb0666139a092c3131009008e09282e90006008c013849f028a0ffc2ef85d31e36085c0a6847f048105160e58011028a086c092835b0d8202fc2a481d3814e08f20e5c1450022086c092835b0d823c74011849f074e34042e885dd0bd63c6c11e822d0801049601382e9093e3d9c7638003043605140118011200a3e2c0928aef1e5a0eb404e83b4835b17041bc4145804e127c25d81450006008c1108217057a063e2a7814d9a761f244534145804e006415a8e870656000c26580f78b0a215c3e2852301a23bec69786d10d96227432a870d039614e4308861b08ba378446f81d708920e3c07340278ae2009a057c2f10479009e013821b119604ac0e980af09b6085c27282e90b461694001849f0bae048c75c877f083a1c245b2854d0a9e03dc11e82650a96120437e83b313b503de09584db043613940628c51035a05141ec834519a6063c043814c815f04ac07b40278346009c00180af09b6168c24f84cb1f2204ac1be851d15a502be09584e500060d1c2b88295083a2d8c5d6406d8b060df2013c003004e01b416f821b11fa236c41180af114501b62f59008804f01b42b881e105d2000c0138501210a3f8480481c70852383c11e80ab115622243a488a8804f009c14a41e18006085c272849f1fc207243de8571210503de280829480db000c2b888b680cb22dc08489288043232c0a8400387e6) (ReplayFast.packedGroup 6 0x15bc036417585ee05d2111c0a1101907260e48d2883e7088c0e4cdb70151071607c83f0838302a440441878c160ca2046c043011905260a4833e82f7061c7c54173816e05065bd8dfd1885049e146828f038901e6084807881fb0bd4859402b8fd20d741208656802702a40e480131cae161c2c4828a802700ac255821700260ff415082d508c2229a015c1c9066900960018362802700940098f950056085c19a402b815200ac012801304da154c7ca8e57114d00ae012801304da154c23b847f08f63e541348d15028202a42558e5703de4064296821d05d211dc11a823905b5004e28d8013042e00ac009801b004a171c07c80fd0956049c0b188a6802712ac0098fff004a345407c80fd0956049c10e80030e32058c0d74127815237245a04025895602a40938cdf02f600940f781ed038207cc11a82391bc633940b941f38a9e07cc23c828a804b02a43108024838302a431081c1004b009423141c181520724768812719be07bc01281c08393106c054417b8152188442a8513052a05ec0e481f3054907061ef83e5022905ee0938cdf08ba37846dc843f074e048c68884f2824f049c80c83fd097a0a940e482d508bd05ce09184f282cf1e3c80940a98a3600ae0bd85150a3200ac30f8308805708ec2048239005602a416a81c0805712ac204817b0a0e0cd47de802b043a3e1c101817310f216dc75f89b2805712ac28c817b04720cd41418515042a01740158bcb02ce0e0a0bdc4ab0476378c0bd85e90bce07065bd8b73182a0f0c64541b78e4607045f740658c6e1f5c0328f0905f2115430e86ed1a3206dc665818d0db21ae219ec31b09810ce679388d304a10bae0678666825715a42b785eb025601b41758b05162509060f2882e825704ac1204175825605d218bc12b062d072e09581ca80db04ac03643378256126a040c12b01010cb609587c8865304ac29d431f82560d3a184c12b0ef10c1e0958c50836704ac0d942ff825621ca177c12b167501a6095806885d304ac38042dd82560fa2168c12b0a8d0b1e0958b10858b04ac19b42bd8256108a159c12b19d505060958140855304ac67842a7825619a2151c12b14ad0a5e09585cc852b04ac28b429382561cea145c12b0e350a260958678850f04ac33242818256136213cc12b067109d6095865a84df04ac2c142678256142a132c12b0a11098e095830684a304ac15e42418b062a1a08cc047023108be17e82a4833b0b4461b4175836601320aec15d02ea28442b882f305ba1dd4795415d82ea3f8c0ba815d152905d604b822f12962a544718175159a36340ce4175845e252c54a81751caa2b0a117c021009a07ac050813f02c1088e71f82ef00be17da0b9c17309562a5411d821511c638640ba894a83ff000c10e41b59ede08ba0d7c86313fd069e05086e4832b27847d3819b06ba069a0aeca11025606545618347129605741708a7502e61fca0aecacd1afe10a42b8815c832b2b340ca83471295065630e8877016e10ec0ca8bee82eb05d4170819d942229d409d8020832b033c4d841759ef621dc05b8df11361057e05b87b8828b07940678144818309dc0da407588a216dc01087e1133e25b468c883b027e0b7c03a80a108a602140ba806f032901d64cf890b05c20e5c4c8402180ea22fc4ec802109ea24c2010c19d117e1f4403a81e513b2090401085b7080e35fc22c82e10dda07fc52880eb044606bc29a402184820624060819d00ea22fc3e889d908922b140af8a511ef6290c0ff80eb0042088a120c2f313b103060ce8075117e030416f8d7f08c2101a060c075117e276419e8931033a1f440608ac50482294420387730445090645f89d9067a2b140af807512621f445288f7b148607fc11182410815030645f8e5500ea22fc4ec833d126206743e881e50b6e101c6bf845905c21b9c3b781ff1a6e294407582230a4a03020cec07513b222fc214819d067a24c20cec251033a2b12128c43d00a90676128819d080d094672a88be8447260c4d9407580ea267a0cec43900a901d654a89d9117e13d445f89d900ea299c173819c80eb1f4454b861312762764179824100aa1f440678525152e184c51f857f044624ec0b6824f0b762a44102840708720da40378074849f033c39887390d320a2c2a1419d952e04ac4ec8a950c2628fc3e880eb036624ec4cf85250482067406080550d261a5c36d86ef17da2a4c7928205151e1e4454842418a0e41840b9419d933e1f642fb877108520672075c12b0e0203ac6aa419d833a101a111c1d903ca24ea110c0b7063d07e61a48b2100ae0b1457f40399da607e482a803916d1081e13e85d704f505162628ff6825f04ac0a240f381e6139409740f3825e16b483f8d01094e081c02580f30652022c1968d1d078e022c10e82198512365a103c0bb025f04bc2d685d7094e0c9c0b1412f894240c40b18e6704e904b61878056801b04b4097800c84030bc41ea41ff94ce29dc1558a3683ef0fd458c41e19da20f7c71b8ce280cb019451241d18a323f220a1c143054d055e5898d4f1f01049e66f858d0006395a03cc07902ad03ce0258308818f310c00f805709560bf42fb80f3182a00142d38429150e012c08c8127015608cc1d58e9d018e0f5c7de8391204625944188751137e18445f7412781e60cd425580f3182a0d0c02580050232)))) (q (q (ReplayFast.packedGroup 6 0x42147848123175900de5038847140a25ac01b89fb0ee6025201bc037029a27fa04ac50f01d900de04389f8806b00d44fc8417140e211c4b580cf0a4a3fe44dd87151156194c0aa891d03b23f140738a05016e05ba01aca07082e184c4fe8847069200d445581df055a05cc50281bd140215f44b580cf0a4a061c732841509a213340bb80e900e200dc0a186930d2a1b6c3008e4909be13ac2a2832e806f033c099857d03be00dc1b684df0cfe1b7436f86db19aa1a5417586f90492025427582c3044d05de32781770c95061e387870d02ef1b6c69b817682e7105c01a88ab055a229c1a48f230dd61b9c36d8d3702e628040bbc4df006e050e5038143108d05ce50388471da2080c0a14035882e281c309884712d614941c88a052026416437384d1099a34dc01a4143a02a25aa01ac34913fe055448e8a050872281c42381d91f7214ac79d86eb0dae053c3d1896b0286033c392824906d202cc05680530b6201f401a81070c761b5418283f682df39544fd41559b6e05520afc3110281055e4238a03140e27ec4fe8b7d0d961b9c77a8a050da219546db815f1239050e502884712d6050c77e415582aa01bc27d4155940e28144238167019e25aa0a6c0a901da008c30f84e505da149c54683c0828710e44ff4139810e105a079c0230c3e3ca2043c0ed05e604e404380230c3e16ac2c3858d0b5a004c1e98349068e048c0a18349068e048c74281af0046424a043c06f0046187c00984f10bde0f4c1a4834701e6021a09cc0230026187c27885ef027203cc2d683d306920d1c10d808782c61c9c04341398046187c2d585870b1a16b400983d306920d1c09181390287149c1ed83ed035d04e6091834904363a140fb81ae82570c440b941298046187c29382ca82230bcc07640ef85ee03b6011861f064a13c405484ab0be63f8c0df40238006008a036c4a307c500ae21e875c804701b4015802316b6365c0ff4023804600ac2b883611f2601e60b188cb115901b6137802b0c3e353c24e8be90d1207fa011c187005615c40d1812303fe008c7fe80a90e4e187c2fa80631b2605da032c713037100ae00180230ae2004c8448e23046e15c42b7908904ea13a40d1802b064e3a84045902f02460e1c5a28013074500ae2b880230026353c03c81a320121c4c1da83e300ca00ac7a880ed1581019600983b50e260f8c045812309462eb2015c61f0e7a3c4c847806c8047008c2f58c148047008c001907e804715bc2e8861f0bd615c409480ef0ba2187c307858b0af233d45f485e700f215c40d1855d1cfa2494015806513e6008c4098f430c32404c3738111177a2eec5cb82690a5e279c15b86f4822304241208f0680cb00ac2b885d10c3e183c2c581a30ade162467a8be90ad211240328111043a2d9c7518b1311e50446190814303fd01962248313088210a40378f430046204c3d4864b19961b843598f9720be06a2015cfe30ae21744077816300de187c307858b03462fa42148079005627cc032891d108e2ed42218313016e0442077c5d10c3e33d45f485eb0ae2068c09181c50e4e03cc07782d9025615c42e8861f0c1e162c0d18be9038a17ac09180ef05b22494082842900f2056c70980c9029a27cc032802b123a275c42389e7176a04e40b684430c620c4c32e819680cb019403c414d8ae2068c2ea412b86c6174430f860f0b16162467a85e70ae2068c479812b02ad03be0e381cd039e058470986f681cb194422c407980f215a42b785710346187c491884d13fe039416f82e113da04a413280131442025c2fa842901de390410282cb14460d9c0af412997d2183c3d9822b04e903be51287ad109a0074433809681cb15c44ff81a31246076c42680790ad215bc30f80e50152289404b82251ace373c1658429085e1ad435786b30bea288c3568d370e2203bc30783170a3a288438b836b003a370c244876b1a9103be2c5837704e903962b880e51446110480440e58ae2068c491816f13fe213404b8dcf0d6a198c3998e5f0596390407289ec80f315c42e8807920122892072c2e102da397c83d82ca80f315c44ff81a31246170c4f682e10b82288c426842f1acd019607785711a32068c12a8079124a019437586d70db607a4228891b0f6e249c2e082df0ae2068c2ae80a90c3e17d421480f307f6110c189831111e61e7448c8df306563d74094875280cb03bc0d1857103d2346403c892512361edc493845101520b7c30f85c10bea110c21480e5015601940d1831305be187c2fa80f3080a2cbc0a6829281cb04140d18571029609543768ccb01ca01bc0aa8163048103be2b88d19034601e449282550dce1b846c680ef0b66170434589f081df068c2b88d1900f224940a580ef048209543768ccb05be157422880a90c3e17d41348105031a0394037816284d3363421c814b04aa1bac36b8d190c3a0fe40db83cf016e27c4221831281df10e430e8133021203bc0db80df031633f20a5c8291b1a2112032c5710346019203ccd190ae2068c0f4861f0b1601e4307851d1e860eec569407984aa1bb466586e70dc234642b881a308a216cc2e0827911e601e4414891b0ab2249c7ab83cd20ea07c444480231056341c0a580c905a501e630e8d8d108a27c437183cd20ea01e445442419112363445441039aae040a11ac2e70671057e0ec815e80db) (q (ReplayFast.packedGroup 6 0xb2c6db811105e610a40aa815100a6230411f8ea480a70f8c084800d06260abc56f887d13ea014a058c6211b7236dc81682f320f618842f885b314ca024c1f1811102a202c411e821f001a0abc56f86a914fd02c61f182cb02a2042418e87a481270bcc816907b0126055c04980b102ca36dc17986210be216f42df8a6502aa08f465f89e91bda09f40f782ce81630bcc31085f10b7e41ec0aa80b11a4608f20b2c2f3012640b483d8b2f02af0a0c1c8831c812740b483d81550126055c7d0416198862ea47e989ee82af0554816907b0aea1434049904882ab042c1798204824f14940678127049d039e6db8e4101cd0536085823c81cf222c0eb8021114e0b9c3e284750a4a215c06788c11d2e039c325864d1a6e1b24124821f029a08f4283839d00a9053642b8475019e1f140eb88c11d2e039c3258d370e4a080c45382e71d3e07fc11d8a64829336b42c24143807e32347cd821517ad04ce1d68289076904be7de84ab069204bc0998c3b17f104ce7cc8e151f361f8c23682150cea2e4c2b28be0826312d426b412f86aa16b420b8283069208dc5a28c91191a0604632412b87661bf41898ca10595029605f80a4805300a412187c4821b367c7cd81a0802f067400b410b895602a48168391037d0146392854300a1031e18780c681c70abc0a8406d889201b206ec00f003201fc0b240db83d602840b0408d811a340403c85e701a3310c6398c8f1f4200fc363408d876e01e42f38b7b18e6043464740798ba2177403c8387073e006c001808d06e60cb439e80919ea23032046c5e70bd601e41d284431db608f200dc00300f2008c504876d074a0e7c22185eb012203041df80d1090a006c1a2840301b602346218c81175a0fac0ea40db868a165c7c38020803701e4048844d073e006c030872720ce0372068c3bd1cda3c42060c079073e0d8c048806100f2008c1d284430ba217742f585e7097e406c11e80a71db63ad41998599018241a40be8be681833ad40448260812301e41cf83a50bce036a03cc0030bba17ac04981c90122340406090270ffa3e1c1b180788123008c2f385eb01260304001841f01a235542a78577094e024406dcf5102f1024604880db0046024c060841f0bd603446aa854f0aee129c2ee84190392000c3b684bf090a038c2cb83450e4e0372071ccbd01bb3e1c25240918122036c01180930182107c2f580d11aaa17742e884190392000c214806f100e03742a88cfb032903762a78577094e038a06dc0230126030420f85eb01a235542a78577094e179c2ee85d10006074c06d821506b2153c50483810eda12fc199859917ee1fe206dc54f0aee129c1b140d18046179c2f580c103a60372060c003012603043fe8d010832034406d80e39ea2129206dc0c1012617442ee873d02920dec19640d18bba17ac04981c90182409c6808362818315b42ba85d10bba17ac2f38023047a000c28180a719de359417f87550e7a0a8c1e48b0f01b630dc12e81f503fe04bc0448f510041024e06880930181034604880c1089e017c3fe8c0a8183008c50485eb1df2348c048844f04460132048c5eb0bce110422480b1012208f2049c0b10bce1c82048c449088202c46db85dd0bd6179c01187fd013a3a746918cd308f22824048823d204e07fa048c483042501f6131850504a101ee1218120806f008c01b407784423eb2005c18d0cb2191c005810a80e30e4c04940538c360c3201ec0230b59009e0608fe4801b00346db83e3004e2a74029803d026601c436f8035029e1f7c43588c113420bac0b4816d1e7e29a2038c053154a009c54e803d001a15f472483cd00e240ec54f84b3059501c616581c7004e2a7401e8053154a0034310857d09661e2c54f403d807a0542029c087151602d401a4027804e2a2c04380271516014c2cb886b154a01c46f282031342033c31a8aa280e3119c013c053001a009c7388150804f014c0068e35065606f454c886b004e19743658efb1545009e03b800d0c420b2c0298e3500e20f8c2cb84290866118c54f81c70b82009a03bc2cb00e20f8c084805300ee3d2c01a407787c61f7c53483131b0501c66db800c80a7014c01e88c080a700342c5808700f62a2a01ec391001b2684550803d02a221ac3ee8aa30a4a033c0f38f3b02ce2ee482c80fd0dce1bcc03880771a6e35242a184ef012200340b8805308210036098863106da00343404053819e05b40b582be807b2a8455189a10a4a21ac067814f03ce3cec0b38bb920b203f437384891a6e35242a1805300fa3f141a8803d154901f6017807d035618fa04ac0cf02cd00f601e8c42806f12ac07690110502331a01ac037123a050c5028a07006a211c0ec90a301c60e1c01a8847140e00dc48e89ff0286281421c818f06ca076430c84590dde148c0688f170256004c3d184ed012a02ac1d88ef30886053425784891406105c686896b0af616d437d40e3806e24744ff8143140a10e450380350a46211c0ec80d10c323c5c195818f025627ec05b80e316f601bc1b084cb0d3e14cc1c58c42828741ec31089ff108e00dc48e8035076e004c4fd8157016e10f422082051ac63c240918237168d04ae4fc89ff006e247401a8a07010e105c269812b13ee2812095d07b13f227fc01b891d108e04ac4fd40958c322fba01bc155009900d601a80371fc6) (ReplayFast.packedGroup 6 0x2c700802d01620e1c171814f16f603045d8400b8692380401680b1070e0b8c253814f000e081c10e854f16f6123c0fe86770ce6002c38381f91766144426384e904a1030600586771cc102f60498030816340fc0184093861e0d2402b408780623fbc01a408185e6001a038c1a52025014e0018030807b09f4003403584f6001a018c283000d00be05480d08037044400340158026208c00a8819003600f200ac007104a206400a8821009a20440098823103a2fb437586db1b1a00bc40b881f0f220e5c40a402f8026208c02688111b1a205c1558f4b1029006e00a8821009a204421780131045005600988230036054440e804d1022206400a80310449006e009882301521704079881d002b206402688111b1a001c42b875b102d001e0098007109a006c003801d0a4a00540f3802f082e32b47e28a0d011600d40ba8922806b001c0178417195a006c00e8525002a079c7e28a0d0f5a00d430c80531a320b844f6807103260392038c08b0a69014e00a8649006900be01a8007002a03b407782df1246359c0038015015210ec21781291445001e029802f002a00d40038071082e20cc6b382df086a06cc14e83d480e303bc003c007005e240a029c02f000e240c21482f7034e0132017c01500a610ac21b8429000e006c01a8071019e07a4292825502ce19145dc80fd0dce00bc2448d370c723522038c0a91052212c42782f703e6031422281ad1c41014e00d8525000e005401a81e91afe0b7c029882901da005401a81e90036105c7d68fc50366022c42440539a8e1b9c69b86ef0de614946d98af50c323bf41b48d490a8602f415c82bb05d61bec09381530b3a0ac4350836c807b00c46bf4007800e105c00a81dd003610e46a386f30d6e03b43df8034800f166c00a801b03ba10e46a386ef0dce34dc3768711007a02041c38093006a3634003843510661e24043900f12d2259c37986b71b8e0b7c02980710cde4152043c4390126158404340718036148c4b8813f0f120e1c2cd80a90996134c268852f12da11c47e0853d12a625d40818e2707a20f72029c015006a363400d81dd0872351c37786e71a6e1bb4388803d01020e1c049800712d21e244198ccb0dc21b2c30c86450a6e13442ce86f509d6014c28889770e06061450f86270d8a01c44b840078c3214941488bb909a2167437d84eb0a221c0c342867b0162089c00380d309621c92058c249048e03541054093899a1484581407183ba0ee477d872f1c9a01c419880530d15021e21c855f0b3e36c4581851f1a19020600a843903ba006c6a386f30d6e00d46e382df03120204189884b0f561082040c0150872166c0ee801b1a8e1bcc35b80351b8e0b7c66486ed0e221b9c69b818901f602040a588330a4a0a447e284cb1092022c10e82030496091c064821f1aa20d0c0e38b0b1a95020600a8439003618643b980b7099200dc3c4806d836e032c0668033020e16c41a4815e80a713ac2da8d0c807b0aac01a401b803600d201bc0b701c1006e01b801b1172005442980a91a320b7c12a86e70dda34dc6658395027e25ec70286b9015601bc1ea892b0dee214c4bd80cf1ca6087c122820303fe08ba01bc015006235fc2148087006e057200dc0150c3a214c0f382af082e116c37986b70c3a214c0188ff6802b00f450d8a2f10a200d40f28015141e014c45b801b05be00c420b84d303c625e449480cf052202dc6fa401b802a283c428803503ca28bc30d82fb0d661c44043806d082d005601a885103ca28bc30d801505f61ad401e8a1b00360bdc494830b0eb9006e51780350c3600f450d885101da385c0f18979082624a200ac851006a079401e8a2f05be03b44f08e170646078c05d897913e60054049801b1aa20834130403d810222dc01e8052812f0bf46f2408190a228bc04089e112f2033c292813f082e00d40f280db012e283c7fc84d30e8a1c345a5806f1a6e0b7c4f986f71c05025e04089e1027e036c51789790a4a214401a81e5070e0d241918093040608342a18d370d5e373416f89f300363544130831b1819024e05d808b027e11cc06c8de50c0a183410e84cb09c62d2c16f831e810321445178031006a186c0a2897880ef0b3462a406d9ff225e2029ca0f006a0abc09c403d829e385c272803c80630b7c076402381ba0b1a00dc0811aa9004e83d80930c4236dc0099045205a0e442328429038e02c401880231dde129c2f5801b0aee153c6aa904900a500c60498db70722048c816803100da2eb2018c0b1012636dc1c88123205a10a403b80130182025c11b90490e3e2eb45948c910062320204bc0971b6e29944ff861b109a248c05b8a4313d9030605880931b6e0e44091902d208a004c1f6871f20923b1468183e08163024c6db839100ee004c0808155018202c46db8093072204040918b168183048c84981150bc203020aac101012636dc1c8812321260b2a080d02d0126006c011839100263e8412940c1810e048c1a58398816308dc07640778722086c00980931b6e01dc1a48123208a02c47629027007a04bc080887121020582058c077012636dc091821b016221c409740b180ee40b40498db70246004c10d803d025e04040608b2e80ef086c0498db71d3e00f45bd807704a5004e00980938216024a029c2cb00a60542049c391205a02c42e8907b0126))) (q (q (ReplayFast.packedGroup 6 0xbc414380af002e2cba01fc07b0705003610a821b001900b60058043003a00a410d82150b3600b201bc6ab20f20bba016c34901520d64621803f059a0434355907900d100a6054801d0436002c71c819f00ba016c0308f5100ae0b347458712803b004c01b8387003a0d24166808300de08540058043188600b40f880f502420324014824310ae059c44e4037816a0072016c18905de0314047858116f5007610d800b1c7201841c38057061e0072006c2cd001a00b2005c0130016022c10d800b025e00dc0448cd9008901061a4800d00810116005821b06b20cac026803700de085431b80451da20ccc42b81490f89011610a84ab025e0d24022800d17c608cc11b80350f021292006c0e30019011624b86710c5601142528aef18d23e82026c21b0016166c1a4814318850116166802c806f002c045806f0012011401b8857113a02543e24037842a002c01b83551c6a090c5f3827f011e2f5c5d68c651902016418080f11fb5011610a800b006e0d5410d83490b3601060988c8c806f00ac005402d98a61fc45e9402b86920822013cb2f062500767a882cc8017004c005801d008a2c1c396401d801602a410d82f303a20a0c01a805f003a010410a82331d3e3b1480f80eb010e0a5c6f2401d988602a411e8065011a17742e881c1059a3d4439e8f1280370a5c133400b801639cc396400b80161cb40548b4104360e1c62182cd1ea20184099885d00f20eba005c215070e086c03f8c43059a3d443fa872d00163c4c1a08fcd08f6130c440803501d6381a005c387188638ec10d872d007e02a4787821505e6023401a80eb075a34e475a8b951d32323a004c013006e269400d8013000e0024026800b00ea00740428de6803b0074003801300360024026800b05e601d4489883f03ca01cc18a86b50d5e198c353802b136a009c4e58433033204141418035049a000c68b8c1900a6134c03689ae804f001c00d801300120134005883f00ea244c00e81e5062a1ad401589b505e602a422181ad0ede388c1558575131204fc133868d004e00b406184e9092a0642042c13b0556262203ac013000e006c004804d001604f4100808b015603144d781410e9e0072026c01300ea006c02688a280eb004c00d82af001300244e840738026273c01bc007002602a41798447006e002c026405380a626740098999009a002c003405380a603bc4834053931e20dc00980c1133100de0768009809a053c06389d30f3618644d4801d010a245c21c8d6705be0b84003899d027603ac01b89b700a601d40368105036e02ac321800903fe087424982dc80db170c75780eb05060cf401a8d4b0aea07fc12e823504222f92029c9a9010a245c4e980c7003a10e46b38007009a0b844ce813b131a1d7c3768ccb0de618643cd81e700da06dc05680b30316014c074866700e604d478c40539352021448b89d3018e007421c8d67000e0b844ce804d05be03ac0a7879b006e26dc4df80b1006a352c2b9805280db0b7c075810502c500de21c8619070e02dc264806d006d021602680a109ea02140cd404d800e027c4d4801d009a027c0638615134e242444d8475087204241cb81c3036e263c0a980df0de1027e04f88a5009a245c0038475072e26746c7801c813f01341578887000e0abc68c82e1112e0e5c44c400b89ea00740058915134e0aac4c5813b1b1a266a005c00b05e63052005c2df0176002a04cc7050e41002e22880a90016006400e82830226046c08285f7085200f454382fd018e404c3768ccb09ea185404c8721014e08a4051809f1a0a032c6ca826b1d060acc23d87291a9a200c10982c5043a26142658ef28197379410b8fbc813310a4055809d013239340db83c7121d002e00e8283007a114405485f709ea002c6f783a90886310c688903880170a0c089833708a202a401e801d058e0bf408d826701961bdc2b0859f009e053c39086c31e4e08ac0668211042e094459c84a9001618f2066c337043a0b74058807481970a0c0898337058e00740828451015217dc21480c70c2a079c36a830f201e132c269821d1b3201d205dc0c70aba02ec045875700e902ee063816305be09dc05d8ed501d60b5c16381ff04220cb205dc61503ce00742ae82df017610e408286d5061e09dc2ba84510152032c4c782ab036e25fc055868d028e1c8411682c68197404c374865f0c2a114405482e102da1c8c0cb80ab001a30d439040bb8aea157427a84510152242480782ab09a62414485813f0d1a022c0ff820d01760b1c0138277045a01e4168408585ca0212063c007108220e42b18827055620d41cb88371b1a0072042c0a103d604fc0428682818303b416f8dd1003902f604080bc802b232c00a40bd8006031c0184011858e058a007c23d001e00440e5821280a7053c005805318862654737829e8163002c1a4805701820c440658217000600f405880071d0e046c81c8781017a30ba065c00b1f0d03060058f870016000c05e834900aa11cc743834502f502f61a48ec7042e001c00980a90142002c00c80bd1bde030416583ef1c421d6c02a40c1803237bc72883491d8e015c054831101620cec1c08c8f092a13b463940bd8692085c02b800b002602a401e838701620cec05e90391c7502f63c0823311fd02c6003805701ee2cca005cc150126014c08780bd0692) (ReplayFast.packedGroup 5 0x34087800d05e604440088005017a002c04987ed0041001600680bd05e60444008827701f2012c005821d041a0a6c14c82c9000a05fc0dd800b02fe08f438281ed13d1001602580bd0016087410682c9050a04740fd86750d46001403380130135001602580bd0016087410682c9047a1c1400280bd050a04740fd86750d46004e0f8814f01960ac2008c00b02c6004400988570f8a002400581b111390046009800d017a002c10e82990506129c15e829b041a095c12c8163002201241838029002d0046141823d1d6a13f42428302801f1494028400d800e003405c802c801b001c009802f001e00c4013800d00161bdc00c82330f2a394c65e80a91a82008c006800b0dee09ac767834900221fec40185f68023053c00580bf0022013c31e8040803302a4017800f0062009c0118cbd001a002c37b821701f208f400c825f146200da00cc00b1ca202a46a081fb0cee190437b814f001a09ac74186c31d6a11ec23b85531d9e353400c82a7165e04ac1a4844f059a11ac15a803f0083045c02a403f9d7a3bb45e74027805e003c65e800d023200fc0138031005e003c006804104be053411582dd01cd010665e800d04d611ec23f81b5030500fe017800f197a003408c80a9004e003c004800d047a087c42b889d00e21f1201bc2dd001602c401040278216003c006802f197a046401884e109b600bc00780f9001a08f407f8235004d00c6005821d005e003c65e8ea30b5a2c4c1af8020804f3dbc361400f800e003c017800d04b6004c00182170152025c0018217023202a46a081fb0ce61c1c850823d1d6a00c40888027070e3dbc71084e91d8e14441a48076804f02a4013403187362d4c0f08c1e801f003c0178277000d003e00980a9001e001c254800b043a0a64106820f001a096c15e8011045a08f404e8a8700f9003e05484a900160874107802f01f20034018811f001e3ba2018c1f1015212a42d68c4f0016087414c820d005e003485082bd03f613a4339870700621f6c023823d1d6a00dc1b184f91f963cb201bc137149e2cbc248403181362a22017c007005b0034018800b03fe000c0098947005e01e40058f8715e100a60f8809a804703b4006c00d04e6001a006c063001900760058f86801b08dc00640178536099a006c23918862f8c8498e3a8017001c006808b001604b4005800d002e0e44054878d02b6056404c8022802f042c005800d02b605640528022801b004c0548215003a086c0058043001a0c3c6d182710b5a015c0418037007e0bc414380af002e4124020400d8152085400e821b0016010c78781fb0ce218ac0148349010600dc016800d007e)) (q (ReplayFast.packedGroup 4 0xc0088b250121004600b8008801b00440158011070e0014005800d043a0b0404840118002001c002800b017a01241d0821d002601ac26382c106320042009c00b017a0004003800506c208dc1034001800200360018009800a1cfc0034001821600241a4800b000200e433b86bd001e0052004c00b043a004c00440018016087400680191b46001401e8009061e00041604019801a012c004800b043a131c035800504260b0410c8319024a0aa41ba80d68013002c007800900722c4c33b86bd002b005468f8ed6802b002c0078b1880130024005830f06c2015a004c005006a002c00c8009000e0bc40b181d7043a080c0078361002a05740678725214a1a5a00cc00b1f25005e6d1800c801f042c0074013800a0b02008c233042602fc00d400f991e0044019800718560034002800b002600f40ff8017008e019c0078387203e000c6468a190582015c26a8b1e802f00140098011047a003c1c38c37165d003e0088013000a00f400581ff143200440098005007a000c00e82cd0012002c0ff8203006630ac33b864102ba14940078695002e314c29884ad0c01005e2758494802708dc008823116f6310c01d8bf08023003400580bd043a0c3c02b8361098e00cc0038005003e00f46d18387092a13a4196400d800a020401a4005800e) (ReplayFast.packedGroup 1 0x85800d00220004005802500110006005800903fe0014160800b001a00240ff8001000e00140408035008e000c033901e80070034007800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23694 : (runProg 6 (evenMask 217) (s23694,get4 s23694 0) p23694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h82 h84 h86 h88 h92 h104 h106 h108 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6633 u40 40) u44 44) u104 104) u108 108)
  have u95 := (R (R (R (R Z6634 u40 40) u44 44) u104 104) u108 108)
  have u47 := (R (R (R (R Z6635 u40 40) u44 44) u104 104) u108 108)
  have u111 := (R (R (R (R Z6636 u40 40) u44 44) u104 104) u108 108)
  have u18 := (R (R (R (R (R Z7273 u40 40) u44 44) u82 82) u104 104) u108 108)
  have u28 := (R (R (R (R (R Z7668 u40 40) u44 44) u92 92) u104 104) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4595 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z5536 u26 26) u96 96),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7615 u40 40) u104 104),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z176,(R (R Z4887 u72 72) u106 106),Z176,Z176⟩,⟨(R Z1339 u82 82),(R (R Z5690 u106 106) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2537 113),(R (R (R (R Z7818 u40 40) u44 44) u104 104) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3505⟩,⟨⟨(R u65 Z452 65),(R Z5054 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6743 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2744 113),Z3800⟩,⟨⟨(R u79 Z658 79),(R (R Z5432 u87 87) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1920,(R (R Z7020 u40 40) u104 104),Z1920,Z1920⟩,(R u63 Z3031 63),Z4174⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4746 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R (R Z5559 u26 26) u106 106),Z1037,Z1037⟩,⟨(R Z2342 u111 111),(R (R Z7723 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4959 u87 87) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5721 u96 96),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2570 113),Z7837,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3581⟩,⟨⟨(R Z507 u106 106),(R Z5106 u26 26),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1759 u106 106),(R (R Z6849 u40 40) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u63 Z2811 63),Z3860⟩,⟨⟨Z702,(R (R Z5455 u87 87) u96 96),Z702,Z702⟩,⟨Z1957,(R (R Z7132 u44 44) u108 108),Z1957,Z1957⟩,(R Z3092 u44 44),(R (R Z4378 u26 26) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4811 u72 72) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,(R Z5599 u96 96),Z1142,Z1142⟩,⟨(R u126 Z2377 126),(R (R Z7748 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3357⟩,⟨⟨(R u86 Z290 86),Z4982,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1465,Z5757,Z1465,Z1465⟩,(R u113 Z2633 113),Z3642⟩,⟨⟨(R u79 Z545 79),(R Z5144 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1813,Z6881,Z1813,Z1813⟩,(R u49 Z2921 49),(R Z3931 u96 96)⟩,⟨⟨(R u15 Z732 15),(R (R Z5488 u87 87) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2022,Z7296,Z2022,Z2022⟩,(R u127 (R u126 Z3153 126) 127),Z4432⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4839 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1273,(R Z5640 u120 120),Z1273,Z1273⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7769 u40 40) u104 104),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3455⟩,⟨⟨(R Z374 u24 24),Z5012,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1503,(R (R Z5820 u106 106) u120 120),Z1503,Z1503⟩,(R u84 Z2688 84),Z3733⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5176 u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6993,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2979,(R Z4062 u87 87)⟩,⟨⟨(R u15 Z764 15),(R Z5517 u26 26),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2134 u106 106),(R (R Z7391 u44 44) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u126 Z3217 126),(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4698 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5540 u26 26) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7692 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u84 Z183 84),(R Z4907 u26 26),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u28 Z1344 28),(R Z5705 u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u49 Z2542 49),(R (R Z7822 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3521⟩,⟨⟨Z472,(R (R Z5091 u87 87) u96 96),Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6784,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2756,Z3817⟩,⟨⟨Z671,(R Z5439 u87 87),Z671,Z671⟩,⟨Z1929,(R (R Z7028 u44 44) u108 108),Z1929,Z1929⟩,(R u127 Z3049 127),(R (R Z4315 u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4754 u26 26) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1057 86),(R (R Z5570 u26 26) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2348,Z7728,Z2348,Z2348⟩,Z3319⟩,⟨⟨Z244,(R Z4967 u26 26),Z244,Z244⟩,⟨(R u28 Z1400 28),(R (R Z5733 u96 96) u106 106),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2593 u82 82),(R (R Z7847 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3591⟩,⟨⟨(R Z511 u106 106),(R Z5111 u26 26),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1763 u106 106),(R (R (R (R Z6864 u40 40) u44 44) u104 104) u108 108),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z2846 127),Z3868⟩,⟨⟨Z710,(R (R Z5462 u87 87) u96 96),Z710,Z710⟩,⟨Z1968,(R (R Z7145 u40 40) u104 104),Z1968,Z1968⟩,(R Z3119 u92 92),(R Z4386 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4816 u26 26) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5605 u96 96) u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u126 Z2388 126),(R (R Z7752 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3380⟩,⟨⟨Z300,(R Z4988 u120 120),Z300,Z300⟩,⟨(R Z1471 u31 31),(R Z5770 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2645,Z3672⟩,⟨⟨(R u79 Z556 79),Z5152,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1818,Z6899,Z1818,Z1818⟩,(R u113 Z2940 113),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z743 79),(R Z5497 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7345,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3164 127),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4849 u72 72) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1282,(R Z5654 u96 96),Z1282,Z1282⟩,⟨(R u49 Z2510 49),(R (R Z7787 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3464⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5024,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1532,(R (R Z5847 u106 106) u120 120),Z1532,Z1532⟩,Z2700,Z3759⟩,⟨⟨Z618,(R (R Z5419 u26 26) u87 87),Z618,Z618⟩,⟨Z1885,Z6998,Z1885,Z1885⟩,(R u126 Z2992 126),Z4106⟩,⟨⟨(R u15 Z768 15),(R Z5522 u26 26),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2144,Z7444,Z2144,Z2144⟩,(R u126 Z3221 126),(R Z4532 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4733 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z953 84),(R (R Z5548 u26 26) u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2303,(R (R Z7707 u44 44) u108 108),Z2303,Z2303⟩,Z3264⟩,⟨⟨(R u1 Z200 1),Z4912,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R Z5712 u96 96),Z1355,Z1355⟩,⟨(R u49 Z2546 49),(R (R (R (R Z7826 u40 40) u44 44) u104 104) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3538⟩,⟨⟨Z486,(R (R Z5095 u87 87) u106 106),Z486,Z486⟩,⟨Z1723,Z6837,Z1723,Z1723⟩,(R (R Z2778 u22 22) u62 62),Z3829⟩,⟨⟨Z690,(R Z5444 u87 87),Z690,Z690⟩,⟨Z1933,Z7034,Z1933,Z1933⟩,(R u127 Z3057 127),(R Z4332 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4766 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5582 u26 26),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2353,(R (R Z7736 u44 44) u108 108),Z2353,Z2353⟩,Z3325⟩,⟨⟨Z256,(R (R Z4972 u26 26) u106 106),Z256,Z256⟩,⟨(R u28 (R (R Z1418 u20 20) u26 26) 28),(R Z5743 u96 96),(R u28 (R (R Z1418 u20 20) u26 26) 28),(R u28 (R (R Z1418 u20 20) u26 26) 28)⟩,(R u49 Z2598 49),Z3615⟩,⟨⟨(R u15 Z518 15),Z5117,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1789,(R (R Z6868 u40 40) u104 104),Z1789,Z1789⟩,Z2870,Z3882⟩,⟨⟨Z718,(R (R Z5470 u87 87) u120 120),Z718,Z718⟩,⟨(R Z1974 u104 104),(R (R Z7155 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z3123 u92 92) u108 108),(R Z4406 u26 26)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4822 u26 26) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1248,(R Z5614 u120 120),Z1248,Z1248⟩,⟨Z2454,(R (R Z7759 u44 44) u108 108),Z2454,Z2454⟩,Z3395⟩,⟨⟨(R u15 Z309 15),Z5000,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1491,(R Z5786 u120 120),Z1491,Z1491⟩,Z2658,Z3688⟩,⟨⟨(R u28 Z568 28),Z5159,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1834,(R (R Z6964 u40 40) u104 104),Z1834,Z1834⟩,(R u113 Z2952 113),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z5504 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2086,(R (R Z7355 u40 40) u104 104),Z2086,Z2086⟩,(R u126 Z3209 126),Z4494⟩⟩,⟨⟨⟨Z146,(R (R Z4857 u72 72) u96 96),Z146,Z146⟩,⟨Z1287,(R Z5661 u96 96),Z1287,Z1287⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7797 u40 40) u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3489⟩,⟨⟨(R u1 Z415 1),Z5034,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1543 86),(R Z5866 u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u49 Z2719 49),Z3763⟩,⟨⟨(R u15 Z630 15),(R (R Z5423 u26 26) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1899,(R (R Z7009 u40 40) u104 104),Z1899,Z1899⟩,(R u126 Z3004 126),Z4138⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5527 u26 26),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2154,(R (R (R (R Z7469 u40 40) u44 44) u104 104) u108 108),Z2154,Z2154⟩,(R u126 Z3225 126),(R Z4540 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4740 u72 72) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1006 84),(R Z5554 u26 26),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2326,(R (R Z7715 u40 40) u104 104),Z2326,Z2326⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z221 65),(R Z4954 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,(R Z5717 u96 96),Z1381,Z1381⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7830 u40 40) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3543⟩,⟨⟨Z497,(R Z5102 u26 26),Z497,Z497⟩,⟨Z1750,(R (R Z6843 u44 44) u108 108),Z1750,Z1750⟩,(R u126 (R u86 Z2797 86) 126),Z3847⟩,⟨⟨Z694,(R Z5450 u87 87),Z694,Z694⟩,⟨Z1943,(R (R Z7121 u40 40) u104 104),Z1943,Z1943⟩,Z3068,(R Z4362 u87 87)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5589,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2361,(R (R Z7741 u40 40) u104 104),Z2361,Z2361⟩,Z3341⟩,⟨⟨(R Z270 u22 22),(R (R Z4976 u26 26) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1455,(R (R Z5750 u96 96) u120 120),Z1455,Z1455⟩,(R u113 Z2622 113),Z3620⟩,⟨⟨(R u15 Z531 15),Z5129,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1799,(R (R Z6875 u44 44) u108 108),Z1799,Z1799⟩,(R (R Z2884 u24 24) u40 40),Z3886⟩,⟨⟨Z722,(R (R Z5481 u87 87) u106 106),Z722,Z722⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7163 u44 44) u108 108),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u63 Z3139 63),(R Z4416 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4828 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1264,Z5630,Z1264,Z1264⟩,⟨(R (R Z2478 u40 40) u47 47),Z7763,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3418⟩,⟨⟨(R u79 Z341 79),(R (R Z5005 u96 96) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1496 u95 95),(R Z5800 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2681,Z3718⟩,⟨⟨Z593,Z5163,Z593,Z593⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6987 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u113 Z2958 113),(R Z4030 u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z5511 u26 26),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2128,(R (R Z7381 u40 40) u104 104),Z2128,Z2128⟩,(R u126 Z3213 126),(R Z4515 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4866 u72 72),Z159,Z159⟩,⟨Z1333,(R Z5673 u106 106),Z1333,Z1333⟩,⟨(R u113 Z2530 113),(R (R Z7802 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u65 Z440 65),(R Z5040 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1619 28),Z6722,(R u28 Z1619 28),(R u28 Z1619 28)⟩,(R u113 Z2733 113),Z3773⟩,⟨⟨(R u79 Z647 79),(R (R Z5427 u26 26) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1906,(R (R Z7016 u40 40) u104 104),Z1906,Z1906⟩,Z3018,Z4154⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5532 u26 26) u96 96),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R Z2159 u44 44),Z7584,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3229 126),Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4606,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5537 u26 26) u96 96),Z917,Z917⟩,⟨Z2229,(R (R Z7616 u40 40) u104 104),Z2229,Z2229⟩,(R u127 Z3248 127)⟩,⟨⟨(R u84 Z177 84),(R Z4899 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5691 u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u113 Z2538 113),(R (R Z7819 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3506⟩,⟨⟨Z455,(R (R Z5088 u26 26) u87 87),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2745 113),Z3810⟩,⟨⟨(R u79 Z659 79),(R Z5433 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1922,(R (R Z7021 u40 40) u104 104),Z1922,Z1922⟩,(R u63 Z3036 63),(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4747 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z5567 u26 26) u106 106),Z1038,Z1038⟩,⟨(R Z2344 u111 111),(R (R Z7724 u44 44) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z237 65),(R Z4962 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5722 u96 96) u120 120),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2572 113),Z7841,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3585⟩,⟨⟨(R Z508 u106 106),(R (R Z5108 u26 26) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1760 u106 106),Z6854,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u63 Z2814 63),Z3861⟩,⟨⟨Z704,(R (R (R Z5457 u87 87) u96 96) u106 106),Z704,Z704⟩,⟨Z1958,Z7134,Z1958,Z1958⟩,Z3099,(R (R Z4379 u26 26) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4813 u26 26) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,(R Z5600 u96 96),Z1145,Z1145⟩,⟨(R u126 Z2382 126),(R (R (R (R Z7749 u40 40) u44 44) u104 104) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3372⟩,⟨⟨(R u86 Z292 86),Z4983,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1467,(R Z5758 u120 120),Z1467,Z1467⟩,(R u113 Z2634 113),Z3649⟩,⟨⟨(R u79 Z550 79),(R Z5146 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,(R (R Z6894 u40 40) u104 104),Z1814,Z1814⟩,(R u49 Z2927 49),Z3939⟩,⟨⟨(R u15 Z735 15),(R (R Z5490 u87 87) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7321,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 (R u126 Z3154 126) 127),Z4434⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4840 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1274,Z5648,Z1274,Z1274⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7776 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3456⟩,⟨⟨(R Z375 u40 40),(R Z5018 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R (R Z1525 u22 22) u26 26) u62 62),(R Z5843 u106 106),(R (R (R Z1525 u22 22) u26 26) u62 62),(R (R (R Z1525 u22 22) u26 26) u62 62)⟩,(R u84 Z2689 84),Z3735⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5183,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6994 u40 40) u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z2987 u26 26) u62 62),(R Z4078 u96 96)⟩,⟨⟨(R u15 Z765 15),(R (R Z5518 u26 26) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2141,Z7412,Z2141,Z2141⟩,(R u126 Z3218 126),(R (R Z4526 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4710 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5542 u26 26),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7695,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u84 Z187 84),Z4908,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u28 Z1349 28),(R Z5708 u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u49 Z2543 49),(R (R (R (R Z7823 u40 40) u44 44) u104 104) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3522⟩,⟨⟨(R Z480 u26 26),(R Z5092 u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6790,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2765,Z3823⟩,⟨⟨Z679,(R (R Z5440 u87 87) u120 120),Z679,Z679⟩,⟨Z1930,Z7031,Z1930,Z1930⟩,(R u127 Z3050 127),(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4757 u72 72) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1058 86),(R Z5577 u26 26),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2349,Z7730,Z2349,Z2349⟩,Z3320⟩,⟨⟨Z247,(R (R Z4968 u26 26) u96 96),Z247,Z247⟩,⟨(R u28 Z1401 28),(R (R Z5734 u96 96) u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2594,Z7849,Z2594,Z2594⟩,Z3602⟩,⟨⟨Z512,(R (R Z5112 u26 26) u120 120),Z512,Z512⟩,⟨Z1765,(R (R Z6865 u40 40) u104 104),Z1765,Z1765⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨Z712,(R Z5464 u87 87),Z712,Z712⟩,⟨Z1969,(R (R Z7152 u40 40) u104 104),Z1969,Z1969⟩,(R (R Z3120 u92 92) u108 108),(R Z4387 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4817 u26 26) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5608,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u126 Z2390 126),(R (R Z7753 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3392⟩,⟨⟨(R u15 Z302 15),(R Z4991 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1473 u31 31),(R Z5772 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2647,Z3680⟩,⟨⟨(R u79 Z557 79),(R Z5154 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1821,Z6921,Z1821,Z1821⟩,(R u113 Z2943 113),(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z5499 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2029 u111 111),(R (R Z7346 u40 40) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3165 127),Z4478⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4850 u72 72) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1283,(R (R Z5656 u96 96) u106 106),Z1283,Z1283⟩,⟨(R u49 Z2514 49),(R (R Z7788 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5025,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u126 Z1533 126),(R Z5848 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u49 Z2705 49),Z3760⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1886,Z6999,Z1886,Z1886⟩,Z2995,(R Z4110 u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z5523 u26 26),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2145,Z7450,Z2145,Z2145⟩,(R u126 Z3222 126),(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4737 u26 26) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R Z5551 u26 26),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2304,Z7710,Z2304,Z2304⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z201 1),Z4919,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z5713 u96 96),Z1356,Z1356⟩,⟨(R u49 Z2547 49),(R (R Z7827 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3539⟩,⟨⟨Z488,(R Z5098 u87 87),Z488,Z488⟩,⟨Z1735,Z6839,Z1735,Z1735⟩,(R u126 Z2787 126),Z3830⟩,⟨⟨Z691,(R Z5445 u87 87),Z691,Z691⟩,⟨Z1934,(R (R Z7063 u44 44) u108 108),Z1934,Z1934⟩,(R u127 Z3061 127),(R Z4334 u87 87)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5584 u26 26) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2355,Z7737,Z2355,Z2355⟩,Z3326⟩,⟨⟨Z258,(R Z4973 u26 26),Z258,Z258⟩,⟨Z1447,(R Z5745 u96 96),Z1447,Z1447⟩,(R u49 Z2609 49),Z3617⟩,⟨⟨(R u15 Z519 15),Z5118,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1796,Z6870,Z1796,Z1796⟩,(R Z2880 u40 40),Z3883⟩,⟨⟨Z719,(R Z5471 u87 87),Z719,Z719⟩,⟨Z1975,(R (R Z7156 u40 40) u104 104),Z1975,Z1975⟩,Z3124,(R (R Z4410 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5615,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R Z7760 u44 44) u108 108),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,Z3397⟩,⟨⟨(R u15 Z314 15),(R Z5002 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1492,(R Z5797 u106 106),Z1492,Z1492⟩,Z2664,Z3697⟩,⟨⟨(R u28 Z573 28),Z5160,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1847,Z6982,Z1847,Z1847⟩,(R u113 Z2953 113),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5506 u87 87) u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z2099,(R (R Z7357 u44 44) u108 108),Z2099,Z2099⟩,(R u126 Z3210 126),Z4498⟩⟩,⟨⟨⟨Z148,(R Z4859 u72 72),Z148,Z148⟩,⟨Z1320,Z5663,Z1320,Z1320⟩,⟨(R u113 Z2525 113),(R (R (R (R Z7798 u40 40) u44 44) u104 104) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3491⟩,⟨⟨(R u1 Z426 1),(R Z5037 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u126 (R u86 Z1544 86) 126),(R Z5869 u120 120),(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,(R u113 Z2727 113),Z3764⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5424 u26 26) u87 87) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1900,(R (R Z7011 u44 44) u108 108),Z1900,Z1900⟩,Z3006,Z4142⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5528 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2155,(R (R Z7473 u40 40) u104 104),Z2155,Z2155⟩,(R u126 Z3226 126),(R (R Z4542 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4742 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5555 u26 26),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2328,(R (R Z7716 u40 40) u104 104),Z2328,Z2328⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z4955 u87 87) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1382,(R (R Z5718 u96 96) u106 106),Z1382,Z1382⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7831 u40 40) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3553⟩,⟨⟨Z499,(R Z5103 u26 26),Z499,Z499⟩,⟨Z1751,Z6844,Z1751,Z1751⟩,(R u126 (R u86 Z2799 86) 126),Z3848⟩,⟨⟨Z695,(R (R Z5451 u87 87) u120 120),Z695,Z695⟩,⟨Z1944,(R (R Z7123 u44 44) u108 108),Z1944,Z1944⟩,Z3071,(R Z4363 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4803 u72 72) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5591 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2363,(R (R Z7743 u44 44) u108 108),Z2363,Z2363⟩,Z3351⟩,⟨⟨(R Z272 u22 22),(R Z4977 u26 26),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1456,Z5753,Z1456,Z1456⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨(R u79 Z539 79),(R Z5138 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1809,(R (R Z6876 u44 44) u108 108),Z1809,Z1809⟩,(R (R Z2885 u24 24) u40 40),(R Z3895 u72 72)⟩,⟨⟨Z723,(R Z5482 u87 87),Z723,Z723⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7164 u44 44) u108 108),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u63 Z3140 63),Z4422⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4831 u72 72) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1265,(R Z5634 u106 106),Z1265,Z1265⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),Z7764,(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,Z3434⟩,⟨⟨(R u79 Z344 79),(R Z5008 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1497 u95 95),Z5807,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u84 Z2682 84),Z3719⟩,⟨⟨Z602,(R Z5173 u106 106),Z602,Z602⟩,⟨(R (R Z1866 u104 104) u108 108),Z6988,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2961,(R Z4034 u72 72)⟩,⟨⟨(R u15 Z761 15),(R Z5512 u26 26),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2130 u106 106),(R (R Z7382 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u126 Z3214 126),(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4869 u72 72) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5676,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z7803 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u65 Z441 65),Z5049,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z6724 u40 40) u104 104),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u113 Z2738 113),Z3774⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1911,(R (R (R (R Z7017 u40 40) u44 44) u104 104) u108 108),Z1911,Z1911⟩,(R u63 Z3019 63),Z4155⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5533 u26 26) u96 96),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R Z2162 u44 44),Z7586,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3234 63),(R Z4580 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4610 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R (R Z5538 u26 26) u96 96),Z935,Z935⟩,⟨(R (R Z2236 u108 108) u111 111),Z7689,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u84 Z181 84),(R (R Z4901 u72 72) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨(R u113 Z2540 113),(R (R Z7820 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨Z459,(R Z5089 u87 87),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6747,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2750,Z3811⟩,⟨⟨(R u79 Z660 79),(R Z5435 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1923,Z7023,Z1923,Z1923⟩,(R u63 Z3037 63),Z4182⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4749 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5568 u26 26) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2345 u111 111),(R (R Z7725 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3317⟩,⟨⟨(R u65 Z238 65),(R Z4964 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5723 u96 96),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2573 113),(R (R Z7843 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3587⟩,⟨⟨(R Z509 u106 106),(R Z5109 u26 26),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1761,(R (R Z6856 u40 40) u104 104),Z1761,Z1761⟩,(R u63 Z2815 63),Z3862⟩,⟨⟨Z706,(R (R Z5460 u87 87) u96 96),Z706,Z706⟩,⟨Z1959,(R (R Z7138 u40 40) u104 104),Z1959,Z1959⟩,Z3108,(R (R Z4380 u26 26) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4814 u26 26) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z5601 u96 96) u106 106),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2383,(R (R Z7750 u40 40) u104 104),Z2383,Z2383⟩,Z3375⟩,⟨⟨(R u86 Z293 86),(R Z4984 u106 106),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1468 u31 31),Z5759,(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u113 Z2635 113),Z3661⟩,⟨⟨(R u79 Z551 79),Z5148,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R (R Z6896 u44 44) u108 108),Z1815,Z1815⟩,(R u49 Z2929 49),(R Z3974 u72 72)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R Z5491 u87 87) u106 106) u120 120),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7325 u40 40) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z3162 127),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4845 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1277,(R Z5650 u120 120),Z1277,Z1277⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R (R Z7777 u40 40) u44 44) u104 104) u108 108),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,Z3458⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5019,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R Z5844 u106 106) u120 120),(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R (R Z1526 u22 22) u26 26) u62 62)⟩,(R u84 Z2693 84),Z3756⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5188,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1871,(R (R Z6996 u44 44) u108 108),Z1871,Z1871⟩,(R Z2989 u26 26),Z4086⟩,⟨⟨(R u15 Z766 15),(R Z5519 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2142,(R (R Z7437 u40 40) u104 104),Z2142,Z2142⟩,(R u126 Z3219 126),(R (R Z4528 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4714,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 Z951 84),(R (R Z5544 u26 26) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2241 u111 111),(R (R Z7698 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z189 u72 72),(R Z4910 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u28 Z1350 28),(R (R Z5710 u96 96) u106 106),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7824 u40 40) u44 44) u104 104) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3524⟩,⟨⟨(R Z483 u26 26),(R Z5093 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6832 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2775 u22 22) u62 62),Z3826⟩,⟨⟨Z688,(R Z5441 u87 87),Z688,Z688⟩,⟨Z1931,Z7032,Z1931,Z1931⟩,(R u127 Z3051 127),(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4759 u72 72),Z35,Z35⟩,⟨(R u86 Z1059 86),(R Z5579 u26 26),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2350,(R (R Z7734 u40 40) u104 104),Z2350,Z2350⟩,Z3321⟩,⟨⟨Z249,(R Z4969 u26 26),Z249,Z249⟩,⟨(R u28 Z1404 28),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u49 Z2596 49),Z7850,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3613⟩,⟨⟨(R u15 Z513 15),(R Z5113 u26 26),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1770,(R (R Z6866 u40 40) u104 104),Z1770,Z1770⟩,(R (R Z2855 u87 87) u120 120),Z3880⟩,⟨⟨Z715,(R (R Z5466 u87 87) u106 106),Z715,Z715⟩,⟨(R Z1971 u104 104),(R (R (R (R Z7153 u40 40) u44 44) u104 104) u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3121 u92 92) u108 108),(R (R Z4395 u26 26) u106 106)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4819 u26 26) u72 72) u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1235,(R Z5610 u106 106),Z1235,Z1235⟩,⟨(R u126 Z2394 126),(R (R Z7754 u44 44) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3393⟩,⟨⟨(R u15 Z305 15),Z4993,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1479,(R Z5783 u120 120),Z1479,Z1479⟩,Z2652,Z3684⟩,⟨⟨Z562,Z5155,Z562,Z562⟩,⟨Z1822,(R (R Z6925 u40 40) u104 104),Z1822,Z1822⟩,(R u113 Z2946 113),(R Z3998 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5501 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2083,Z7351,Z2083,Z2083⟩,(R u127 Z3166 127),Z4482⟩⟩,⟨⟨⟨Z139,(R (R (R Z4852 u72 72) u96 96) u106 106),Z139,Z139⟩,⟨Z1285,(R Z5659 u96 96),Z1285,Z1285⟩,⟨(R u49 Z2515 49),Z7793,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467⟩,⟨⟨Z406,(R Z5026 u120 120),Z406,Z406⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5850 u106 106) u120 120),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,(R u49 Z2706 49),Z3761⟩,⟨⟨(R u15 Z621 15),(R (R Z5421 u26 26) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1894,(R (R Z7004 u44 44) u108 108),Z1894,Z1894⟩,(R u126 Z2998 126),(R Z4130 u87 87)⟩,⟨⟨(R u79 Z788 79),(R (R Z5525 u26 26) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2146,Z7458,Z2146,Z2146⟩,(R u126 Z3223 126),(R Z4536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4738 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5552 u26 26) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2318 u47 47),(R (R (R (R Z7713 u40 40) u44 44) u104 104) u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z211 1),(R (R Z4952 u26 26) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1357,(R (R Z5714 u96 96) u120 120),Z1357,Z1357⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7828 u40 40) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3540⟩,⟨⟨Z491,(R (R Z5099 u87 87) u120 120),Z491,Z491⟩,⟨Z1736,(R (R Z6841 u40 40) u104 104),Z1736,Z1736⟩,(R u126 (R u86 Z2788 86) 126),Z3831⟩,⟨⟨Z692,(R Z5446 u87 87),Z692,Z692⟩,⟨Z1941,(R (R Z7075 u40 40) u104 104),Z1941,Z1941⟩,(R u127 Z3062 127),(R (R Z4342 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4800 u72 72) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5587 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2357,Z7739,Z2357,Z2357⟩,Z3328⟩,⟨⟨Z260,(R Z4974 u26 26),Z260,Z260⟩,⟨Z1452,(R (R Z5747 u96 96) u120 120),Z1452,Z1452⟩,(R u49 Z2610 49),Z3618⟩,⟨⟨(R u15 Z524 15),(R Z5120 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1797,Z6873,Z1797,Z1797⟩,(R (R Z2882 u24 24) u40 40),Z3884⟩,⟨⟨Z720,(R Z5477 u87 87),Z720,Z720⟩,⟨(R Z1976 u104 104),(R (R Z7157 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z3136 63),(R Z4414 u26 26)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4824 u26 26) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5618 u106 106),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R Z7761 u44 44) u108 108),(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,Z3399⟩,⟨⟨(R u15 Z317 15),(R Z5003 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1494 u95 95),(R Z5798 u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R Z2670 u20 20),Z3708⟩,⟨⟨(R u28 Z579 28),Z5161,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1848,Z6984,Z1848,Z1848⟩,(R u113 Z2955 113),(R Z4014 u72 72)⟩,⟨⟨Z758,(R Z5509 u26 26),Z758,Z758⟩,⟨Z2104,(R (R Z7365 u44 44) u108 108),Z2104,Z2104⟩,(R u126 Z3211 126),(R Z4502 u120 120)⟩⟩,⟨⟨⟨Z150,(R (R Z4861 u72 72) u106 106),Z150,Z150⟩,⟨Z1321,(R Z5669 u120 120),Z1321,Z1321⟩,⟨(R u113 Z2526 113),(R (R Z7799 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨(R u65 Z434 65),(R Z5038 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u126 Z1545 126),Z6713,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u113 Z2731 113),Z3765⟩,⟨⟨(R u79 Z645 79),(R (R Z5425 u26 26) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1901,Z7012,Z1901,Z1901⟩,(R u126 Z3009 126),(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5529 u26 26) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2156,(R (R Z7479 u44 44) u108 108),Z2156,Z2156⟩,(R u126 Z3227 126),(R (R Z4544 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4744 u72 72) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z5556 u26 26) u120 120),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2329,(R (R Z7717 u40 40) u104 104),Z2329,Z2329⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z227 65),(R Z4956 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,(R Z5719 u96 96),Z1383,Z1383⟩,⟨(R u113 Z2568 113),(R (R Z7832 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3555⟩,⟨⟨Z502,(R (R Z5104 u26 26) u96 96),Z502,Z502⟩,⟨Z1754,Z6846,Z1754,Z1754⟩,Z2806,Z3849⟩,⟨⟨Z696,(R Z5452 u87 87),Z696,Z696⟩,⟨(R Z1950 u40 40),Z7126,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u28 Z3080 28),(R Z4370 u26 26)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5596,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2366,Z7744,Z2366,Z2366⟩,Z3352⟩,⟨⟨(R u86 Z281 86),Z4979,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1457,(R Z5754 u106 106),Z1457,Z1457⟩,(R u113 Z2624 113),Z3639⟩,⟨⟨(R u79 Z543 79),(R Z5139 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1810,(R (R Z6877 u44 44) u108 108),Z1810,Z1810⟩,Z2912,Z3903⟩,⟨⟨(R u15 Z726 15),(R Z5483 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2015,(R (R Z7165 u44 44) u108 108),Z2015,Z2015⟩,(R u127 (R u126 Z3151 126) 127),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4836 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1267,(R (R Z5635 u106 106) u120 120),Z1267,Z1267⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z7766,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,Z3451⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5009 u96 96) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1499 u95 95),Z5812,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u84 Z2683 84),Z3721⟩,⟨⟨(R Z612 u92 92),(R Z5174 u106 106),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1867 u104 104),Z6990,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2965,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z762 15),(R (R Z5514 u26 26) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2131 u106 106),(R (R Z7388 u44 44) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3215 126),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4874 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5677 u120 120),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u113 Z2532 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨(R u65 Z446 65),(R Z5051 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,Z6728,Z1659,Z1659⟩,(R u113 Z2739 113),Z3794⟩,⟨⟨(R u79 Z656 79),(R (R Z5429 u26 26) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1913,(R (R Z7018 u40 40) u104 104),Z1913,Z1913⟩,(R u63 Z3024 63),Z4158⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5534 u26 26) u96 96),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2189,(R (R Z7590 u40 40) u104 104),Z2189,Z2189⟩,(R u63 Z3238 63),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4662 u106 106) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R (R Z5539 u26 26) u96 96) u120 120),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7690 u40 40) u104 104),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨Z182,(R Z4906 u87 87),Z182,Z182⟩,⟨(R u28 Z1343 28),Z5703,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2541,(R (R Z7821 u40 40) u104 104),Z2541,Z2541⟩,Z3519⟩,⟨⟨Z466,(R Z5090 u87 87),Z466,Z466⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6783,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2753,Z3813⟩,⟨⟨Z669,(R (R Z5436 u87 87) u106 106),Z669,Z669⟩,⟨Z1924,(R (R Z7027 u44 44) u108 108),Z1924,Z1924⟩,(R u127 Z3045 127),(R (R Z4314 u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4753 u72 72) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5569 u26 26) u106 106) u120 120),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2347 u111 111),(R (R Z7726 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3318⟩,⟨⟨(R u65 Z239 65),(R Z4966 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1393 u95 95),(R Z5730 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2575 113),(R (R Z7846 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R Z510 u106 106),(R Z5110 u26 26),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z6863 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u63 Z2826 63),Z3866⟩,⟨⟨Z708,(R (R (R Z5461 u87 87) u96 96) u120 120),Z708,Z708⟩,⟨Z1967,(R (R Z7140 u44 44) u108 108),Z1967,Z1967⟩,(R Z3118 u108 108),(R Z4384 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5604 u96 96),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u126 Z2384 126),(R (R Z7751 u40 40) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3378⟩,⟨⟨(R Z295 u72 72),Z4987,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1470 u31 31),(R Z5769 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2636 113),Z3670⟩,⟨⟨(R u79 Z555 79),(R Z5150 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,Z6897,Z1817,Z1817⟩,(R u49 Z2932 49),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z742 79),(R (R Z5492 u87 87) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7343,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3163 127),(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4847 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z5653 u96 96),Z1280,Z1280⟩,⟨(R u49 Z2509 49),(R (R Z7781 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5022 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u86 Z1531 86),(R Z5845 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R Z2694 u120 120),Z3758⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z5418 u26 26) u87 87),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1873,Z6997,Z1873,Z1873⟩,(R (R Z2990 u26 26) u62 62),Z4087⟩,⟨⟨(R u15 Z767 15),(R (R Z5521 u26 26) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2143,Z7442,Z2143,Z2143⟩,(R u126 Z3220 126),(R Z4530 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4722 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R Z5547 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2295,(R (R Z7705 u40 40) u104 104),Z2295,Z2295⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z194,Z4911,Z194,Z194⟩,⟨(R u28 Z1351 28),(R Z5711 u96 96),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R (R (R Z7825 u40 40) u44 44) u104 104) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3536⟩,⟨⟨(R Z484 u26 26),(R Z5094 u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1712,(R (R Z6834 u44 44) u108 108),Z1712,Z1712⟩,(R Z2776 u22 22),Z3828⟩,⟨⟨Z689,(R (R Z5443 u87 87) u96 96),Z689,Z689⟩,⟨Z1932,Z7033,Z1932,Z1932⟩,(R u127 Z3056 127),(R (R Z4328 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4764 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u87 87),(R (R Z5581 u26 26) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2352,Z7735,Z2352,Z2352⟩,Z3324⟩,⟨⟨Z251,(R Z4970 u26 26),Z251,Z251⟩,⟨(R u28 Z1413 28),(R (R Z5736 u96 96) u106 106),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2597 49),Z7852,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3614⟩,⟨⟨(R u15 Z517 15),(R Z5116 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1788,(R (R Z6867 u40 40) u104 104),Z1788,Z1788⟩,Z2860,Z3881⟩,⟨⟨Z716,(R Z5469 u87 87),Z716,Z716⟩,⟨(R Z1973 u104 104),(R (R Z7154 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z3122 u92 92) u108 108),(R Z4402 u26 26)⟩⟩,⟨⟨⟨Z88,(R (R Z4821 u26 26) u72 72),Z88,Z88⟩,⟨Z1247,Z5613,Z1247,Z1247⟩,⟨(R Z2396 u106 106),Z7756,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3394⟩,⟨⟨(R u15 Z308 15),(R Z4995 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,Z5784,Z1490,Z1490⟩,Z2653,Z3686⟩,⟨⟨Z565,(R Z5158 u106 106),Z565,Z565⟩,⟨Z1828,Z6960,Z1828,Z1828⟩,(R u113 Z2947 113),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z748 79),(R (R Z5503 u87 87) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,Z7353,Z2084,Z2084⟩,(R u126 Z3208 126),(R Z4486 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4855 u72 72) u96 96),Z141,Z141⟩,⟨Z1286,(R (R Z5660 u96 96) u120 120),Z1286,Z1286⟩,⟨(R u49 Z2518 49),Z7794,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3488⟩,⟨⟨(R u1 Z414 1),Z5027,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u126 Z1536 126),(R Z5860 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u49 Z2707 49),Z3762⟩,⟨⟨(R u15 Z622 15),(R (R Z5422 u26 26) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1896,Z7006,Z1896,Z1896⟩,(R u126 Z3002 126),(R Z4134 u26 26)⟩,⟨⟨(R u79 Z791 79),(R Z5526 u26 26),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2153,(R (R Z7468 u40 40) u104 104),Z2153,Z2153⟩,(R u126 Z3224 126),(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4739 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5553 u26 26),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2319 u47 47),(R (R Z7714 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z213 1),(R Z4953 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1361,(R Z5715 u96 96),Z1361,Z1361⟩,⟨(R u49 Z2549 49),(R (R Z7829 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3542⟩,⟨⟨Z496,(R Z5100 u87 87),Z496,Z496⟩,⟨Z1737,Z6842,Z1737,Z1737⟩,(R u126 Z2796 126),Z3832⟩,⟨⟨Z693,(R (R Z5447 u87 87) u106 106),Z693,Z693⟩,⟨Z1942,(R (R Z7102 u44 44) u108 108),Z1942,Z1942⟩,(R u127 Z3063 127),(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4801 u72 72) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5588,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2359,Z7740,Z2359,Z2359⟩,Z3335⟩,⟨⟨Z262,(R Z4975 u26 26),Z262,Z262⟩,⟨Z1454,(R Z5748 u96 96),Z1454,Z1454⟩,(R u113 Z2621 113),Z3619⟩,⟨⟨(R u15 Z525 15),Z5125,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1798,(R (R Z6874 u44 44) u108 108),Z1798,Z1798⟩,(R (R Z2883 u24 24) u40 40),Z3885⟩,⟨⟨Z721,(R Z5479 u87 87),Z721,Z721⟩,⟨Z1977,(R (R Z7158 u44 44) u108 108),Z1977,Z1977⟩,(R u63 Z3137 63),(R Z4415 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4827 u72 72) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1262,Z5623,Z1262,Z1262⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7762 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3417⟩,⟨⟨(R u15 Z320 15),(R Z5004 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1495 u95 95),(R (R Z5799 u106 106) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R Z2671 u20 20),Z3710⟩,⟨⟨(R Z587 u44 44),(R Z5162 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1860,(R (R Z6985 u40 40) u104 104),Z1860,Z1860⟩,(R u113 Z2956 113),(R (R Z4022 u72 72) u106 106)⟩,⟨⟨(R u15 Z759 15),(R (R Z5510 u26 26) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2108,(R (R (R (R Z7378 u40 40) u44 44) u104 104) u108 108),Z2108,Z2108⟩,(R u126 Z3212 126),Z4506⟩⟩,⟨⟨⟨Z152,(R (R Z4865 u72 72) u120 120),Z152,Z152⟩,⟨Z1324,Z5670,Z1324,Z1324⟩,⟨(R u113 Z2527 113),(R (R Z7801 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R u65 Z437 65),(R (R Z5039 u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z6721,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,(R u113 Z2732 113),Z3769⟩,⟨⟨(R u79 Z646 79),(R (R Z5426 u26 26) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1905,Z7014,Z1905,Z1905⟩,(R Z3015 u106 106),(R Z4148 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5530 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2158 u44 44),(R (R Z7581 u40 40) u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u126 Z3228 126),(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4745 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5557 u26 26),Z1023,Z1023⟩,⟨Z2330,(R (R Z7718 u44 44) u108 108),Z2330,Z2330⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u65 Z232 65),(R Z4957 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5720 u96 96),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2569 113),(R (R Z7836 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3557⟩,⟨⟨Z506,(R Z5105 u26 26),Z506,Z506⟩,⟨Z1757,Z6847,Z1757,Z1757⟩,(R u63 Z2808 63),Z3854⟩,⟨⟨Z697,(R (R Z5454 u87 87) u96 96),Z697,Z697⟩,⟨Z1955,(R (R Z7130 u40 40) u104 104),Z1955,Z1955⟩,(R u28 Z3086 28),(R Z4374 u26 26)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4809 u72 72) u87 87),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1141,(R Z5598 u96 96),Z1141,Z1141⟩,⟨Z2376,Z7746,Z2376,Z2376⟩,Z3353⟩,⟨⟨(R u86 Z283 86),Z4981,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1464,Z5756,Z1464,Z1464⟩,(R u113 Z2632 113),Z3641⟩,⟨⟨(R u79 Z544 79),(R (R Z5141 u96 96) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1812,Z6880,Z1812,Z1812⟩,(R u49 Z2920 49),(R Z3915 u87 87)⟩,⟨⟨(R u15 Z728 15),(R Z5486 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2016,Z7168,Z2016,Z2016⟩,(R u127 (R u126 Z3152 126) 127),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4838 u72 72) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1268,(R Z5636 u106 106),Z1268,Z1268⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z7767,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,Z3452⟩,⟨⟨Z354,(R Z5010 u96 96),Z354,Z354⟩,⟨Z1500,(R Z5814 u120 120),Z1500,Z1500⟩,Z2687,Z3724⟩,⟨⟨(R Z613 u108 108),(R (R Z5175 u106 106) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1868 u108 108),Z6992,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2968,(R Z4042 u72 72)⟩,⟨⟨(R u15 Z763 15),(R Z5516 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2133 u106 106),(R (R Z7389 u44 44) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u126 Z3216 126),(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5678,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2534 113),Z7813,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3501⟩,⟨⟨(R u65 Z449 65),Z5052,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6741 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2743 113),Z3797⟩,⟨⟨(R u79 Z657 79),(R Z5431 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1918,(R (R Z7019 u40 40) u104 104),Z1918,Z1918⟩,(R u63 Z3025 63),Z4170⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R Z5535 u26 26) u96 96) u106 106),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R (R Z7613 u40 40) u44 44) u104 104) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3241 63),(R Z4594 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23694 ok23694)
